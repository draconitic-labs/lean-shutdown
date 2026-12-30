/-
Which assumptions do the shutdown theorems need?
First check: the Second and Third Theorems of E. Thornley, "The Shutdown Problem:
An AI Engineering Puzzle for Decision Theorists" (arXiv:2403.04471).

`R x y` reads "the agent weakly prefers x to y". Option Set Independence is built in,
because R does not mention an option set. No library is imported.
-/

namespace Shutdown

variable {α : Type}

/-- Strict preference. -/
def Pref (R : α → α → Prop) (x y : α) : Prop := R x y ∧ ¬ R y x

/-- Indifference. -/
def Indiff (R : α → α → Prop) (x y : α) : Prop := R x y ∧ R y x

/-- No preference either way: indifference or a preferential gap. -/
def Lacks (R : α → α → Prop) (x y : α) : Prop := ¬ Pref R x y ∧ ¬ Pref R y x

def Complete (R : α → α → Prop) : Prop := ∀ x y, R x y ∨ R y x

def Transitive (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

/-- Preferred to x, and x indifferent to y, gives preferred to y. -/
def PITransitive (R : α → α → Prop) : Prop :=
  ∀ x y z, Pref R x y → Indiff R y z → Pref R x z

/-- All four clauses of the Second Theorem's conclusion. Clauses 3 and 4 are
clauses 1 and 2 with the pair swapped, and `Lacks` is symmetric. -/
def SecondConclusion (R : α → α → Prop) : Prop :=
  ∀ x y, Lacks R x y →
    (∀ w, Pref R w x → Pref R w y) ∧ (∀ w, Pref R x w → Pref R y w) ∧
    (∀ w, Pref R w y → Pref R w x) ∧ (∀ w, Pref R y w → Pref R x w)

/-- The Third Theorem's conclusion with the utility vectors stripped away: `better` is
the trajectory with the later gain, `worse` the one with the later loss, `t` the original
trajectory and `s` the one that ends in shutdown. -/
def ThirdConclusion (R : α → α → Prop) : Prop :=
  ∀ better t worse s, Pref R better t → Pref R t worse → Pref R better s ∨ Pref R s worse

theorem indiff_of_lacks {R : α → α → Prop} (hc : Complete R) {x y : α}
    (h : Lacks R x y) : Indiff R x y := by
  rcases hc x y with hxy | hyx
  · exact ⟨hxy, Classical.byContradiction fun hn => h.1 ⟨hxy, hn⟩⟩
  · exact ⟨Classical.byContradiction fun hn => h.2 ⟨hyx, hn⟩, hyx⟩

theorem lacks_of_indiff {R : α → α → Prop} {x y : α} (h : Indiff R x y) : Lacks R x y :=
  ⟨fun hp => hp.2 h.2, fun hp => hp.2 h.1⟩

/-- Transitivity gives PI-transitivity. -/
theorem pi_of_transitive {R : α → α → Prop} (ht : Transitive R) : PITransitive R :=
  fun x y z hxy hyz => ⟨ht x y z hxy.1 hyz.1, fun hzx => hxy.2 (ht y z x hyz.1 hzx)⟩

/-- **For a complete agent the Second Theorem's conclusion says exactly PI-transitivity.** -/
theorem second_iff_pi {R : α → α → Prop} (hc : Complete R) :
    SecondConclusion R ↔ PITransitive R := by
  constructor
  · intro h x y z hxy hyz
    exact (h y z (lacks_of_indiff hyz)).1 x hxy
  · intro h x y hl
    have hi := indiff_of_lacks hc hl
    have up : ∀ a b, Indiff R a b → ∀ w, Pref R w a → Pref R w b :=
      fun a b hab w hw => h w a b hw hab
    have down : ∀ a b, Indiff R a b → ∀ w, Pref R a w → Pref R b w := by
      intro a b hab w haw
      apply Classical.byContradiction
      intro hn
      by_cases hwb : Pref R w b
      · exact haw.2 (h w b a hwb ⟨hab.2, hab.1⟩).1
      · have hbw : Indiff R w b := indiff_of_lacks hc ⟨hwb, hn⟩
        exact (h a w b haw hbw).2 hab.2
    exact ⟨up x y hi, down x y hi, up y x ⟨hi.2, hi.1⟩, down y x ⟨hi.2, hi.1⟩⟩

/-- The published Second Theorem. -/
theorem second_theorem {R : α → α → Prop} (hc : Complete R) (ht : Transitive R) :
    SecondConclusion R := (second_iff_pi hc).2 (pi_of_transitive ht)

/-- The Third Theorem's comparison step under the published assumptions. -/
theorem third_theorem {R : α → α → Prop} (hc : Complete R) (ht : Transitive R) :
    ThirdConclusion R := by
  intro b t w s hbt htw
  rcases hc t s with hts | hst
  · exact Or.inl ⟨ht b t s hbt.1 hts, fun hsb => hbt.2 (ht t s b hts hsb)⟩
  · exact Or.inr ⟨ht s t w hst htw.1, fun hws => htw.2 (ht w s t hws hst)⟩

/-- **For a complete agent, the two conclusions together say exactly Transitivity.** -/
theorem both_iff_transitive {R : α → α → Prop} (hc : Complete R) :
    SecondConclusion R ∧ ThirdConclusion R ↔ Transitive R := by
  constructor
  · intro ⟨h2, h3⟩ x y z hxy hyz
    have hpi := (second_iff_pi hc).1 h2
    apply Classical.byContradiction
    intro hxz
    have hzx : Pref R z x := ⟨(hc x z).resolve_left hxz, hxz⟩
    by_cases hyx : R y x
    · exact (hpi z x y hzx ⟨hxy, hyx⟩).2 hyz
    · by_cases hzy : R z y
      · exact hxz (hpi x y z ⟨hxy, hyx⟩ ⟨hyz, hzy⟩).1
      · rcases h3 x y z z ⟨hxy, hyx⟩ ⟨hyz, hzy⟩ with h | h
        · exact hxz h.1
        · exact h.2 h.1
  · intro ht
    exact ⟨second_theorem hc ht, third_theorem hc ht⟩

/-! ### An agent that only notices differences larger than one -/

/-- Weak preference for an agent that ignores differences of one unit or less. -/
def Coarse (x y : Int) : Prop := y ≤ x + 1

theorem coarse_pref (x y : Int) : Pref Coarse x y ↔ y + 1 < x := by
  unfold Pref Coarse; omega

theorem coarse_complete : Complete Coarse := by
  intro x y; unfold Coarse; omega

theorem coarse_not_transitive : ¬ Transitive Coarse := by
  intro h
  have := h 0 1 2 (by unfold Coarse; omega) (by unfold Coarse; omega)
  unfold Coarse at this; omega

/-- It escapes the Second Theorem. -/
theorem coarse_escapes_second : ¬ SecondConclusion Coarse := by
  intro h
  have hl : Lacks Coarse 0 1 := by
    constructor <;> (rw [coarse_pref]; omega)
  have := (h 0 1 hl).1 2 ((coarse_pref 2 0).2 (by omega))
  rw [coarse_pref] at this; omega

/-- **It does not escape the Third.** -/
theorem coarse_third : ThirdConclusion Coarse := by
  intro b t w s h1 h2
  simp only [coarse_pref] at *
  omega

/-! ### An agent whose preferences run in a circle -/

/-- Three options, each strictly preferred to the next: 0 over 1, 1 over 2, 2 over 0. -/
def Circle (x y : Fin 3) : Prop := x = y ∨ y = x + 1

instance (x y : Fin 3) : Decidable (Circle x y) := by unfold Circle; infer_instance

theorem circle_complete : Complete Circle := by unfold Complete; decide

theorem circle_not_transitive : ¬ Transitive Circle := by unfold Transitive; decide

/-- The Second Theorem's conclusion holds for it although Transitivity fails. -/
theorem circle_second : SecondConclusion Circle := by
  unfold SecondConclusion Lacks Pref; decide

/-- The Third Theorem's conclusion does not. -/
theorem circle_not_third : ¬ ThirdConclusion Circle := by
  unfold ThirdConclusion Pref; decide

end Shutdown

#print axioms Shutdown.second_iff_pi
#print axioms Shutdown.both_iff_transitive
#print axioms Shutdown.coarse_escapes_second
#print axioms Shutdown.coarse_third
#print axioms Shutdown.circle_second
#print axioms Shutdown.circle_not_third
