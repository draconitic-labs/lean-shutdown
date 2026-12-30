# Which assumptions do the shutdown theorems need?

Elliott Thornley's [The Shutdown Problem](https://arxiv.org/abs/2403.04471) proves that agents meeting a few ordinary-looking conditions will often try to cause or prevent the pressing of their own off switch. Two of its three theorems assume that the agent's preferences are complete and transitive. This is a Lean 4 file that works out which part of transitivity each one uses.

For an agent with complete preferences:

- **The Second Theorem's conclusion is the same as one consequence of transitivity.** If the agent prefers x to y and is indifferent between y and z, it prefers x to z. ([`second_iff_pi`](Shutdown.lean#L58))
- **The Third Theorem's comparison step needs something else.** If the agent prefers x to y and y to z, then any fourth option is worse than x or better than z. ([`ThirdConclusion`](Shutdown.lean#L41))
- **Together the two say exactly that preferences are transitive,** and neither follows from the other. ([`both_iff_transitive`](Shutdown.lean#L90))

Two small agents show that the conditions come apart.

| Agent | Second Theorem | Third Theorem's step |
| --- | --- | --- |
| Notices only differences larger than one unit ([`Coarse`](Shutdown.lean#L111)) | escapes it | still caught |
| Prefers three options in a circle ([`Circle`](Shutdown.lean#L141)) | still caught | escapes it |

The first agent matters for design. Training an agent to ignore small differences gets around one theorem and leaves the other standing.

## What is and isn't covered

The file states the Third Theorem's comparison between trajectories and leaves out utility vectors and the discussion of patience. The First Theorem, which uses lotteries, isn't here. Each result assumes complete preferences, and an agent's preferences don't depend on which options are on offer.

## Check it

Install [Elan](https://github.com/leanprover/elan), then run this in the repository folder. It uses Lean 4.36.0 and no libraries.

```sh
lean Shutdown.lean
```

It prints the axioms behind each main result and no errors. None goes beyond Lean's standard three: `propext`, `Classical.choice` and `Quot.sound`.
