# p-vs-np

A Lean 4 library of foundational complexity-theory definitions and results.

## Modules

- `PVsNp.Basic` defines words, languages, abstract costed deciders and
  verifiers, `P`, `NP`, and proves `P ⊆ NP`.
- `PVsNp.TuringMachine` defines a deterministic single-tape Turing machine and
  a fuel-bounded simulator.
- `PVsNp.Complexity` adds deterministic time classes, complement/co-classes,
  polynomial many-one reductions, NP-hardness and NP-completeness. It also
  defines `PVsNp.TM.DecidesWithin` and `PVsNp.TM.IsP`, where the polynomial
  bound is actual simulator fuel.

The abstract cost fields in `Basic` and the reduction annotations express
resource bounds but are not checked against an evaluator. The `TM` interface
is the concrete alternative for the included machine model; it counts each
transition lookup (including a halting instruction) as one unit of fuel.

Import `PVsNp` to load the full library, or import an individual module.
