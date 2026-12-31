module

public import Mathlib.Algebra.Module.Defs

/-!
# Optional instance shortcuts for additive and module structures

When working e.g. with an abstract `[AddCommGroup A]`, inferring
`AddCommMonoid A` can be expensive: instance search may explore many
possibilities via (here unsuccessful) synthesis of various ring-like
structures. There can be related or compounded costs inferring
`Zero A`, `SMul R A` etc.

We aim to save some build time for the project by giving preference to
paths through additive structures. We use reducible aliases at default
priority (hope to keep more specific instances preferred).

* As with `FastInstances` for calculus, test selectively, not everywhere.
  Main target here: files using many abstract `AddCommGroup`s /
  `AddCommMonoid`s, especially with `Module`, e.g. the `Cart` hypotheses in
  the reflecting proof.
* Instance paths can change. Use only when appropriate (expected diamonds
  commute, etc.). Check signatures as usual: changed paths can mean changed
  dependence on section variables.
* Like other changes to instance search, this can also make some files slower
  or break them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

set_option autoImplicit false

@[expose] public section

section
variable (A : Type*) [AddCommGroup A]

@[reducible] scoped instance : AddCommMonoid A := inferInstance

@[reducible] scoped instance : Sub A := inferInstance

@[reducible] scoped instance : Neg A := inferInstance

end

section
variable (A : Type*) [AddCommMonoid A]

@[reducible] scoped instance : AddMonoid A := inferInstance

@[reducible] scoped instance : Zero A := inferInstance

@[reducible] scoped instance : Add A := inferInstance

end

variable (R : Type*) (A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]

@[reducible] scoped instance : SMul R A := inferInstance

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
