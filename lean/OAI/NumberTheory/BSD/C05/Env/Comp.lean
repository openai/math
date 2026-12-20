module

public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.Cat.Ultra.Flatten

/-!
# Composition of extensions

Two extensions compose to one extension with the composite diagonal
monoidal functor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Env.Ext
open ShaFiniteness Stage

variable {A B C : Env} {I J : Type} {u : Ultrafilter I} {v : Ultrafilter J}

/-- Composite extension, in path order. -/
@[implicit_reducible]
def trans (e : A.Ext B u) (f : B.Ext C v) :
    A.Ext C (uSum v fun _ => u) where
  F := f.F.comp e.F
  linear := f.linear.comp e.linear
  P := f.ultra.flatten (fun _ => e.P)
  ultra := (f.ultra.flattens _).ultra f.ultra (fun _ => e.ultra) fun _ => (one_mul _).symm
  diag :=
    (f.ultra.flattens _).composes.accompanies (G := fun _ => e.F)
      (fun _ => e.diag) (f.diag.preId e.F)
  diagMonoidal :=
    f.ultra.flattens_isMonoidal.composes.accompanies (fun _ => e.diagMonoidal)
      (f.diagMonoidal.preId e.F)

end OAI.NumberTheory.BSD.C05.Env.Ext
