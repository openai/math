module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetAlgebra

/-! # The differential structure on formal jets -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

def jet (ι R : Type) [CommRing R] : Diff ι (Jet ι R) where
  D := Jet.diff
  add := Jet.diff_add
  mul := Jet.diff_mul
  swap i j := Jet.diff_comm j i

theorem jet_apply {ι R : Type} [CommRing R] (i : ι) (f : Jet ι R) :
    jet ι R i f = f.diff i := rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
