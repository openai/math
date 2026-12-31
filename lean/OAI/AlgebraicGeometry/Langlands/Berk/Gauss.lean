module

public import OAI.AlgebraicGeometry.Langlands.BerkovichSpectra
public import OAI.AlgebraicGeometry.Langlands.TateAlg.TateMax

/-!
# Gauss point
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable (A : Type*) [NormedCommRing A] [NormMulClass A] [NormOneClass A]

def ofNorm : Berk A where
  toFun := norm
  map_zero' := norm_zero
  map_one' := norm_one
  map_mul' := norm_mul
  add_le' := norm_add_le
  neg' := norm_neg
  le_norm' _ := le_rfl

@[simp] lemma ofNorm_apply (a : A) : ofNorm A a = ‖a‖ := rfl

def gauss (σ K : Type*) [NormedField K] [IsUltrametricDist K] :
    Berk (TateAlg σ K) := ofNorm _

@[simp] lemma gauss_apply {σ K : Type*} [NormedField K] [IsUltrametricDist K]
    (a : TateAlg σ K) : gauss σ K a = ‖a‖ := rfl

end OAI.AlgebraicGeometry.Langlands.Berk
