module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.RepresentationTheory.Langlands.InductionCosetSection
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.GroupTheory.Index

/-! # Tensor induction -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

open TensorProduct PiTensorProduct

variable {k G : Type} {H : Type*} [Field k] [Group G] [Group H]
variable (X : FRep k H) (f : H →* G) [f.range.FiniteIndex]

/-- Tensor induction. Concretely defined using any coset section;
applications only need semisimplified classes of unitary representations,
where the choice will drop out by the character formula. -/
@[instance_reducible]
def tind (hf : Function.Injective f) (s : CosetSection f := default) : FRep k G :=
  of (W := (⨂[k] _ : G ⧸ f.range, X)) {
    toFun g := (reindex k (fun _ : G ⧸ f.range ↦ X.V) (MulAction.toPerm g)).toLinearMap ∘ₗ
      PiTensorProduct.map fun i ↦ X.ρ (s.cocycle g i)
    map_one' := by
      ext v
      simp [s.cocycle_one hf]
      congr 1
      funext i
      exact congrArg v (by simp)
    map_mul' g h := by
      ext v
      simp [s.cocycle_mul hf, mul_smul]
      congr 1
      funext i
      exact congrArg _ (congrArg _ (congrArg v (by simp [mul_smul])))
  }

theorem ρ_tind (hf : Function.Injective f) (s : CosetSection f) (g : G) :
    (X.tind f hf s).ρ g =
      (reindex k (fun _ ↦ X.V) (MulAction.toPerm g)).toLinearMap ∘ₗ
        PiTensorProduct.map fun i ↦ X.ρ (s.cocycle g i) :=
  rfl

end OAI.NumberTheory.Langlands.FRep
