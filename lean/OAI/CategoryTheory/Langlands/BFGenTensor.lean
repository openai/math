module

public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.CategoryTheory.Langlands.BFGen
public import OAI.NumberTheory.Langlands.BFTensor

/-! Bounded arrows to generic as tensor functor. -/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericKit.{u}] (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

@[instance_reducible] def bgenT : TFun (BF C) (FG C) :=
  { (BF.loc C).descT (BF.monoidal C) (genT C) (gen_inverts C) with toAF := bgen C }

variable {C} {X X' Y Y' : BF C}

theorem bgen_tensor (f : Mor X X') (g : Mor Y Y') :
    (bgen C).map (f ⊗ₐ g) = (bgen C).map f ⊗ₐ (bgen C).map g := by
  rw [← Mor.aid_seq ((bgen C).map _), ← Mor.seq_aid ((bgen C).map f ⊗ₐ (bgen C).map g)]
  exact ((bgenT C).mul_nat f g).symm

end OAI.CategoryTheory.Langlands
