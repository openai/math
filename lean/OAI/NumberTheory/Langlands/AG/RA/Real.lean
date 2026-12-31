module

public import OAI.NumberTheory.Langlands.AG.BivReal

/-!
# Equivalence and real integration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.RA


open CategoryTheory Limits
variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
variable {X Y : C} {f : Y ⟶ X}

lemma pull_id_apply (a : RA X) : pull (𝟙 X) a = a := by
  induction a using RA.induction with
  | of' a => rw [pull_of, A.pull_id]
  | add _ _ ha hb => rw [map_add, ha, hb]
  | smul _ _ ha => rw [map_smul, ha]

lemma pull_id (X : C) : pull (𝟙 X) = .id _ _ :=
  AlgHom.ext pull_id_apply

lemma integral_equiv_pull (h : BEquiv f) (a : RA X) :
    integral h.op (pull f a) = a := by
  rw [← mul_one (pull f a), integral_pull_mul _ h.proper,
    ← map_one of, integral_of, h.integral_one, map_one, mul_one]

lemma integral_unit (a : RA X) : integral (Op.unit X) a = a := by
  simpa only [Op.unit, pull_id_apply] using integral_equiv_pull (BEquiv.iso (𝟙 X)) a

end OAI.NumberTheory.Langlands.AG.RA

