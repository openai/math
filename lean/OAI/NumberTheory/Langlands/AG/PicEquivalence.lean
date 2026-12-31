module

public import OAI.NumberTheory.Langlands.AG.EQCPic
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.RingTheory.PicardGroup

/-!
# Descending lines via equivalence of categories

When an equivariant pullback functor is an equivalence on module
categories, it also yields bijection on equivariant Picard groups,
since lines are exactly tensor-invertible objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open scoped TensorProduct

private lemma rank_tensor_unit {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ⊗[R] N ≃ₗ[R] R) : HasRank R N 1 := by
  have : Module.Invertible R M := .left e
  have : Module.Invertible R N := .right e
  refine ⟨.of_instances ..,fun p => ?_⟩
  have h := ((HasRank.self R).equiv e.symm).rank p
  rw [Module.rankAtStalk_tensorProduct] at h
  exact (mul_eq_one.mp h).2

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma QC.isLine_of_tensor_unit {M N : QC X}
    (e : M.tensor N ≅ unit X) : N.IsLine :=
  fun _ x => rank_tensor_unit (QC.appEquiv e x)

lemma EQC.isLine_iff (M : EQC G) :
    M.val.IsLine ↔ ∃ N : EQC G, Nonempty (N.tensor M ≅ EQC.unit G) := by
  constructor
  · intro h
    exact ⟨_,⟨(⟨M,h⟩ : ELine G).evalIso⟩⟩
  · rintro ⟨N,⟨e⟩⟩
    exact QC.isLine_of_tensor_unit ((EQC.forget G).mapIso e)

variable {f : X ⟶ Y}

lemma ELine.exists_descEquiv (F : GD.Map G H f) [(EQC.pull F).IsEquivalence]
    (L : ELine G) :
    ∃ T : ELine H, Nonempty ((T.pull F).sheaf ≅ L.sheaf) := by
  let J := EQC.pull F
  let M := J.objPreimage L.sheaf
  let N := J.objPreimage L.dual.sheaf
  let e := J.objObjPreimageIso L.sheaf
  let i := J.objObjPreimageIso L.dual.sheaf
  refine ⟨⟨M,(M.isLine_iff).mpr ⟨N,⟨J.preimageIso ?_⟩⟩⟩,⟨e⟩⟩
  exact EQC.tensorIso i e ≪≫ L.evalIso

lemma EPic.pull_bijective (F : GD.Map G H f) [(EQC.pull F).IsEquivalence] :
    Function.Bijective (EPic.pull F) := by
  constructor
  · rintro ⟨L⟩ ⟨M⟩ h
    obtain ⟨e⟩ := (ELine.cls_eq_iff (L.pull F) (M.pull F)).mp h
    exact ELine.cls_eq ((EQC.pull F).preimageIso e)
  · rintro ⟨L⟩
    obtain ⟨T,⟨e⟩⟩ := L.exists_descEquiv F
    exact ⟨T.cls, ELine.cls_eq e⟩

end OAI.NumberTheory.Langlands.AG
