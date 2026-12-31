module

public import OAI.NumberTheory.Langlands.AG.Fibers
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

-- Also using our auxiliary lemma `split` here.
import all OAI.NumberTheory.Langlands.AG.ProperFinite
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Integral piece through a point (finite expansion case) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}

lemma factor_spec_lfe {f : Spec B ⟶ Spec A} (hf : LocallyFiniteExpansion f) :
    ∃ (C : CommAlgCat.{0} k) (φ : A ⟶ C) (g : Spec B ⟶ Spec C),
      LocallyFiniteType (Spec.map φ) ∧ IntegralMap g ∧ Function.Surjective (ptMap g) ∧
        g ≫ Spec.map φ = f := by
  obtain ⟨w, rfl⟩ := Spec.map_surjective f
  let := w.hom.toRingHom.toAlgebra
  obtain ⟨s, hs, hi⟩ : Algebra.FiniteExpansion A B := hf.spec
  let S := Algebra.adjoin A s
  let C := next (algebraMap A S)
  let φ : A ⟶ C := step _
  let ψ : C ⟶ B := wrap { S.val with commutes' := w.hom.commutes }
  have hψ : ψ.hom.toRingHom.IsIntegral := hi
  refine ⟨C, φ, Spec.map ψ, locally_spec.mpr ?_, (integralMap_spec ψ).mpr hψ, ?_, rfl⟩
  · change (algebraMap A S).FiniteType
    exact RingHom.finiteType_algebraMap.mpr (.adjoin_of_finite hs)
  · intro x
    obtain ⟨y, hy⟩ := hψ.comap_surjective Subtype.val_injective (ptSpec _ x)
    refine ⟨(ptSpec _).symm y, (ptSpec C).injective ?_⟩
    rw [ptSpec_ptMap, Homeomorph.apply_symm_apply]
    exact hy

lemma integral_piece {f : Spec B ⟶ Spec A} (hf : LocallyFiniteExpansion f)
    {y : (Spec B).Pt} (hs : (ptMap f ⁻¹' {ptMap f y}).Finite) :
    ∃ (R : CommAlgCat.{0} k) (a : Spec R ⟶ Spec A)
      (V : Space k) (b : V ⟶ Spec B) (g : V ⟶ Spec R),
      Etale a ∧ Etale b ∧ IntegralMap g ∧ b ≫ f = g ≫ a ∧ y ∈ Set.range (ptMap b) := by
  obtain ⟨C, φ, i, ht, hi, surj, rfl⟩ := factor_spec_lfe hf
  have hsm : small (Spec.map φ) (ptMap (Spec.map φ) (ptMap i y)) := by
    refine (hs.image (ptMap i)).subset ?_
    intro x hx
    obtain ⟨z, rfl⟩ := surj x
    refine ⟨z, ?_, rfl⟩
    rwa [ptMap_comp']
  obtain ⟨R, r, hr, Z, a, b, sq, U, j, hj, huf, z, hz⟩ := split φ ht (ptMap i y) hsm
  let sq' := pb.isPullback i (j ≫ a)
  obtain ⟨v, hv, -⟩ := sq'.exists_pt _ _ hz.symm
  refine ⟨_, _, _, _, _, hr, (hj.etale.comp (hr.base sq.flip)).base sq'.flip,
    (hi.base sq').comp huf.integralMap, ?_, v, hv⟩
  rw [← Category.assoc, sq'.w, Category.assoc, Category.assoc, sq.w]
  simp only [Category.assoc]

end OAI.NumberTheory.Langlands.AG
