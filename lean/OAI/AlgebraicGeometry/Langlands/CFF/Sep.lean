module

public import OAI.AlgebraicGeometry.Langlands.CFF.Place.Specialize
public import OAI.AlgebraicGeometry.Langlands.CFF.Affine
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparablyGenerated

/-! # Separating coordinate -/

@[expose] public section

noncomputable section
open IntermediateField Set Polynomial

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

variable (k F) in
theorem exists_sep : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := by
  obtain ⟨x, hx, _⟩ := Curve.exists_gen (k := k) (F := F)
  have := finite_gen hx
  have : Algebra.EssFiniteType k k⟮x⟯ := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (finite_singleton _))
  have := Algebra.EssFiniteType.comp k k⟮x⟯ F
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hi : AlgebraicIndependent k ((↑) : ({x} : Set F) → F) :=
    (algebraicIndependent_singleton_iff ⟨x,rfl⟩).mpr hx
  have he := hs.cardinalMk_eq (hi.isTranscendenceBasis_iff_isAlgebraic.mpr (by
    rw [Subtype.range_val]
    exact ⟨fun x ↦ isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic x)⟩))
  have he : s.card = 1 := by simpa [Cardinal.mk_fintype] using he
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp he
  exact ⟨t, hs.1.transcendental ⟨t,by simp⟩, by rw [Finset.coe_singleton] at hsep; exact hsep⟩

theorem exists_denom {B : Subalgebra k F} {t : F} (ht : t ∈ B)
    {x : F} (hx : x ∈ adjoin k (B : Set F)) :
    ∃ p : k[X], p ≠ 0 ∧ aeval t p * x ∈ B := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_eq] at hb hc
  by_cases h : c = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  let I := Ideal.span ({(⟨_,hc⟩ : B)} : Set B)
  have hi : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (fun e ↦ h (congrArg Subtype.val e))
  have := finite_quotient B hi
  obtain ⟨p,hp,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k)
    (Ideal.Quotient.mkₐ k I ⟨t,ht⟩)
  rw [aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at he
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp he
  have ee : aeval t p = c * d := by
    change aeval (B.val ⟨_, ht⟩) p = _
    rw [aeval_algHom_apply, hd]; rfl
  refine ⟨p,hp,?_⟩
  rw [ee, mul_comm c, mul_assoc, mul_div_cancel₀ _ h]
  exact B.mul_mem d.2 hb

theorem exists_primitive {A : Subalgebra k F} [IsFractionRing A F]
    {t : F} (ht : Transcendental k t) (ha : t ∈ A) (hs : Algebra.IsSeparable k⟮t⟯ F) :
    ∃ u ∈ A, adjoin k {t,u} = ⊤ := by
  have := finite_gen ht
  obtain ⟨x,hx⟩ := Field.exists_primitive_element k⟮t⟯ F
  have hxA : x ∈ adjoin k (A : Set F) := by
    obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem (subset_adjoin k _ b.2) (subset_adjoin k _ c.2)
  obtain ⟨p,hp,hpx⟩ := exists_denom ha hxA
  refine ⟨_,hpx,?_⟩
  rw [← singleton_union, ← adjoin_adjoin_left]
  suffices k⟮t⟯⟮aeval t p * x⟯ = ⊤ by rw [this]; rfl
  refine top_unique (hx ▸ adjoin_simple_le_iff.mpr ?_)
  have hpt : aeval t p ≠ 0 := fun e => ht ⟨p,hp,e⟩
  let E := k⟮t⟯
  have hpE : aeval t p ∈ E := by
    change aeval (E.val ⟨_,mem_adjoin_simple_self k t⟩) p ∈ E
    rw [aeval_algHom_apply]
    exact Subtype.property _
  nth_rw 2 [← mul_div_cancel_left₀ x hpt]
  exact div_mem (mem_adjoin_simple_self E _) (E⟮aeval t p * x⟯.algebraMap_mem ⟨_,hpE⟩)

open scoped Algebra

theorem common_denom (A B : Subalgebra k F) (t : A) (ht : (t : F) ∈ B)
    (hh : adjoin k (B : Set F) = ⊤) (hf : Module.Finite k[t] A) :
    ∃ p : k[X], p ≠ 0 ∧ ∀ x : A, aeval (t:F) p * x ∈ B := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := ↥k[t]) (M := A)
  choose p hp he using fun i => exists_denom ht (x := s i) (by rw [hh]; trivial)
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i), fun x => ?_⟩
  have hx := hs.ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    rw [hq, mul_comm _ q, map_mul, mul_assoc]
    refine B.mul_mem ?_ (he i)
    rw [show (t:F) = B.val ⟨_,ht⟩ from rfl, aeval_algHom_apply]
    exact Subtype.property _
  | zero => simp
  | add _ _ _ _ h g => simpa [mul_add] using B.add_mem h g
  | smul c x _ h =>
    change _ * ((c.val : F) * x) ∈ B
    rw [mul_left_comm]
    have hB : k[t] ≤ B.comap A.val := Algebra.adjoin_le (singleton_subset_iff.mpr ht)
    exact B.mul_mem (hB c.2) h

end OAI.AlgebraicGeometry.Langlands.CFF
