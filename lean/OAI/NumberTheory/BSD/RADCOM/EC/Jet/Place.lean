module
import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Places

For a local ring A, field K over A, algebraically closed field k receiving
the residue field of A, there is a k-place of K over A. Indeed choose a
minimal valuation subring centered over A. Any valuation of its residue field
over A reduces to the trivial one by minimality; thus the residue field is
algebraic over that of A by the valuative description of integral closure.
This tool lets us specialize zeros of sections on proper objects.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Place

open IsLocalRing

variable {A K k : Type*} [CommRing A] [Field K] [Field k]

private theorem exists_minimal (f : A →+* K) (V₀ : ValuationSubring K)
    (h₀ : ∀ a, f a ∈ V₀) :
    ∃ V : ValuationSubring K, V ≤ V₀ ∧ Minimal (fun V => ∀ a, f a ∈ V) V := by
  refine zorn_le_nonempty₀ (α := (ValuationSubring K)ᵒᵈ)
    {V | ∀ a, f a ∈ OrderDual.ofDual V} ?_ V₀ h₀
  intro c hc hch _ _
  change Set (ValuationSubring K) at c
  let S := ⨅ V : c, V.val.toSubring
  have h : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S := by
    intro x
    simp only [S, Subring.mem_iInf, ValuationSubring.mem_toSubring]
    by_contra! h
    obtain ⟨⟨V,hV⟩, W,hW⟩ := h
    rcases hch.total V.property W.property with h | h
    · exact hV (h ((W.val.mem_or_inv_mem x).resolve_right hW))
    · exact hW (h ((V.val.mem_or_inv_mem x).resolve_left hV))
  refine ⟨ValuationSubring.ofSubring S h, ?_, ?_⟩
  · intro a
    exact Subring.mem_iInf.mpr fun V => hc V.property a
  · intro V hV
    exact iInf_le (fun W : c => W.val.toSubring) (⟨V,hV⟩ : c)

private theorem integral_of_all [Algebra A K]
    (h : ∀ W : ValuationSubring K, (∀ a, algebraMap A K a ∈ W) → ∀ x, x ∈ W) :
    Algebra.IsIntegral A K := by
  let S := (algebraMap A K).range
  have : Algebra.IsIntegral S K := by
    constructor
    intro x
    change x ∈ (integralClosure S K).toSubring
    rw [← Subring.closure_eq S, ← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro W
    exact h _ (fun a => W.property ⟨a,rfl⟩) x
  let : Algebra A S := (algebraMap A K).rangeRestrict.toAlgebra
  have : IsScalarTower A S K := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral A S := by
    constructor
    intro x
    have : Function.Surjective (algebraMap A S) := (algebraMap A K).rangeRestrict_surjective
    obtain ⟨a,rfl⟩ := this x
    exact isIntegral_algebraMap
  exact Algebra.IsIntegral.trans S

private theorem residue_all (V : ValuationSubring K) (f : A →+* V)
    (hm : ∀ U : ValuationSubring K, U ≤ V → (∀ a, ↑(f a) ∈ U) → V ≤ U)
    (W : ValuationSubring (ResidueField V)) (hw : ∀ a, residue V (f a) ∈ W)
    (x : ResidueField V) : x ∈ W := by
  let S := (W.toSubring.comap (residue V)).map V.subtype
  have h : ∀ y : K, y ∈ S ∨ y⁻¹ ∈ S := by
    intro y
    by_cases hy : y ∈ V
    · let u : V := ⟨y,hy⟩
      by_cases hr : residue V u ∈ W
      · exact .inl ⟨u,hr,rfl⟩
      right
      have hu : IsUnit u := (residue_ne_zero_iff_isUnit _).mp
        (fun h => hr (h ▸ W.zero_mem))
      let v : V := ↑(hu.unit⁻¹)
      have huv : u * v = 1 := hu.mul_val_inv
      refine ⟨v,?_,?_⟩
      · change residue V v ∈ W
        rw [show residue V v = (residue V u)⁻¹ from
          (inv_eq_of_mul_eq_one_right (by rw [← map_mul, huv, map_one])).symm]
        exact (W.mem_or_inv_mem _).resolve_left hr
      · change V.subtype v = (V.subtype u)⁻¹
        exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, huv, map_one])).symm
    · right
      have hy' : y⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (.inr hy)
      let v : V := ⟨y⁻¹,V.nonunits_subset hy'⟩
      refine ⟨v,?_,rfl⟩
      change residue V v ∈ W
      have hv : residue V v = 0 :=
        (residue_eq_zero_iff v).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hy')
      rw [hv]
      exact W.zero_mem
  let U := ValuationSubring.ofSubring S h
  have huv : U ≤ V := by
    rintro _ ⟨u,_,rfl⟩
    exact u.property
  have hvu : V ≤ U := hm U huv fun a => ⟨f a, hw a, rfl⟩
  obtain ⟨v,rfl⟩ := residue_surjective x
  obtain ⟨u,h,e⟩ := hvu v.property
  rw [← V.subtype_injective e]
  exact h

/-- Existence of a place over a local base. -/
public theorem exists_place [IsLocalRing A] [IsAlgClosed k]
    (f : A →+* K) (g : A →+* k) [IsLocalHom g] :
    ∃ (V : ValuationSubring K) (i : A →+* V) (p : V →+* k),
      (∀ a, ↑(i a) = f a) ∧ (∀ a, p (i a) = g a) := by
  obtain ⟨V₀, h₀, hh₀⟩ := exists_factor_valuationRing f
  obtain ⟨V,hv,hmin⟩ := exists_minimal f V₀ h₀
  let i : A →+* V := f.codRestrict V.toSubring hmin.1
  have : IsLocalHom i := by
    constructor
    intro a h
    exact hh₀.1 a (h.map (V.inclusion V₀ hv))
  let := (ResidueField.map i).toAlgebra
  have : Algebra.IsIntegral (ResidueField A) (ResidueField V) := by
    apply integral_of_all
    intro W hw
    refine residue_all V i (fun U h k => hmin.2 k h) W fun a => ?_
    rw [← ResidueField.map_residue]
    exact hw _
  let := (ResidueField.lift g).toAlgebra
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField V) :=
    Algebra.IsIntegral.isAlgebraic
  let p : ResidueField V →ₐ[ResidueField A] k := IsAlgClosed.lift
  refine ⟨V, i, p.toRingHom.comp (residue V), fun _ => rfl, fun a => ?_⟩
  change p (residue V (i a)) = g a
  rw [← ResidueField.map_residue]
  exact p.commutes _

end OAI.NumberTheory.BSD.RADCOM.Place
