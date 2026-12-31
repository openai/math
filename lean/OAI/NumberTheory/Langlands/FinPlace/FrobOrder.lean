module

public import OAI.NumberTheory.Langlands.PlacesFrobenius

import Mathlib.FieldTheory.Finite.Basic

/-!
# Order of Frobenius modulo inertia
-/

public section

open NumberField
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.FinPlace

variable (K : Type) {L : Type} [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] (w : FinPlace L)

omit [NumberField K] in
theorem decomp_le_normalizer :
    w.decomp K ≤ Subgroup.normalizer (w.inertia K) := by
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (w.inertia_le_decomp K), decomp_eq]
  exact inferInstanceAs
    (w.asIdeal.inertia (MulAction.stabilizer Gal(L/K) w.asIdeal)).Normal

variable [IsGalois K L]

open FiniteField Ideal.Quotient in
private lemma arFrob_order_aux :
    (∀ i : ℤ, w.arFrob K ^ i ∈ w.inertia K ↔ ↑(w.inertiaDeg K) ∣ i) ∧
    (∀ g ∈ w.decomp K, ∃ i : ℤ, g * w.arFrob K ^ (-i) ∈ w.inertia K) := by
  let v := w.restrict (algebraMap K L)
  have := (liesOver_iff (v := v) (w := w)).mpr rfl
  let := Ideal.Quotient.field v.asIdeal
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let D := MulAction.stabilizer Gal(L/K) w.asIdeal
  let φ := stabilizerHom w.asIdeal v.asIdeal Gal(L/K)
  let σ : D := ⟨w.arFrob K, (w.isArithFrobAt K).mem_stabilizer⟩
  have hker (τ : D) : τ.val ∈ w.inertia K ↔ φ τ = 1 := by
    rw [← MonoidHom.mem_ker, ker_stabilizerHom]
    rfl
  have h : φ σ = frobeniusAlgEquivOfAlgebraic _ _ := by
    apply DFunLike.ext
    rintro ⟨x⟩
    rw [coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card]
    change Ideal.Quotient.mk _ (w.arFrob K • x) = Ideal.Quotient.mk _ x ^ _
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr (w.isArithFrobAt K x)
  constructor
  · intro i
    change (σ ^ i).val ∈ w.inertia K ↔ _
    rw [hker, map_zpow, h, ← orderOf_dvd_iff_zpow_eq_one,
      orderOf_frobeniusAlgEquivOfAlgebraic, ← Ideal.inertiaDeg_eq_of_isMaximal]
    rfl
  · rw [decomp_eq]
    intro g hg
    let τ : D := ⟨g, hg⟩
    obtain ⟨i, hi⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow _ _).2 (φ τ)
    refine ⟨i.val, (hker (τ * σ ^ (- (i.val : ℤ)))).mpr ?_⟩
    rw [map_mul, map_zpow, zpow_neg, zpow_natCast, h, mul_inv_eq_one]
    exact hi.symm

theorem arFrob_zpow_mem (i : ℤ) :
    w.arFrob K ^ i ∈ w.inertia K ↔ ↑(w.inertiaDeg K) ∣ i :=
  (w.arFrob_order_aux K).1 i

theorem exists_zpow_arFrob {g : Gal(L/K)} (hg : g ∈ w.decomp K) :
    ∃ i : ℤ, g * w.arFrob K ^ (-i) ∈ w.inertia K :=
  (w.arFrob_order_aux K).2 g hg

end OAI.NumberTheory.Langlands.FinPlace
