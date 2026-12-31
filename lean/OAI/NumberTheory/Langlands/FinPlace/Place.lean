module

public import OAI.NumberTheory.Langlands.Lifts
public import OAI.NumberTheory.Langlands.FinPlace.RowSource

import OAI.NumberTheory.Langlands.FinPlace.InertiaRestrict

/-!
# Finite places and rows under restriction (located fields)

Restriction of the inertia and decomposition groups, and the Frobenius powers modulo inertia.
Precise image and cardinality per fiber of restriction of labels within one row.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

open GField

variable {K₀ K₁ K : GField} (v : FinPlace K) (h : K₀ ≤ K)

/-- Restriction along inclusion. -/
abbrev below : FinPlace K₀ := v.restrict (incl h)

@[simp] lemma p_below : (v.below h).p = v.p := p_restrict ..

@[simp] lemma below_refl (h : K ≤ K) : v.below h = v := by
  rw [below, incl, LField.incl_refl, restrict_id]

@[simp] lemma below_below (h₀ : K₀ ≤ K₁) (h₁ : K₁ ≤ K) :
    (v.below h₁).below h₀ = v.below (h₀.trans h₁) := by
  rw [below, below, ← restrict_comp, incl, incl, LField.incl_comp_incl]

lemma smul_below (g : K.G) :
    (g • v).below h = res h g • v.below h :=
  v.restrict_smul_of_commutes _ (incl_res h g)

private lemma res_eq :
    letI : Algebra K₀ K := (incl h).toAlgebra
    res h = AlgEquiv.restrictNormalHom K₀ := by
  let : Algebra K₀ K := (incl h).toAlgebra
  refine MonoidHom.ext fun g => DFunLike.ext _ _ fun x => (incl h).injective ?_
  exact (incl_res h g x).trans (g.restrictNormal_commutes K₀ x).symm

lemma map_res_decomp :
    (v.decomp ℚ).map (res h) = (v.below h).decomp ℚ := by
  let : Algebra K₀ K := (incl h).toAlgebra
  rw [res_eq]
  exact map_decomp _ rfl

lemma map_res_inertia :
    (v.inertia ℚ).map (res h) = (v.below h).inertia ℚ := by
  let : Algebra K₀ K := (incl h).toAlgebra
  rw [res_eq]
  exact map_inertia _ rfl

lemma res_decomp {g} (hg : g ∈ v.decomp ℚ) :
    res h g ∈ (v.below h).decomp ℚ := by rw [← map_res_decomp]; exact ⟨_, hg, rfl⟩

lemma res_inertia {g} (hg : g ∈ v.inertia ℚ) :
    res h g ∈ (v.below h).inertia ℚ := by rw [← map_res_inertia]; exact ⟨_, hg, rfl⟩

variable {v}

/-- Restriction of an inertia coset. -/
def Row.below (r : v.Row) : (v.below h).Row :=
  (v.below h).row (res h r.rep)

variable (v)

@[simp] lemma row_below (g) :
    (v.row g).below h = (v.below h).row (res h g) := by
  rw [Row.below, row_eq, ← map_inv, ← map_mul]
  exact v.res_inertia h (v.row_eq.mp (Row.row_rep _))

variable {v}

lemma Row.source_below (r : v.Row) :
    (r.below h).source = r.source.below h := by
  obtain ⟨g, rfl⟩ := v.row_surjective r
  rw [row_below, source_row, source_row, smul_below, map_inv]

open _root_.NumberField in
lemma Row.step_pow_below (r : v.Row) (n : ℕ) :
    ((v.step ^ n) r).below h = ((v.below h).step ^ n) (r.below h) := by
  obtain ⟨g, rfl⟩ := v.row_surjective r
  obtain ⟨g', hg⟩ := v.row_surjective ((v.step ^ n) (v.row g))
  rw [← hg, row_below, row_below, eq_comm, row_pow_iff]
  intro x
  rw [p_below, FinPlace.below, abv_restrict, map_sub, map_pow, incl_res, incl_res]
  exact (v.row_pow_iff ..).mp hg.symm (RingOfIntegers.mapRingHom (incl h) x)

lemma Row.step_zpow_below (r : v.Row) (i : ℤ) :
    ((v.step ^ i) r).below h = ((v.below h).step ^ i) (r.below h) := by
  cases i with
  | ofNat n => simpa using r.step_pow_below h n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    apply ((v.below h).step ^ (n + 1)).injective
    rw [← step_pow_below, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
    simp

lemma IsFrobPow.res {g : K.G} {i} (hg : v.IsFrobPow g i) :
    (v.below h).IsFrobPow (GField.res h g) i := by
  have e := congrArg (Row.below h) (hg.row_mul 1)
  rw [mul_one, row_below, Row.step_zpow_below, row_below, map_one,
    step_zpow_row, neg_neg, mul_one] at e
  exact e

lemma Row.exists_res (r : v.Row) (x : K₀.G) :
    (∃ g, v.row g = r ∧ res h g = x) ↔ (v.below h).row x = r.below h := by
  constructor
  · rintro ⟨g, rfl, rfl⟩
    exact (v.row_below ..).symm
  · obtain ⟨g, rfl⟩ := v.row_surjective r
    rw [row_below, row_eq, ← map_res_inertia]
    rintro ⟨d, hd, he⟩
    exact ⟨d * g, row_mul_iff.mpr hd, by rw [map_mul, he, inv_mul_cancel_right]⟩

variable (v)

lemma exists_isFrobPow_res (x : K₀.G) (i) :
    (∃ g, v.IsFrobPow g i ∧ res h g = x) ↔ (v.below h).IsFrobPow x i := by
  unfold IsFrobPow
  rw [Row.exists_res, row_below, (v.isFrobPow_arFrob i).res h]

/-- Relative inertia subgroup. -/
@[expose] def inertiaKer : Subgroup K.G :=
  v.inertia ℚ ⊓ (res h).ker

/-- Relative ramification index. -/
@[expose] def relE : ℕ := v.ramIdx ℚ / (v.below h).ramIdx ℚ

lemma ramIdx_below_dvd : (v.below h).ramIdx ℚ ∣ v.ramIdx ℚ := by
  let : Algebra K₀ K := (incl h).toAlgebra
  exact ⟨_, ramIdx_tower (L := K₀) ℚ rfl⟩

lemma relE_mul : v.relE h * (v.below h).ramIdx ℚ = v.ramIdx ℚ :=
  Nat.div_mul_cancel (v.ramIdx_below_dvd h)

open Subgroup in
lemma card_inertiaKer : Nat.card (v.inertiaKer h) = v.relE h := by
  have hm := relIndex_inf_mul_relIndex ⊥ (res h).ker (v.inertia ℚ)
  rw [bot_inf_eq, relIndex_bot_left, relIndex_bot_left, relIndex_ker,
    map_res_inertia, card_inertia, card_inertia, inf_comm] at hm
  exact Nat.eq_of_mul_eq_mul_right ((v.below h).ramIdx_pos ℚ)
    (hm.trans (v.relE_mul h).symm)

lemma relE_pos : 0 < v.relE h := by rw [← card_inertiaKer]; exact Nat.card_pos

lemma inertiaKer_iff (g g') :
    g * g'⁻¹ ∈ v.inertiaKer h ↔ v.row g = v.row g' ∧ res h g = res h g' := by
  rw [inertiaKer, Subgroup.mem_inf, MonoidHom.mem_ker, map_mul, map_inv,
    mul_inv_eq_one, row_eq]

/-- Relative inertia acts simply transitively on a fiber within a row. -/
@[expose] def equivRowFiber (g) :
    v.inertiaKer h ≃ {x // v.row x = v.row g ∧ res h x = res h g} where
  toFun d := ⟨d.val * g, by rw [← inertiaKer_iff, mul_inv_cancel_right]; exact d.property⟩
  invFun x := ⟨x.val * g⁻¹, (v.inertiaKer_iff ..).mpr x.property⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_right ..)
  right_inv _ := Subtype.ext (inv_mul_cancel_right ..)

lemma card_row_fiber {r : v.Row} {x} (hx : (v.below h).row x = r.below h) :
    Nat.card {g // v.row g = r ∧ res h g = x} = v.relE h := by
  obtain ⟨g, rfl, rfl⟩ := (r.exists_res ..).mpr hx
  rw [← Nat.card_congr (v.equivRowFiber h g), card_inertiaKer]

end OAI.NumberTheory.Langlands.FinPlace
