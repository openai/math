module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FixedPlaces
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Valuation subrings and centers

At a place of residue characteristic larger than every standard integer, the logarithmic
absolute value vanishes on the elements algebraic over ℚ. At the remaining places,
`Place.trim` removes bounded errors by an additive projection. In both cases
the valuation ring `Place.O` contains the algebraic elements, so points on a
proper variety over a number field have centers.
-/

public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

-- Use a projection along the convex subspace of limited elements.
private lemma exists_trim (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (moving : Prop) :
    ∃ t : R →+ R, Monotone t ∧ (moving → ∀ x, t x = x) ∧
      (¬moving → ∀ x, Limited x → t x = 0) ∧ ∀ x, Limited (x - t x) := by
  by_cases m : moving
  · exact ⟨.id _, monotone_id, fun _ _ => rfl, fun h => (h m).elim,
      fun x => by simpa using (Limited.zero (K := R))⟩
  let p : Submodule ℚ R :=
    { carrier := {x | Limited x}
      zero_mem' := Limited.zero
      add_mem' := Limited.add
      smul_mem' := fun c _ hx => by
        rw [Rat.smul_def]
        exact (Limited.ratCast c).mul hx }
  obtain ⟨q, h⟩ := p.exists_isCompl
  let t := (q.projection p h.symm).toAddMonoidHom
  have Hz (x) : Limited x → t x = 0 :=
    (Submodule.projection_apply_eq_zero_iff h.symm).mpr
  have Hd (x) : Limited (x - t x) := Submodule.sub_projection_mem h.symm x
  refine ⟨t, ?_, fun hm => (m hm).elim, fun _ => Hz, Hd⟩
  suffices ∀ x : R, 0 ≤ x → 0 ≤ t x by
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    exact this _ (sub_nonneg.mpr hab)
  intro x hx
  rcases le_total 0 (t x) with ht | ht
  · exact ht
  · exact (Hz x ((Hd x).of_le hx (by simpa using sub_le_sub_left ht x))).ge

private lemma contains_algebraic {K : Type} [Field K] [CharZero K]
    (V : ValuationSubring K) (h : ∀ n : ℕ, (n : K)⁻¹ ∈ V)
    {x : K} (hx : IsAlgebraic ℚ x) : x ∈ V := by
  have hq (q : ℚ) : (q : K) ∈ V := by
    rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem V _) (h _)
  let : Algebra ℚ V := ((Rat.castHom K).codRestrict V hq).toAlgebra
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.isIntegral.tower_top (A := V))
  exact y.property

variable {C : Type u} {M : ManySortedModel C} [M.Basic]
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Place

variable (v : M.Place F)

/-- An additive choice of representatives of local log values.
At non-moving places we take them modulo limited elements. -/
def trim : M.R →+ M.R :=
  (exists_trim M.R v.Moving).choose

lemma trim_mono : Monotone v.trim :=
  (exists_trim M.R v.Moving).choose_spec.1

lemma trim_moving (h : v.Moving) (x : M.R) : v.trim x = x :=
  (exists_trim M.R v.Moving).choose_spec.2.1 h x

lemma trim_limited (h : ¬ v.Moving) {x : M.R} (hx : Limited x) : v.trim x = 0 :=
  (exists_trim M.R v.Moving).choose_spec.2.2.1 h x hx

lemma limited_sub_trim (x : M.R) : Limited (x - v.trim x) :=
  (exists_trim M.R v.Moving).choose_spec.2.2.2 x

variable [M.NumberFieldTheory F]

lemma trim_step (h : ¬ v.Moving) : v.trim v.step = 0 :=
  v.trim_limited h (v.limited_step h)

lemma trim_logAbs_nat (n : ℕ) : v.trim (M.logAbs (n : M.ty F) v) = 0 := by
  by_cases h : v.Moving
  · rw [v.logAbs_natCast_of_moving h, map_zero]
  · exact v.trim_limited h (v.limited_logAbs_natCast n)

private lemma add {x y : M.ty F}
    (hx : v.trim (M.logAbs x v) ≤ 0) (hy : v.trim (M.logAbs y v) ≤ 0) :
    v.trim (M.logAbs (x + y) v) ≤ 0 := by
  obtain h | h := eq_or_ne (x + y) 0
  · simp [h]
  apply (v.trim_mono (Cost.le_iff.mp (M.logAbs_add_le h) v)).trans
  rw [Cost.add_apply, Cost.sup_apply, Cost.sup_apply, Cost.zero_apply]
  have h2 : v.trim (M.logAbs (2 : M.ty F) v) = 0 := by simpa using v.trim_logAbs_nat 2
  rw [map_add, v.trim_mono.map_max, v.trim_mono.map_max, h2, map_zero, max_self, add_zero]
  exact max_le hx hy

private lemma mul {x y : M.ty F}
    (hx : v.trim (M.logAbs x v) ≤ 0) (hy : v.trim (M.logAbs y v) ≤ 0) :
    v.trim (M.logAbs (x * y) v) ≤ 0 := by
  obtain rfl | hx' := eq_or_ne x 0
  · simp
  obtain rfl | hy' := eq_or_ne y 0
  · simp
  rw [M.logAbs_mul hx' hy', Cost.add_apply, map_add]
  exact add_nonpos hx hy

/-- Valuation ring corresponding to trimmed log absolute values.
(The convention is that logs evaluate to zero at zero.) -/
def O : ValuationSubring (M.ty F) where
  carrier := {x | v.trim (M.logAbs x v) ≤ 0}
  zero_mem' := show v.trim (M.logAbs (0 : M.ty F) v) ≤ 0 by simp
  one_mem' := show v.trim (M.logAbs (1 : M.ty F) v) ≤ 0 by simp
  add_mem' := add v
  neg_mem' {x} h := show v.trim (M.logAbs (-x) v) ≤ 0 by rwa [M.logAbs_neg]
  mul_mem' := mul v
  mem_or_inv_mem' x := by
    change v.trim (M.logAbs x v) ≤ 0 ∨ v.trim (M.logAbs x⁻¹ v) ≤ 0
    rw [M.logAbs_inv, Cost.neg_apply, map_neg, neg_nonpos]
    exact le_total ..

lemma mem_O {x : M.ty F} : x ∈ v.O ↔ v.trim (M.logAbs x v) ≤ 0 := Iff.rfl

lemma isUnit_O (x : v.O) :
    IsUnit x ↔ (x : M.ty F) ≠ 0 ∧ v.trim (M.logAbs (x : M.ty F) v) = 0 := by
  rw [Submonoid.isUnit_iff_and, v.mem_O, M.logAbs_inv, Cost.neg_apply, map_neg, neg_nonpos,
    (v.mem_O.mp x.2).ge_iff_eq]

lemma mem_O_moving (h : v.Moving) {x : M.ty F} : x ∈ v.O ↔ v.abv x ≤ 1 := by
  rw [v.mem_O, v.trim_moving h, M.logAbs_apply]
  exact ⟨fun h1 => le_of_not_gt fun h2 => (M.log_pos h2).not_ge h1, M.log_nonpos (v.abv.nonneg _)⟩

lemma algebraic_mem_O {x : M.ty F} (hx : IsAlgebraic ℚ x) : x ∈ v.O :=
  contains_algebraic v.O (fun n => by
    rw [v.mem_O, M.logAbs_inv, Cost.neg_apply, map_neg, v.trim_logAbs_nat, neg_zero]) hx

end Place

/-- Local trimmed comparison implies comparison of means up to a limited error.
Here we rely on countable saturation via `fixedCost`. -/
lemma mean_trim_le [M.NumberFieldTheory F] [M.Saturated] {μ ν : M.Cost F}
    (h : ∀ v : M.Place F, v.trim (μ v) ≤ v.trim (ν v)) :
    ∃ n : ℕ, M.mean μ ≤ M.mean ν + n := by
  have ht (v : M.Place F) : v.trim ((μ - ν) v) ≤ 0 := by
    rw [Cost.sub_apply, map_sub]
    exact sub_nonpos.mpr (h v)
  have hf (v : M.Place F) : ∃ n : ℕ, (μ - ν) v ≤ n := by
    obtain ⟨n, hn⟩ := v.limited_sub_trim ((μ - ν) v)
    have hn' := sub_le_iff_le_add.mp ((le_abs_self _).trans hn)
    exact ⟨n, hn'.trans (add_le_of_nonpos_right (ht v))⟩
  obtain ⟨n, hn⟩ := M.fixedCost _ hf (fun v hv => by simpa only [v.trim_moving hv] using ht v)
  rw [M.mean_sub] at hn
  exact ⟨n, sub_le_iff_le_add'.mp hn⟩

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
