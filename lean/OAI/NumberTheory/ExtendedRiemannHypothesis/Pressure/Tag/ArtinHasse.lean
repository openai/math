module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Defs

/-!
# Artin–Hasse integrality

We prove the integrality using the Dwork criterion rather than the Euler product.
-/

noncomputable section
open PowerSeries

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The Dwork criterion -/

section Criterion

private lemma coeff_mul_leading {K : Type*} [CommRing K] (n : ℕ) (f g : PowerSeries K)
    (hz : ∀ i < n, coeff i f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hij hn
    simp only [Finset.mem_antidiagonal] at hij
    rw [hz, zero_mul]
    simp only [Ne, Prod.mk.injEq] at hn
    change i < n
    omega

private lemma expand_zmod (f : PowerSeries (ZMod p)) :
    expand p hp.out.ne_zero f = f ^ p := by
  have h : map (frobenius (ZMod p) p) (expand p hp.out.ne_zero f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp.out.ne_zero
  rw [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _), map_id] at h
  exact h

/-- Evaluate the error of a partial solution to the functional equation.
At the next coefficient, the expansion part still matches and the mismatch
comes from taking the p-th power. -/
private lemma coeff_error {K : Type*} [CommRing K] {f g t : PowerSeries K}
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * g = f ^ p)
    {n : ℕ} (hn : 0 < n)
    (hl : ∀ i < n, coeff i (f - t) = 0) :
    coeff n (expand p hp.out.ne_zero t * g - t ^ p) = coeff n (f - t) * p := by
  have hz (i : ℕ) (hi : i ≤ n) : coeff i (expand p hp.out.ne_zero (f - t)) = 0 := by
    rw [coeff_expand]
    exact ite_eq_right_iff.mpr fun _ =>
      hl _ ((Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self hn hp.out.one_lt))
  have h : coeff n (expand p hp.out.ne_zero (f - t) * g) = 0 := by
    rw [coeff_mul_leading _ _ _ (fun i hi => hz i hi.le), hz n le_rfl, zero_mul]
  rw [map_sub, sub_mul, heq, map_sub, sub_eq_zero] at h
  have ht : constantCoeff t = 1 := by
    symm
    simpa [sub_eq_zero, h0] using hl 0 hn
  rw [map_sub, ← h, ← map_sub, ← (Commute.all f t).mul_geom_sum₂,
    coeff_mul_leading _ _ _ hl]
  simp [h0, ht]

/-- Dwork criterion: suppose `f` has constant term 1 over `K`, `A` has
residue field `𝔽_p` modulo `p`, and
`f(T)^p / f(T^p)` comes from `1 + p A[[T]]`.
Then every coefficient of `f` comes from `A`. -/
private theorem dwork {K A : Type*} [Field K] [CharZero K] [CommRing A]
    (φ : A →+* K) (r : A →+* ZMod p)
    (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    {f : PowerSeries K} {g : PowerSeries A}
    (hg : map r g = 1)
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * map φ g = f ^ p)
    (n : ℕ) :
    ∃ a, φ a = coeff n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, by simp [h0]⟩
    -- Lift the preceding coefficients.
    let t : PowerSeries A := mk fun i => if hi : i < n then (ih i hi).choose else 0
    have ht (i) (hi : i < n) : coeff i (f - map φ t) = 0 := by
      simp only [map_sub, coeff_map, t, coeff_mk, dite_eq_left hi, (ih i hi).choose_spec, sub_self]
    -- The error over A vanishes mod p by Frobenius.
    let E := expand p hp.out.ne_zero t * g - t ^ p
    have hE : map r E = 0 := by
      rw [show E = _ - _ from rfl, map_sub, map_mul, hg, map_pow, map_expand, expand_zmod,
        mul_one, sub_self]
    obtain ⟨a, ha⟩ := hr (coeff n E) (by rw [← coeff_map, hE, map_zero])
    refine ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero) ?_⟩
    calc
      _ = coeff n (map φ E) := by rw [coeff_map, ha, map_mul, map_natCast]
      _ = _ := by
        unfold E
        rw [map_sub, map_mul, map_pow, map_expand, coeff_error h0 heq hn ht, mul_comm]
        simp [t]

end Criterion

/-! ## Functional equation of the Artin–Hasse exponential -/

variable {K : Type*} [Field K]

variable (K) in
open scoped Classical in
/-- Logarithm of the Artin–Hasse exponential. -/
@[expose] public def logSeries (q : ℕ) : PowerSeries K :=
  mk fun n => if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0

open scoped Classical in
public lemma coeff_logSeries (q n : ℕ) :
    coeff n (logSeries K q) = if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0 :=
  coeff_mk _ _

public lemma constantCoeff_logSeries (q : ℕ) : constantCoeff (logSeries K q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]
  simp

public lemma hasSubst_logSeries (q : ℕ) : HasSubst (logSeries K q) :=
  .of_constantCoeff_zero' (constantCoeff_logSeries q)

variable [CharZero K]

variable (K) in
/-- Artin–Hasse exponential. -/
@[expose] public def series (q : ℕ) : PowerSeries K :=
  subst (logSeries K q) (exp K)

private lemma logSeries_eq :
    expand p hp.out.ne_zero (logSeries K p) + (p : K) • X = (p : K) • logSeries K p := by
  classical
  ext n
  rw [map_add, map_smul, map_smul, coeff_X]
  by_cases h : p ∣ n
  · have hn : n ≠ 1 := fun e => hp.out.not_dvd_one (e ▸ h)
    obtain ⟨m, rfl⟩ := h
    have he : (∃ j : ℕ, p * m = p ^ j) ↔ (∃ j : ℕ, m = p ^ j) := by
      constructor
      · rintro ⟨_ | j, hj⟩
        · rw [pow_zero] at hj; contradiction
        · rw [pow_succ'] at hj
          exact ⟨j, mul_left_cancel₀ hp.out.ne_zero hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, (pow_succ' ..).symm⟩
    rw [coeff_expand_mul, ite_eq_right hn, smul_zero, add_zero, coeff_logSeries, coeff_logSeries]
    simp only [he]
    split
    · rw [Nat.cast_mul, mul_inv, smul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    · rw [smul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ h, zero_add, coeff_logSeries]
    by_cases hn : n = 1
    · subst n
      rw [ite_eq_left rfl, ite_eq_left ⟨0, (pow_zero _).symm⟩, Nat.cast_one, inv_one]
    · rw [ite_eq_right hn, ite_eq_right]
      rintro ⟨_ | j, rfl⟩
      · exact hn (pow_zero _)
      · exact h (dvd_pow_self _ (Nat.succ_ne_zero _))

private lemma series_eq :
    expand p hp.out.ne_zero (series K p) * rescale (p : K) (exp K) = (series K p) ^ p := by
  rw [series, ← subst_pow (hasSubst_logSeries _), exp_pow_eq_rescale_exp,
    subst_rescale _ (hasSubst_logSeries _), ← logSeries_eq,
    subst_exp_add (.of_constantCoeff_zero' (by rw [constantCoeff_expand,
      constantCoeff_logSeries])) (.smul_X' _), rescale_eq_subst, expand_apply,
      subst_comp_subst_apply (hasSubst_logSeries _) (.X_pow hp.out.ne_zero), expand_apply]

private lemma constantCoeff_series (q : ℕ) : constantCoeff (series K q) = 1 := by
  rw [series, constantCoeff_eq, constantCoeff_subst (hasSubst_logSeries _),
    finsum_eq_single _ 0]
  · simp
  · intro i hi
    rw [map_pow, ← constantCoeff_eq, constantCoeff_logSeries, zero_pow hi, smul_zero]

/-! ## Integrality -/

private lemma coeff_rescale_aux {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A))
    (n : ℕ) :
    ∃ a, φ a = coeff n (rescale (p : K) (exp K)) ∧ r a = coeff n 1 := by
  rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp⟩
  let k := n.factorial.factorization p
  let m := ordCompl[p] n.factorial
  have hk : k < n := (Nat.factorization_def _ hp.out).trans_lt
    (padicValNat_factorial_lt_of_ne_zero p hn.ne')
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
    (hu m (Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero))
  refine ⟨b * p ^ (n - k), ?_, ?_⟩
  · have h : n.factorial = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm,
      ← map_natCast φ, ← map_mul]
    rw [h, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc (m : A), hb, one_mul,
      ← pow_add, Nat.add_sub_of_le hk.le, map_pow, map_natCast]
  · rw [map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero, coeff_one, ite_eq_right hn.ne']

private lemma coeff_lift {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A)) (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    (n : ℕ) :
    ∃ a, φ a = coeff n (series K p) := by
  choose g h₁ h₂ using coeff_rescale_aux φ r hu
  have hg : map φ (mk g) = rescale (p : K) (exp K) := by
    ext i; rw [coeff_map, coeff_mk, h₁]
  refine dwork (g := mk g) φ r hr ?_ (constantCoeff_series _) ?_ n
  · ext i; rw [coeff_map, coeff_mk, h₂]
  · rw [hg, series_eq]

/-- Integrality of the Artin–Hasse exponential for an absolute value above `p`. -/
public theorem integral {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (hv' : v p < 1) (n : ℕ) :
    v (coeff n (series K p)) ≤ 1 := by
  -- Use the lifting result with the localization of ℤ.
  let M : Submonoid ℤ :=
    { carrier := {z | v z = 1 ∧ IsUnit (z : ZMod p)}
      one_mem' := by simp
      mul_mem' := by
        rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨by rw [Int.cast_mul, map_mul, hx, hy, mul_one],
          by rw [Int.cast_mul]; exact hx'.mul hy'⟩ }
  let A := Localization M
  let φ : A →+* K :=
    IsLocalization.lift (M := M) (g := Int.castRingHom K) fun z => isUnit_iff_ne_zero.mpr <| by
      have h : v z.val = 1 := z.property.1
      exact fun he => zero_ne_one <| by rwa [show (z.val : K) = 0 from he, map_zero] at h
  let r : A →+* ZMod p :=
    IsLocalization.lift (M := M) (g := Int.castRingHom (ZMod p)) fun z => z.property.2
  have hu (m : ℕ) (hm : ¬p ∣ m) : IsUnit (m : A) := by
    have hm' : (m : ℤ) ∈ M := by
      constructor
      · rw [Int.cast_natCast]
        exact LocalData.av_natCast_of_not_dvd hp.out hv hv' hm
      · rw [Int.cast_natCast, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact hm
    simpa using IsLocalization.map_units A (⟨_, hm'⟩ : M)
  have hr (a) (ha : r a = 0) : (p : A) ∣ a := by
    obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
    have hb : (p : ℤ) ∣ b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast r]
      simp only [eq_intCast] at h
      rw [← h, map_mul, ha, zero_mul]
    rw [← (IsLocalization.map_units A d).dvd_mul_right, h]
    simpa using map_dvd (algebraMap ℤ A) hb
  obtain ⟨a, ha⟩ := coeff_lift φ r hu hr n
  obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
  have hvd : v (d.val : K) = 1 := d.property.1
  have he := congrArg (fun z => v (φ z)) h
  simp only [eq_intCast, map_mul, ha, map_intCast, hvd, mul_one] at he
  rw [he]
  exact hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
