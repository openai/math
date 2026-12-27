module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeriesBasic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Circle.Circle

/-!
# Supremum and reciprocal estimates

Cauchy's estimate in the archimedean and ultrametric cases. For reciprocals
we assume a (possibly very weak) uniform lower bound on the closed disk, to
avoid an affinoid Nullstellensatz, and a sharper bound on the boundary. For
polynomials without zeros we use geometric series on linear factors, and
then take truncations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.DiskSeries

open scoped PowerSeries
open Filter Topology

variable {K : Type} [NontriviallyNormedField K] {r : ℝ}

variable [CompleteSpace K]

private theorem close_trunc (f : DiskSeries K r) {R ε : ℝ} (hR : 0 ≤ R)
    (hr : R < r) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : K, ∀ hz : ‖z‖ ≤ R,
      |‖eval z (hz.trans_lt hr) f‖ - ‖(f.val.trunc n).eval z‖| < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_tsum_nat (s := {z : K | ‖z‖ ≤ R})
      (f := fun i z ↦ f.val.coeff i * z ^ i) (f.converges hR hr) (by
        intro i z hz
        rw [norm_mul, norm_pow]
        change ‖z‖ ≤ R at hz
        gcongr)) _ hε] with n hn
  intro z hz
  refine (abs_norm_sub_norm_le _ _).trans_lt ?_
  simpa [eval_apply, dist_eq_norm, PowerSeries.trunc_apply, Polynomial.eval_finsetSum]
    using hn z hz

variable [CharZero K] [IsAlgClosed K]
variable (hc : IsUltrametricDist K ∨ ∀ n : ℕ, ‖(n : K)‖ = n)
include hc

theorem cauchy (f : DiskSeries K r) {a : K} {B : ℝ} (ha : ‖a‖ < r)
    (h : ∀ z : K, ∀ hz : ‖z‖ = ‖a‖, ‖eval z (hz.trans_lt ha) f‖ ≤ B) (n : ℕ) :
    ‖f.val.coeff n‖ * ‖a‖ ^ n ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop n).and
    (close_trunc f (norm_nonneg _) ha hε)).exists
  simpa [PowerSeries.coeff_trunc, hm] using Y.MW.Circle.coeff_le hc
    (p := f.val.trunc m) (r := a) (A := B + ε)
    (fun z hz ↦ by linarith [(abs_lt.mp (hm' z hz.le)).1, h z hz]) n

theorem cauchy_unit (f : DiskSeries K r) {B : ℝ} (hr : 1 < r)
    (h : ∀ z : K, ∀ hz : ‖z‖ = 1, ‖eval z (hz.trans_lt hr) f‖ ≤ B) (n : ℕ) :
    ‖f.val.coeff n‖ ≤ B := by
  simpa using cauchy hc f (a := 1) (by simpa)
    (fun z hz ↦ h z (hz.trans (norm_one))) n

theorem disk_max (f : DiskSeries K r) {B : ℝ} (hr : 1 < r)
    (h : ∀ z : K, ∀ hz : ‖z‖ = 1, ‖eval z (hz.trans_lt hr) f‖ ≤ B)
    {z : K} (hz : ‖z‖ ≤ 1) :
    ‖eval z (hz.trans_lt hr) f‖ ≤ B := by
  rcases hz.eq_or_lt with hz|hz
  · exact h z hz
  have hB := (norm_nonneg _).trans (h _ norm_one)
  let x := ‖eval z (hz.trans hr) f‖
  change x ≤ B
  have H (m : ℕ) : x ^ m ≤ B ^ m * (1 - ‖z‖)⁻¹ := by
    unfold x
    rw [← norm_pow, ← map_pow]
    refine (hasSum_eval (f ^ m) z (hz.trans hr)).norm_le_of_bounded
      ((hasSum_geometric_of_lt_one (norm_nonneg _) hz).mul_left (B ^ m)) fun i ↦ ?_
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right (cauchy_unit hc (f ^ m) hr (fun t ht ↦ ?_) i) (by positivity)
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ ht) _
  by_contra! hlt
  have hx := hB.trans_lt hlt
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB hx.le)
    ((div_lt_one hx).mpr hlt)).eventually
      (gt_mem_nhds (sub_pos.mpr hz))).exists
  rw [div_pow, div_lt_iff₀ (pow_pos hx _)] at hm
  have := H m
  rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr hz)] at this
  linarith

omit hc [CharZero K] [CompleteSpace K] in
private theorem recip_polynomial (p : Polynomial K) (hp : ∀ z : K, ‖z‖ ≤ 1 → p.eval z ≠ 0) :
    ∃ s > 1, ∃ g : DiskSeries K s, g * Polynomial.aeval X p = 1 := by
  have hs := IsAlgClosed.splits p
  induction hs using Submonoid.closure_induction with
  | one => exact ⟨2, one_lt_two, 1, by simp⟩
  | mul p q _ _ i j =>
    simp only [Polynomial.eval_mul, ne_eq, mul_eq_zero, not_or] at hp
    obtain ⟨r, hr, f, hf⟩ := i (fun z hz ↦ (hp z hz).1)
    obtain ⟨s, hs, g, hg⟩ := j (fun z hz ↦ (hp z hz).2)
    replace hf := congrArg (res (min_le_left r s)) hf
    replace hg := congrArg (res (min_le_right r s)) hg
    rw [map_mul, ← Polynomial.aeval_algHom_apply, res_X, map_one] at hf hg
    exact ⟨min r s, lt_min hr hs, res (min_le_left r s) f * res (min_le_right r s) g,
      by rw [map_mul, mul_mul_mul_comm, hf, hg, one_mul]⟩
  | mem p h =>
    rcases h with ⟨a, rfl⟩|⟨a, rfl⟩
    · have ha : a ≠ 0 := by simpa using hp 1 (by simp)
      exact ⟨2, one_lt_two, algebraMap _ _ a⁻¹,
        by rw [Polynomial.aeval_C, ← map_mul, inv_mul_cancel₀ ha, map_one]⟩
    have ha : 1 < ‖a‖ := by
      by_contra! h'
      exact hp (-a) (by simpa) (by simp)
    have h0 := zero_lt_one.trans ha
    let u : Kˣ := Units.mk0 (-a) (neg_ne_zero.mpr (norm_pos_iff.mp h0))
    have hu : (u : K) = -a := rfl
    refine ⟨‖a‖, ha, -⟨PowerSeries.invUnitsSub u, ?_⟩, ?_⟩
    swap
    · intro t ht ht'
      refine ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one h0).mpr ht')).mul_left ‖a‖⁻¹).congr fun n ↦ ?_
      simp [one_divp, hu, pow_succ, div_pow]
      ring
    · apply val_injective
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_add, val_X, map_neg, val_mk,
        AlgHom.commutes, PowerSeries.algebraMap_eq, map_one, neg_mul, ← mul_neg]
      convert PowerSeries.invUnitsSub_mul_sub u using 1
      rw [hu, map_neg]
      ring

theorem inv_cauchy_unit (f : DiskSeries K r) {B L : ℝ} (hr : 1 < r)
    (hL : 0 < L) (hB : 0 < B)
    (hl : ∀ z : K, ∀ hz : ‖z‖ ≤ 1, L ≤ ‖eval z (hz.trans_lt hr) f‖)
    (h : ∀ z : K, ∀ hz : ‖z‖ = 1, B ≤ ‖eval z (hz.trans_lt hr) f‖) (n : ℕ) :
    ‖(f.val⁻¹).coeff n‖ ≤ B⁻¹ := by
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio B)
    (tendsto_inv₀ hB.ne')) ?_
  filter_upwards [Ioo_mem_nhdsLT hB] with b hb
  change ‖_‖ ≤ b⁻¹
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop n).and
    (close_trunc f zero_le_one hr (lt_min hL (sub_pos.mpr hb.2)))).exists
  let p := f.val.trunc m
  obtain ⟨s, hs, g, hg⟩ := recip_polynomial p (by
    intro z hz
    apply norm_pos_iff.mp
    unfold p
    linarith [(abs_lt.mp (hm' z hz)).2, min_le_left L (B - b), hl z hz])
  have bound (z : K) (hz : ‖z‖ = 1) : ‖eval z (hz.trans_lt hs) g‖ ≤ b⁻¹ := by
    rw [← one_div, le_div_iff₀ hb.1]
    have he := congrArg (eval z (hz.trans_lt hs)) hg
    rw [map_mul, ← Polynomial.aeval_algHom_apply, eval_X, map_one,
      show Polynomial.aeval z p = p.eval z from rfl] at he
    conv_rhs => rw [← norm_one (α := K), ← he, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold p
    linarith [(abs_lt.mp (hm' z hz.le)).2, min_le_right L (B - b), h z hz]
  have hf := norm_pos_iff.mp (hL.trans_le (hl 0 (by simp)))
  rw [eval_at_zero] at hf
  have hi := PowerSeries.inv_mul_cancel _ hf
  have hv := congrArg val hg
  rw [map_mul, ← Polynomial.aeval_algHom_apply, val_X, map_one] at hv
  have hd : PowerSeries.X ^ m ∣ Polynomial.aeval PowerSeries.X p - f.val := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    simp [p, PowerSeries.trunc_apply, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hi]
  have hd' : PowerSeries.X ^ m ∣ f.val⁻¹ - g.val := by
    have hd' := dvd_mul_of_dvd_left hd (g.val * f.val⁻¹)
    convert hd' using 1
    linear_combination -f.val⁻¹ * hv + g.val * hi
  have he := PowerSeries.X_pow_dvd_iff.mp hd' n hm
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact cauchy_unit hc g hs bound n

end BSD.P4.DiskSeries

namespace BSD.P4.Y.MW.Pad

open PowerSeries

variable {K : Type*} [NormedField K] {b : ℝ}

private theorem join_cost (hb : 1 ≤ b) (h : IsUltrametricDist K ∨ 2 ≤ b)
    {x y : K} {A : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ b * A) :
    ‖x + y‖ ≤ b ^ 2 * A := by
  have hA := (norm_nonneg _).trans hx
  rcases h with _|h
  · exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (hx.trans (le_mul_of_one_le_left hA (one_le_pow₀ hb)))
      (hy.trans (mul_le_mul_of_nonneg_right (by nlinarith) hA)))
  · apply (norm_add_le ..).trans
    nlinarith [mul_nonneg (show 0 ≤ b ^ 2 - b - 1 by nlinarith) hA]

private theorem chop (hb : 1 ≤ b) (h : IsUltrametricDist K ∨ 2 ≤ b)
    {r : ℕ} (g : Fin r → K⟦X⟧)
    (hcol : ∀ (i : Fin r) n, n ≤ i.val → (g i).coeff n = if n = i.val then 1 else 0)
    (hcost : ∀ i n, ‖(g i).coeff n‖ ≤ b)
    (f : K⟦X⟧) {A : ℝ} (hA : ∀ n, ‖f.coeff n‖ ≤ A)
    (k : ℕ) (hk : k ≤ r) :
    ∃ a : Fin r → K, (∀ i, ‖a i‖ ≤ b ^ (2*k) * A) ∧
      let R := f - ∑ i, a i • g i
      (X ^ k ∣ R) ∧ ∀ n, ‖R.coeff n‖ ≤ b ^ (2*k) * A := by
  have A0 := (norm_nonneg _).trans (hA 0)
  induction k with
  | zero => exact ⟨0, by simpa [A0] using hA⟩
  | succ k ih =>
    obtain ⟨a, ha, he, hc⟩ := ih (by omega)
    let R := f - ∑ i, a i • g i
    let j : Fin r := ⟨k, hk⟩
    let x := R.coeff k
    have hx : ‖x‖ ≤ b ^ (2*k) * A := hc k
    rw [Nat.mul_succ, pow_add, mul_comm _ (b ^ 2), mul_assoc]
    refine ⟨fun i ↦ a i + if i = j then x else 0, fun i ↦ join_cost hb h (ha i) ?_, ?_⟩
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hb)
      split
      · exact hx
      · rw [norm_zero]
        positivity
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true, ← sub_sub]
    change (X ^ (k+1) ∣ R - x • g j) ∧ _
    constructor
    · rw [X_pow_dvd_iff] at he ⊢
      intro n hn
      rw [map_sub, map_smul, hcol j n (Nat.lt_succ_iff.mp hn)]
      change _ - _ • (if n = k then _ else _) = _
      split
      · subst n
        simp [x]
      · rw [smul_zero, sub_zero]
        exact he n (by omega)
    · intro n
      rw [map_sub, map_smul, sub_eq_add_neg]
      apply join_cost hb h (hc n)
      rw [norm_neg, norm_smul, mul_comm]
      exact mul_le_mul (hcost _ _) hx (norm_nonneg _) (by positivity)

lemma norm_sum_factor {r : ℕ} {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C)
    (h : IsUltrametricDist K ∨ r ≤ C)
    (f : Fin r → K) (hf : ∀ i, ‖f i‖ ≤ B) : ‖∑ i, f i‖ ≤ C * B := by
  rcases h with _ | h
  · refine le_trans ?_ (le_mul_of_one_le_left hB hC)
    suffices ∀ s : Finset (Fin r), ‖∑ i ∈ s, f i‖ ≤ B from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf i) ih)
  · refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ ↦ hf i)).trans ?_)
    simpa using mul_le_mul_of_nonneg_right h hB

/-- Triangular Laurent-jet recovery. Columns have the form
(X^i u_i d), where the (u_i) have bounded coefficients and
constant term one; (d) is a common invertible series. -/
theorem triangular_lift (hb : 1 ≤ b) (h : IsUltrametricDist K ∨ 2 ≤ b)
    {r : ℕ} (d : K⟦X⟧) (u f : Fin r → K⟦X⟧)
    (hf : ∀ i : Fin r, f i = X ^ i.val * u i * d)
    (h₀ : ∀ i, (u i).coeff 0 = 1)
    (hcost : ∀ i n, ‖(u i).coeff n‖ ≤ b)
    (hd : d.constantCoeff ≠ 0) {A : ℝ} (hA : ∀ n, ‖(d⁻¹).coeff n‖ ≤ A)
    {F : ℝ} (hF : 1 ≤ F) (hr : IsUltrametricDist K ∨ (r : ℝ) ≤ F) :
    ∃ T : (Fin r → K) →ₗ[K] (Fin r → K),
      (∀ x (i : Fin r), (∑ j, T x j • f j).coeff i.val = x i) ∧
      ∀ x (C : ℝ), 0 ≤ C → (∀ j, ‖x j‖ ≤ C) → ∀ i,
        ‖T x i‖ ≤ F * (b ^ (2*r) * A * C) := by
  let g (i : Fin r) := X ^ i.val * u i
  have A0 := (norm_nonneg _).trans (hA 0)
  have column (j : Fin r) :
      ∃ a : Fin r → K, (∀ i, ‖a i‖ ≤ b ^ (2*r) * A) ∧
        ∀ i : Fin r, (∑ k, a k • f k).coeff i.val = if i = j then 1 else 0 := by
    obtain ⟨a, ha, he, _⟩ := chop hb h g
      (fun i n hn ↦ by
        unfold g
        rw [coeff_X_pow_mul']
        rcases hn.eq_or_lt with eq|lt
        · subst n
          simp only [le_refl, _root_.ite_true, Nat.sub_self, h₀]
        · simp [lt.not_ge, lt.ne])
      (fun i n ↦ by
        unfold g
        rw [coeff_X_pow_mul']
        split
        · exact hcost _ _
        · rw [norm_zero]; positivity)
      (X ^ j.val * d⁻¹) (A := A) (fun n ↦ by
        rw [coeff_X_pow_mul']
        split
        · exact hA _
        · rwa [norm_zero])
      r le_rfl
    have H := dvd_mul_of_dvd_left he d
    unfold g at H
    rw [sub_mul, mul_assoc, PowerSeries.inv_mul_cancel d hd, mul_one, Finset.sum_mul] at H
    simp only [smul_mul_assoc, ← hf] at H
    refine ⟨a, ha, fun i ↦ ?_⟩
    have hi := X_pow_dvd_iff.mp H i.val i.isLt
    rw [map_sub, sub_eq_zero, coeff_X_pow] at hi
    simpa only [← Fin.ext_iff] using hi.symm
  choose a ha he using column
  let T : (Fin r → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun x i ↦ ∑ j, x j * a j i
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }
  refine ⟨T, fun x i ↦ ?_, fun x C hC hx i ↦ ?_⟩
  · change (∑ k, (∑ j, x j * a j k) • f k).coeff i.val = _
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm, map_sum]
    simp [← Finset.smul_sum, he]
  · change ‖∑ j, x j * a j i‖ ≤ _
    refine norm_sum_factor (by positivity) hF hr _ (fun j ↦ ?_)
    rw [mul_comm, norm_mul]
    exact mul_le_mul (ha j i) (hx j) (norm_nonneg _) (by positivity)

end BSD.P4.Y.MW.Pad

end OAI.NumberTheory.BirchSwinnertonDyer
