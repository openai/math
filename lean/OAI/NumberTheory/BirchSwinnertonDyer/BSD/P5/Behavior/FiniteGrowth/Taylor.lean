module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Fractions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.ProfileFacts
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

variable {f g : ℂ → ℝ} {C : ℝ} {F : ℂ → ℂ}

/-- Taylor derivatives, starting with degree 1. -/
def yaw (n : ℕ) (f : ℂ → ℝ) (x : ℂ) := iteratedDeriv n (twPartial f) x

/-- Taylor terms, starting with degree 1. -/
def term (n : ℕ) (f : ℂ → ℝ) (x z : ℂ) :=
  yaw n f x * (z-x)^(n+1) / (n+1).factorial

def jet (k : ℕ) (f : ℂ → ℝ) (x z : ℂ) : ℂ :=
  f x + ∑ n ∈ Finset.range k, term n f x z

lemma yaw_add (hf : HarmonicAt f x) (hg : HarmonicAt g x) :
    yaw n (f+g) x = yaw n f x + yaw n g x := by
  have e : twPartial (f+g) =ᶠ[𝓝 x] twPartial f + twPartial g := by
    filter_upwards [hf.eventually,hg.eventually] with z hf hg using twPartial_add hf hg
  exact (e.iteratedDeriv_eq n).trans (iteratedDeriv_add
    (HarmonicAt.analyticAt_complex_partial hf).contDiffAt
    (HarmonicAt.analyticAt_complex_partial hg).contDiffAt)

lemma jet_add (hf : HarmonicAt f x) (hg : HarmonicAt g x) :
    jet k (f+g) x z = jet k f x z + jet k g x z := by
  simp only [jet, term, yaw_add hf hg, add_mul, add_div, Finset.sum_add_distrib,
    Pi.add_apply, Complex.ofReal_add]
  abel

lemma yaw_re (ha : AnalyticAt ℂ F x) (he : (fun z => (F z).re) =ᶠ[𝓝 x] f) :
    yaw n f x = iteratedDeriv (n+1) F x := by
  rw [yaw, iteratedDeriv_succ']
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [ha.eventually_analyticAt,he.eventuallyEq_nhds] with z ha he
  rw [← twPartial_congr he, twPartial_eq_deriv ha.differentiableAt.hasDerivAt]

lemma cauchy (n : ℕ) (hp : 0 < R) (ha : AnalyticOnNhd ℂ F (closedBall x R))
    (hb : ∀ z ∈ closedBall x R, ‖F z‖ ≤ C) :
    ‖iteratedDeriv n F x‖ ≤ n.factorial * C / R^n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hp
    (ha.differentiableOn.diffContOnCl_ball Subset.rfl)
    (fun z hz => hb z (sphere_subset_closedBall hz))

lemma yaw_le (n : ℕ) (hp : 0 < R) (hf : HarmonicOnNhd f (closedBall x R))
    (hb : ∀ z ∈ closedBall x R, ‖twPartial f z‖ ≤ C) :
    ‖yaw n f x‖ ≤ n.factorial * C / R^n :=
  cauchy n hp (fun z hz => HarmonicAt.analyticAt_complex_partial (hf z hz)) hb

lemma hasSum_term (hf : HarmonicOnNhd f (ball x R)) (hz : z ∈ ball x R) :
    HasSum (fun n => (term n f x z).re) (f z - f x) := by
  obtain ⟨G,ha,he⟩ := hf.exists_analyticOnNhd_ball_re_eq
  have hx : x ∈ ball x R := mem_ball_self (lt_of_le_of_lt dist_nonneg (mem_ball.mp hz))
  have ht : HasSum (fun n => term n f x z) (G z - G x) := by
    convert! (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_on_ball
      ha.differentiableOn hz) using 1
    · funext n
      rw [term, yaw_re (ha _ hx) (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))]
      simp only [smul_eq_mul]
      ring
    · simp
  rw [← he hz, ← he hx]
  exact Complex.reCLM.hasSum ht

lemma remainder_le (hk : 2 ≤ k) (hp : 0 < R)
    (hf : HarmonicOnNhd f (closedBall x R))
    (hb : ∀ y ∈ closedBall x R, ‖twPartial f y‖ ≤ C)
    (hz : ‖z-x‖ ≤ R / 2) :
    |f z - (jet k f x z).re| ≤ 2 * (C*‖z-x‖*(‖z-x‖/R)^2) := by
  have c := (norm_nonneg _).trans (hb _ (mem_closedBall_self hp.le))
  have hz' : z ∈ ball x R := by rw [mem_ball, dist_eq_norm]; linarith
  have hr : ‖z-x‖/R ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hs := (hasSum_nat_add_iff' k).mpr
    (hasSum_term (hf.mono ball_subset_closedBall) hz')
  rw [jet, Complex.add_re, Complex.re_sum, Complex.ofReal_re, ← sub_sub]
  refine hs.norm_le_of_bounded (hasSum_geometric_two.mul_right _) (fun n => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [term,norm_div,norm_mul,norm_pow, Complex.norm_natCast]
  calc
    _ ≤ ((n+k).factorial * C / R^(n+k)) * ‖z-x‖^(n+k+1) / (n+k).factorial := by
      gcongr ?_ * _ / (Nat.factorial ?_ : ℝ)
      · exact yaw_le _ hp hf hb
      · omega
    _ = (‖z-x‖/R)^n * (C*‖z-x‖*(‖z-x‖/R)^k) := by
      rw [div_pow, div_pow, pow_add R]
      field_simp
      ring
    _ ≤ _ := by
      gcongr ?_ * (_ * ?_)
      · gcongr
      · exact pow_le_pow_of_le_one (by positivity) (by linarith) hk

private def wind (s : Finset ℂ) (b : ℂ → ℝ) (z : ℂ) :=
  ∑ w ∈ s, b w * log ‖z-w‖

variable {s : Finset ℂ}

private lemma yaw_wind (hx : x ∉ s) (b : ℂ → ℝ) :
    yaw n (wind s b) x =
      ∑ w ∈ s, (b w : ℂ) * ((-1)^n * n.factorial / (x-w)^(n+1)) := by
  have e : twPartial (wind s b) =ᶠ[𝓝 x]
      (fun z => ∑ w ∈ s, (b w : ℂ) * (z-w)⁻¹) := by
    filter_upwards [s.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simpa [div_eq_mul_inv] using! (poles_jet y s b hy).2
  have ha (w) (hw : w ∈ s) : AnalyticAt ℂ (fun z => (z-w)⁻¹) x :=
    (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hx).symm)
  rw [yaw, e.iteratedDeriv_eq, iteratedDeriv_fun_sum
    (f := fun w z => (b w : ℂ) * (z-w)⁻¹)
    (fun w hw => (analyticAt_const.mul (ha w hw)).contDiffAt)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [iteratedDeriv_const_mul _ (ha w hw).contDiffAt,
    iteratedDeriv_comp_sub_const n (fun z : ℂ => z⁻¹),
    iteratedDeriv_eq_iterate]
  beta_reduce
  rw [iter_deriv_inv,
    show -1-(n:ℤ) = -((n+1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, div_eq_mul_inv]

lemma correction_range (k) (z) :
    correction k z = ∑ n ∈ Finset.range k, z^(n+1) / (n+1) := by
  refine Finset.sum_bij' (fun n _ => n-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_Ioc, Finset.mem_range] <;> try omega
  intro n hn
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hn.1]

lemma log_primary (k) (hne : z ≠ 1) :
    log ‖primary k z‖ = log ‖1-z‖ + (correction k z).re := by
  rw [primary, norm_mul, Complex.norm_exp,
    log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)) (exp_pos _).ne', log_exp]

lemma log_primary_ratio (k) (hx : x ≠ w) (hz : z ≠ w) :
    log ‖primary k ((x-z)/(x-w))‖ =
      log ‖z-w‖ - log ‖x-w‖ + (correction k ((x-z)/(x-w))).re := by
  have hn : (x-z)/(x-w) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (sub_ne_zero.mpr hx), sub_right_inj]; exact hz
  rw [log_primary k hn, one_sub_div (sub_ne_zero.mpr hx),
    show x-w-(x-z)=z-w by abel, norm_div,
    log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]

private lemma jet_wind (hx : x ∉ s) (hz : z ∉ s) (b : ℂ → ℝ) :
    wind s b z - (jet k (wind s b) x z).re =
      ∑ w ∈ s, b w * log ‖primary k ((x-z)/(x-w))‖ := by
  have e : ∑ n ∈ Finset.range k, term n (wind s b) x z =
      ∑ w ∈ s, -((b w : ℂ) * correction k ((x-z)/(x-w))) := by
    simp only [term, yaw_wind hx, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [correction_range, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [div_pow, show x-z = -1*(z-x) by ring, mul_pow, pow_succ (-1 : ℂ),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hxw : x-w ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hx).symm
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  rw [jet, e, Complex.add_re, Complex.ofReal_re, Complex.re_sum, wind, wind,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Complex.neg_re, Complex.re_ofReal_mul,
    log_primary_ratio k (ne_of_mem_of_not_mem hw hx).symm (ne_of_mem_of_not_mem hw hz).symm]
  ring

lemma correction_zero (k) : correction k 0 = 0 := by simp [correction_range]
lemma primary_zero (k) : primary k 0 = 1 := by simp [primary, correction_zero]

private lemma split (hx : ‖x‖ ≤ R) :
    centered P x = peel P (h.atoms R) + wind ((h.atoms R).erase x) (residue P) :=
  center_eq (fun ne => h.mem_atoms.mpr ⟨hx,ne⟩)

private lemma wind_harmonic :
    HarmonicAt (wind ((h.atoms R).erase x) (residue P)) x :=
  (poles_jet _ _ _ (Finset.notMem_erase _ _)).1

/-- Radial log expansion. The term at w = x is zero. -/
lemma radial_log (hk : 2 ≤ k) (hz : residue P z = 0) :
    Tendsto (fun R => ∑ w ∈ h.atoms R, residue P w * log ‖primary k ((x-z)/(x-w))‖)
      atTop (𝓝 (centered P x z - (jet k (centered P x) x z).re)) := by
  obtain ⟨A,_,hA⟩ := h.tail_growth
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id (a := 32*A*‖z-x‖^3)))
  filter_upwards [hA,eventually_gt_atTop (4*‖x‖),eventually_ge_atTop (8*‖z-x‖)]
    with R hA hx hz'
  have hR : 0 < R := lt_of_le_of_lt (by positivity) hx
  have hp := h.peel_harmonic 0 R
  have sub : closedBall x (R/4) ⊆ closedBall 0 (R/2) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have jb := remainder_le hk (show 0 < R/4 by positivity)
    (hp.mono (sub.trans (closedBall_subset_closedBall (by linarith))))
    (fun y hy => hA y (mem_closedBall_zero_iff.mp (sub hy)))
    (show ‖z-x‖ ≤ _ by linarith)
  have hx' : ‖x‖ ≤ R := by linarith
  have hz'' : z ∉ (h.atoms R).erase x := by simp [h.mem_atoms,hz]
  rw [← Finset.sum_erase (a := x) _ (by simp [primary_zero]),
    ← jet_wind (Finset.notMem_erase _ _) hz'', h.split hx',
    jet_add (hp x (mem_closedBall_zero_iff.mpr hx')) h.wind_harmonic,
    Pi.add_apply, Complex.add_re, norm_sub_rev, Real.norm_eq_abs]
  convert jb using 1
  · congr 1; ring
  · rw [id_eq]; field_simp; ring

lemma signed_bound :
    ∃ K > 0, ∀ R, 1 ≤ R → ‖∑ w ∈ h.atoms R, (residue P w : ℂ)/w^2‖ ≤ K := by
  obtain ⟨A,ha,hA⟩ := h.control_zero
  have := tailConst_pos
  refine ⟨2*tailConst*A + ‖yaw 1 (centered P 0) 0‖, by positivity, fun R hR => ?_⟩
  have hp := h.peel_harmonic 0 R
  have h0 : ‖(0:ℂ)‖ ≤ R := by rw [norm_zero]; positivity
  have yp : ‖yaw 1 (peel P (h.atoms R)) 0‖ ≤ 2*tailConst*A := by
    refine (yaw_le 1 (show 0 < R/2 by positivity)
      (hp.mono (closedBall_subset_closedBall (by linarith)))
      (fun y hy => (hA R hR).tail_le (closedBall_subset_closedBall (by linarith) hy))).trans ?_
    rw [Nat.factorial_one, Nat.cast_one]
    apply le_of_eq; field_simp
  have e : ∑ w ∈ h.atoms R, (residue P w : ℂ)/w^2 =
      yaw 1 (peel P (h.atoms R)) 0 - yaw 1 (centered P 0) 0 := by
    rw [h.split h0, yaw_add (hp _ (mem_closedBall_zero_iff.mpr h0)) h.wind_harmonic,
      yaw_wind (Finset.notMem_erase _ _), Finset.sum_erase _ (by simp)]
    simp [div_eq_mul_inv]
  rw [e]
  exact (norm_sub_le ..).trans (add_le_add yp le_rfl)

open Polynomial in
/-- The radial genus two expansion at zero. -/
lemma radial_two :
    ∃ J : Polynomial ℂ, J.natDegree ≤ 2 ∧ J.eval 0 = (regular P 0 : ℂ) ∧
      ∀ z, residue P z = 0 →
        Tendsto (fun R => ∑ w ∈ h.atoms R, logTerm (residue P) 2 w z) atTop
          (𝓝 (centered P 0 z - (J.eval z).re)) := by
  let J := Polynomial.C (centered P 0 0 : ℂ) +
    (Polynomial.C (yaw 0 (centered P 0) 0) * X +
      Polynomial.C (yaw 1 (centered P 0) 0 / 2) * X^2)
  refine ⟨J, ?_, by simp [J,centered], fun z hz => ?_⟩
  · dsimp only [J]
    compute_degree!
  have e : J.eval z = jet 2 (centered P 0) 0 z := by
    norm_num [J, jet, term, Finset.sum_range_succ, Nat.factorial]; ring
  rw [e]
  simpa [logTerm] using h.radial_log (x := 0) le_rfl hz

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
