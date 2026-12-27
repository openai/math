module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Moment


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

variable {E : Type} [NormedAddCommGroup E] {b : ℂ → ℝ} {a : ℂ → ℂ → E}

include h in
private lemma normal_of (hs : Summable (invWeight P (k+1)))
    (zero : ∀ w, residue P w = 0 → a w = 0)
    (cont : ∀ w z, residue P z = 0 → ContinuousAt (a w) z)
    (hi : ∀ w, LocallyIntegrable (a w))
    (far : ∀ R : ℝ, 0 < R → ∃ C, ∀ w z, 2*R < ‖w‖ → ‖z‖ ≤ R →
      ‖a w z‖ ≤ invWeight P (k+1) w * C) :
    Normal (residue P) a := by
  have claim {K : Set ℂ} (hK : IsCompact K) :
      ∃ u : ℂ → ℝ, Summable u ∧ (∀ w, 0 ≤ u w) ∧
        ∀ᶠ w in cofinite, ∀ z ∈ K, ‖a w z‖ ≤ u w := by
    obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
    obtain ⟨C,hC⟩ := far R hR
    have nn w := mul_nonneg (invWeight_nonneg P (k+1) w) (abs_nonneg C)
    refine ⟨_, hs.mul_right |C|, nn, ?_⟩
    filter_upwards [(h.atoms (2*R)).eventually_cofinite_notMem] with w hw z hz
    by_cases he : residue P w = 0
    · simpa [zero w he] using nn w
    have hlt : 2*R < ‖w‖ := lt_of_not_ge fun hle => hw (h.mem_atoms.mpr ⟨hle,he⟩)
    exact (hC _ _ hlt (by simpa using hKR hz)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (invWeight_nonneg ..))
  refine ⟨fun K hK sub => ?_, hi, fun K hK => ?_⟩
  · classical
    obtain ⟨u,hu,nn,ev⟩ := claim hK
    let good w := ∀ z ∈ K, ‖a w z‖ ≤ u w
    choose v hv using fun w => hK.exists_bound_of_continuousOn (f := a w) fun z hz =>
      (cont w z (by simpa using sub hz)).continuousWithinAt
    refine ⟨fun w => if good w then u w else v w, hu.of_norm_bounded_eventually ?_, ?_⟩
    · filter_upwards [ev] with w (hw : good w)
      rw [_root_.ite_eq_left hw, Real.norm_of_nonneg (nn w)]
    · intro w z hz
      dsimp only
      split_ifs with hw
      · exact hw z hz
      · exact hv w z hz
  · obtain ⟨u,hu,_,ev⟩ := claim hK
    apply (hu.mul_right (volume.real K)).of_norm_bounded_eventually
    filter_upwards [ev] with w hw
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun z hz =>
      by simpa using hw z hz

lemma single [CompleteSpace E] (ha : Normal b a) (hz : b z = 0) :
    Summable (fun w => a w z) := by
  obtain ⟨u,hu,hb⟩ := ha.1 {z} isCompact_singleton (by simpa)
  exact hu.of_norm_bounded fun w => hb w z rfl

lemma zero_log (hw : b w = 0) : logTerm b k w = 0 := by ext; simp [logTerm,hw]

lemma zero_d (hw : b w = 0) : dTerm b k w = 0 := by ext; simp [dTerm,hw]

lemma invWeight_nat (k : ℕ) (P w) :
    invWeight P (k+1) w = |residue P w| / ‖w‖^(k+1) := by
  rw [invWeight, ← rpow_natCast]; simp

lemma primary_ratio (k z w) : AnalyticAt ℂ (fun v => primary k (v/w)) z :=
  (analytic_primary k _).comp analyticAt_id.div_const

lemma div_ne_one (hne : z ≠ w) : z/w ≠ 1 := by
  by_cases hw : w = 0
  · simp [hw]
  exact fun h => hne ((div_eq_one_iff_eq hw).mp h)

lemma harmonic_log (b : ℂ → ℝ) (k w) (hz : b z = 0) :
    HarmonicAt (logTerm b k w) z := by
  by_cases he : z = w
  · subst z; rw [zero_log hz]; exact harmonicAt_const 0
  exact ((primary_ratio k z w).harmonicAt_log_norm
    (primary_ne k (div_ne_one he))).const_smul

include h in
lemma normal_log (hs : Summable (invWeight P (k+1))) :
    Normal (residue P) (logTerm (residue P) k) := by
  refine h.normal_of hs (fun _ => zero_log)
    (fun w z hz => (harmonic_log _ _ w hz).1.continuousAt) ?_ ?_
  · intro w
    apply Atomic.locallyIntegrable
    intro z _
    exact (atomicAt_log_norm (primary_ratio k z w).meromorphicAt).smul _
  · intro R hR
    refine ⟨2*R^(k+1), fun w z hw hz => ?_⟩
    have he : z ≠ w := by rintro rfl; linarith
    have hw' : 0 < ‖w‖ := by linarith
    have hm := small k (show ‖z/w‖ ≤ 1/2 by rw [norm_div, div_le_iff₀ hw']; linarith)
    rw [logTerm, ← tailTerm_re k (div_ne_one he), Real.norm_eq_abs, abs_mul, invWeight_nat]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hm) (abs_nonneg _)
      _ = |residue P w| / ‖w‖^(k+1) * (2*‖z‖^(k+1)) := by rw [norm_div,div_pow]; ring
      _ ≤ _ := by gcongr

lemma local_inv (w : ℂ) : LocallyIntegrable (fun z => (z-w)⁻¹) := by
  apply (local_dist_inv w).mono
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact Eventually.of_forall (by simp)

lemma d_eq (hw : w ≠ 0) :
    dTerm b k w = fun z => b w * z^k / w^k * (z-w)⁻¹ := by
  ext z; simp only [dTerm, _root_.ite_eq_right hw, div_eq_mul_inv, mul_inv, mul_assoc]

lemma d_zero : dTerm b k 0 = 0 := by ext; simp [dTerm]

lemma local_d (b : ℂ → ℝ) (k w) : LocallyIntegrable (dTerm b k w) := by
  by_cases hw : w = 0
  · rw [hw, d_zero]; exact locallyIntegrable_zero
  rw [d_eq hw, locallyIntegrable_iff]
  intro K hK
  exact IntegrableOn.continuousOn_mul (by fun_prop)
    ((local_inv w).integrableOn_isCompact hK) hK

lemma norm_d (hw : w ≠ 0) :
    ‖dTerm b k w z‖ = |b w| * ‖z‖^k / ‖w‖^k * ‖z-w‖⁻¹ := by simp [d_eq hw]

lemma dist_far (hw : 2*R < ‖w‖) (hz : ‖z‖ ≤ R) : ‖w‖/2 ≤ ‖z-w‖ := by
  linarith [neg_le_abs (‖z‖-‖w‖), abs_norm_sub_norm_le z w]

include h in
lemma normal_d (hs : Summable (invWeight P (k+1))) :
    Normal (residue P) (dTerm (residue P) k) := by
  refine h.normal_of hs (fun _ => zero_d) ?_ (local_d _ _) ?_
  · intro w z hz
    by_cases he : z = w
    · subst z; rw [zero_d hz]; exact continuousAt_const
    by_cases hw : w = 0
    · rw [hw, d_zero]; exact continuousAt_const
    rw [d_eq hw]
    have : z-w ≠ 0 := sub_ne_zero.mpr he
    fun_prop (disch := assumption)
  · intro R hR
    refine ⟨2*R^k, fun w z hw hz => ?_⟩
    have hw' : 0 < ‖w‖ := by linarith
    rw [norm_d (norm_pos_iff.mp hw'), invWeight_nat]
    calc
      _ ≤ |residue P w| * R^k / ‖w‖^k * (‖w‖/2)⁻¹ := by
        gcongr; exact dist_far hw hz
      _ = _ := by ring

lemma logDeriv_primary (k : ℕ) (hne : z ≠ 1) : logDeriv (primary k) z = z^k/(z-1) := by
  have hz := sub_ne_zero.mpr hne
  induction k with
  | zero =>
    rw [show primary 0 = fun z => 1-z from by ext; simp [primary, correction_base]]
    simp [logDeriv]
    rw [show 1-z = -(z-1) by ring]
    rw [neg_div_neg_eq, one_div]
  | succ k ih =>
    let g (z : ℂ) := z^(k+1)/(k+1)
    have hg : HasDerivAt g (z^k) z := by
      have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simpa [hk] using (hasDerivAt_pow (k+1) z).div_const ((k:ℂ)+1)
    have step : primary (k+1) = fun z => primary k z * (Complex.exp ∘ g) z := by
      ext
      simp [g, primary, correction_succ, Complex.exp_add, mul_assoc]
    rw [step, logDeriv_fun_mul (g := Complex.exp ∘ g) z (primary_ne k hne) (Complex.exp_ne_zero _)
      (analytic_primary k z).differentiableAt hg.cexp.differentiableAt, ih,
      logDeriv_comp Complex.differentiableAt_exp hg.differentiableAt,
      Complex.logDeriv_exp, hg.deriv, Pi.one_apply]
    field_simp
    ring

lemma partial_log (b : ℂ → ℝ) (k w) (hz : b z = 0) :
    twPartial (logTerm b k w) z = dTerm b k w z := by
  by_cases he : z = w
  · subst z; rw [zero_log hz, zero_d hz]; exact twPartial_const ..
  have hn := div_ne_one he
  let g (z : ℂ) := z/w
  have hg := (hasDerivAt_id' z).div_const w
  have ha : AnalyticAt ℂ (primary k ∘ g) z := primary_ratio ..
  have hne : (primary k ∘ g) z ≠ 0 := primary_ne k hn
  change twPartial (b w • (fun z => log ‖(primary k ∘ g) z‖)) z = _
  rw [twPartial_smul (ha.harmonicAt_log_norm hne),
    twPartial_log_norm ha.differentiableAt hne,
    logDeriv_comp (analytic_primary k _).differentiableAt hg.differentiableAt]
  rw [logDeriv_primary k hn, hg.deriv, dTerm]
  split_ifs with hw
  · simp [hw]
  · have := sub_ne_zero.mpr he
    rw [div_pow, show z/w-1 = (z-w)/w by field_simp]
    field_simp

private def Pair (z : ℂ) (f : ℂ → ℝ) (t : ℂ) : Prop :=
  HarmonicAt f z ∧ twPartial f z = t

variable {f g : ℂ → ℝ} {J : Polynomial ℂ} {u v : ℂ}

private lemma pair_add (hf : Pair z f u) (hg : Pair z g v) :
    Pair z (f+g) (u+v) :=
  ⟨hf.1.add hg.1, by rw [twPartial_add hf.1 hg.1, hf.2,hg.2]⟩

private lemma pair_sum (b : ℂ → ℝ) (k : ℕ) (hz : b z = 0) (s : Finset ℂ) :
    Pair z (∑ w ∈ s, logTerm b k w) (∑ w ∈ s, dTerm b k w z) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨harmonicAt_const _,twPartial_const ..⟩
  | @insert w s hw ih =>
    rw [Finset.sum_insert hw,Finset.sum_insert hw]
    exact pair_add ⟨harmonic_log b k w hz, partial_log b k w hz⟩ ih

open Polynomial in
private lemma pair_base (b : ℂ → ℝ) (J : Polynomial ℂ) (hz : b z = 0) :
    Pair z (fun z => (J.eval z).re + b 0 * log ‖z‖)
      ((derivative J).eval z + b 0 / z) := by
  have poly : Pair z (fun z => (J.eval z).re) ((derivative J).eval z) :=
    ⟨(J.differentiable.analyticAt z).harmonicAt_re, twPartial_eq_deriv (J.hasDerivAt z)⟩
  refine pair_add (g := b 0 • (fun z => log ‖z‖)) poly ?_
  by_cases he : z = 0
  · subst z; rw [hz, zero_smul, div_zero]
    exact ⟨harmonicAt_const _,twPartial_const ..⟩
  have ha := analyticAt_id.harmonicAt_log_norm (show id z ≠ 0 from he)
  refine ⟨ha.const_smul, ?_⟩
  have ht : twPartial (fun z => log ‖id z‖) z = 1/z := by
    simpa [logDeriv] using twPartial_log_norm differentiableAt_id (show id z ≠ 0 from he)
  exact (twPartial_smul ha _).trans (by rw [ht,mul_one_div])

private lemma tw_sub (hf : HarmonicAt f z) (hg : HarmonicAt g z) :
    twPartial (f-g) z = twPartial f z - twPartial g z := by
  rw [eq_sub_iff_add_eq, ← twPartial_add (hf.sub hg) hg, sub_add_cancel]

lemma tw_bound (hR : 0 < R) :
    ∃ C > 0, ∀ (f : ℂ → ℝ) z (ε : ℝ),
      HarmonicOnNhd f (closedBall z R) → (∀ w ∈ closedBall z R, |f w| ≤ ε) →
        ‖twPartial f z‖ ≤ C*ε := by
  obtain ⟨C,hc,hC⟩ := exists_fderiv_bound
  refine ⟨2*(C/R^3)*(π*R^2), by positivity, fun f z ε ha hb => ?_⟩
  apply (twPartial_bound ..).trans
  rw [mul_assoc, ← polar_const (c:=z) hR, mul_assoc]
  gcongr
  apply (hC hR ha).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_on (ha.continuousOn.abs.integrableOn_compact (isCompact_closedBall ..))
    (integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne)
    measurableSet_closedBall hb

include h

lemma open_off : IsOpen (support (residue P))ᶜ :=
  (mem_codiscrete'.mp h.atomic.codiscrete_residue).1

open Polynomial in
lemma product_d (hs : Summable (invWeight P (k+1)))
    (hJ : IsProduct (regular P) (residue P) k J) (hz : residue P z = 0) :
    Q P z = (derivative J).eval z + residue P 0 / z +
      ∑' w, dTerm (residue P) k w z := by
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (h.open_off.mem_nhds (by simpa))
  have zero y (hy : y ∈ closedBall z R) : residue P y = 0 := by simpa using sub hy
  let base y := (J.eval y).re + residue P 0 * log ‖y‖
  let D y := (derivative J).eval y + residue P 0 / y
  let F s := base + ∑ w ∈ s, logTerm (residue P) k w
  have pair y (hy : residue P y = 0) s :
      Pair y (F s) (D y + ∑ w ∈ s, dTerm (residue P) k w y) :=
    pair_add (pair_base _ _ hy) (pair_sum _ _ hy _)
  have hr : HarmonicOnNhd (regular P) (closedBall z R) := fun y hy =>
    (h.atomic.at_point y).harmonic_regular_iff.mpr (zero _ hy)
  have hf s : HarmonicOnNhd (F s) (closedBall z R) := fun y hy =>
    (pair y (zero _ hy) s).1
  apply tendsto_nhds_unique _ ((single (h.normal_d hs) hz).hasSum.const_add (D z))
  rw [Q_of_zero hz, Metric.tendsto_nhds]
  obtain ⟨C,hc,hC⟩ := tw_bound hR
  obtain ⟨u,hu,hb⟩ := (h.normal_log hs).1 _ (isCompact_closedBall ..) sub
  intro ε he
  filter_upwards [tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hu hb)
    (ε/2/C) (by positivity)] with s hs
  rw [← (pair z hz s).2, dist_comm, dist_eq_norm,
    ← tw_sub (hr z (mem_closedBall_self hR.le)) (pair z hz s).1]
  apply lt_of_le_of_lt (hC _ _ (ε/2/C) (hr.sub (hf s)) ?_)
  · rw [mul_div_cancel₀ _ hc.ne']
    linarith
  intro y hy
  simp only [Pi.sub_apply, hJ.2 y (zero y hy), F, Pi.add_apply, base,
    Finset.sum_apply, add_sub_add_left_eq_sub]
  exact (hs y hy).le

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
