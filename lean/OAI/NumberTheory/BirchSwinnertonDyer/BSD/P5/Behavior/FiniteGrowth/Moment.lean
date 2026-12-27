module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Characteristic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Taylor
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds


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

lemma eventually_sum {E : Type*} [AddCommMonoid E] {f : ℂ → E}
    (hf : ∀ z, residue P z = 0 → f z = 0) (s : Finset ℂ) :
    ∀ᶠ R in atTop, ∑ w ∈ h.atoms R, f w = ∑ w ∈ s ∪ h.atoms R, f w := by
  have : ∀ᶠ R in atTop, ∀ w ∈ s, ‖w‖ ≤ R :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_ge_atTop _)
  filter_upwards [this] with R hR
  refine Finset.sum_subset Finset.subset_union_right fun w hw hn => ?_
  exact hf w (by
    by_contra ne
    exact hn (h.mem_atoms.mpr ⟨hR w ((Finset.mem_union.mp hw).resolve_right hn),ne⟩))

lemma radial_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℂ → E} (hs : Summable f) (hf : ∀ z, residue P z = 0 → f z = 0) :
    Tendsto (fun R => ∑ w ∈ h.atoms R, f w) atTop (𝓝 (∑' w, f w)) := by
  intro u hu
  obtain ⟨s,h₀⟩ := eventually_atTop.mp (hs.hasSum.eventually hu)
  change ∀ᶠ R in atTop, ∑ w ∈ h.atoms R, f w ∈ u
  filter_upwards [h.eventually_sum hf s] with R e
  rw [e]
  exact h₀ _ Finset.subset_union_left

variable {ρ q X Y : ℝ}

def invWeight (P : ℂ → ℝ) (q : ℝ) (w : ℂ) := |residue P w| / ‖w‖ ^ q

lemma invWeight_nonneg (P : ℂ → ℝ) (q : ℝ) (w : ℂ) : 0 ≤ invWeight P q w := by
  unfold invWeight
  positivity

def truncated (h : FiniteGrowth P) (q X : ℝ) := ∑ w ∈ h.atoms X, invWeight P q w

lemma annulus (hw : w ∈ h.atoms Y \ h.atoms X) : X < ‖w‖ :=
  let ⟨a,b⟩ := Finset.mem_sdiff.mp hw
  lt_of_not_ge fun le => b (h.mem_atoms.mpr ⟨le,(h.mem_atoms.mp a).2⟩)

lemma trunc_mono (q) : Monotone (h.truncated q) :=
  fun _ _ le => Finset.sum_le_sum_of_subset_of_nonneg (h.atoms_mono le)
    (fun _ _ _ => invWeight_nonneg ..)

include h in
lemma slope_two : Sloped (residue P) 2 := by
  unfold Sloped mass
  simp only [h.mass_eq_weight, rpow_two]
  exact h.weight_growth

lemma trunc_step (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) (hq : 0 ≤ q) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      h.truncated q (2*X) - h.truncated q X ≤ C * X^(ρ-q) := by
  simp only [Sloped,mass,h.mass_eq_weight] at hs
  obtain ⟨A,ha,hA⟩ := uniform_bound hs (h.weight_mono 0) (fun _ hx => one_le_rpow hx hr)
  refine ⟨A * 2^ρ, by positivity, fun X hx => ?_⟩
  have xp : 0 < X := by positivity
  unfold truncated
  rw [← Finset.sum_sdiff_eq_sub (h.atoms_mono (by linarith : X ≤ 2*X))]
  calc
    _ ≤ ∑ w ∈ h.atoms (2*X) \ h.atoms X, |residue P w| / X^q := by
      refine Finset.sum_le_sum fun w hw => ?_
      rw [invWeight]
      gcongr
      exact (h.annulus hw).le
    _ ≤ ∑ w ∈ h.atoms (2*X), |residue P w| / X^q :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => by positivity)
    _ ≤ A * (2*X)^ρ / X^q := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hA _ (by linarith)) (by positivity)
    _ = _ := by rw [mul_rpow (by norm_num) xp.le,rpow_sub xp]; ring

lemma trunc_tail (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) (hq : ρ < q) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X → ∀ Y,
      h.truncated q Y ≤ h.truncated q X + C * X^(ρ-q) := by
  obtain ⟨A,ha,hA⟩ := h.trunc_step hr hs (hr.trans hq.le)
  have d : 0 < 1-(2:ℝ)^(ρ-q) := sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq))
  let C := A / (1-2^(ρ-q))
  have cp : 0 < C := div_pos ha d
  let f X := h.truncated q X + C * X^(ρ-q)
  have step (X : ℝ) (hx : 1 ≤ X) : f (2*X) ≤ f X := by
    have key := hA X hx
    rw [show A = C * (1-2^(ρ-q)) from (div_mul_cancel₀ _ d.ne').symm] at key
    unfold f
    rw [mul_rpow (by norm_num) (by positivity)]
    linarith
  refine ⟨C,cp,fun X hx Y => ?_⟩
  have dec (n : ℕ) : f (2^n*X) ≤ f X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (step _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hx)).trans ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Y/X) (by norm_num : (1:ℝ)<2)
  refine (h.trunc_mono q ((div_lt_iff₀ (by positivity)).mp hn).le).trans (le_trans ?_ (dec n))
  exact le_add_of_nonneg_right (by positivity)

include h in
lemma moment (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) (hq : ρ < q) :
    Summable (invWeight P q) := by
  obtain ⟨C,_,hC⟩ := h.trunc_tail hr hs hq
  refine summable_of_sum_le (c := h.truncated q 1 + C * 1^(ρ-q)) (invWeight_nonneg P q)
    (fun s => ?_)
  obtain ⟨R,hR⟩ := (h.eventually_sum (f := invWeight P q)
    (by intro z hz; simp [invWeight,hz]) s).exists
  refine le_trans ?_ (hC 1 le_rfl R)
  rw [truncated,hR]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => invWeight_nonneg ..)

lemma trunc_first : ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
    ∑ w ∈ h.atoms X, |residue P w| / ‖w‖ ≤ C*X := by
  obtain ⟨A,_,hA⟩ := h.trunc_step (by norm_num) h.slope_two zero_le_one
  have grow : h.truncated 1 =O[atTop] fun X => X^1 := by
    refine doubling_growth _ ((h.trunc_mono 1).monotoneOn _)
      (fun _ _ => Finset.sum_nonneg fun _ _ => invWeight_nonneg ..)
      _ (by decide) A ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    norm_num at *
    exact hA X hX
  simpa [truncated,invWeight] using
    uniform_bound grow (h.trunc_mono _) (fun _ hx => one_le_pow₀ hx)

lemma correction_base (z) : correction 0 z = 0 := by simp [correction_range]

lemma correction_succ (k : ℕ) (z : ℂ) :
    correction (k+1) z = correction k z + z^(k+1)/(k+1) := by
  simp [correction_range,Finset.sum_range_succ]

lemma correction_two (z) : correction 2 z = z + z^2/2 := by
  norm_num [correction_range,Finset.sum_range_succ]

lemma analytic_correction (k) (z) : AnalyticAt ℂ (correction k) z := by
  unfold correction
  fun_prop

lemma analytic_primary (k) (z) : AnalyticAt ℂ (primary k) z :=
  (analyticAt_const.sub analyticAt_id).mul (analytic_correction k z).cexp

lemma primary_ne (k) (hne : z ≠ 1) : primary k z ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hne.symm) (Complex.exp_ne_zero _)

def tailTerm (k) (z) := Complex.log (1-z) + correction k z

lemma exp_tailTerm (k) (hne : z ≠ 1) : Complex.exp (tailTerm k z) = primary k z := by
  rw [tailTerm, Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr hne.symm)]
  rfl

lemma tailTerm_re (k) (hne : z ≠ 1) : (tailTerm k z).re = log ‖primary k z‖ := by
  rw [← exp_tailTerm k hne, Complex.norm_exp, log_exp]

private lemma logTaylor_neg (k : ℕ) (z : ℂ) :
    Complex.logTaylor (k+1) (-z) = -correction k z := by
  induction k with
  | zero => simp [Complex.logTaylor_succ,Complex.logTaylor_zero,correction_base]
  | succ k ih =>
      rw [Complex.logTaylor_succ,Pi.add_apply,ih,pow_succ',mul_assoc,← mul_pow,
        correction_succ]
      simp; ring

lemma tail_estimate (k : ℕ) (hz : ‖z‖ < 1) :
    ‖tailTerm k z‖ ≤ ‖z‖^(k+1) * (1-‖z‖)⁻¹ / (k+1) := by
  simpa [tailTerm, logTaylor_neg, ← sub_eq_add_neg] using
    Complex.norm_log_sub_logTaylor_le k (z := -z) (by simpa using hz)

lemma small (k : ℕ) (hz : ‖z‖ ≤ 1/2) : ‖tailTerm k z‖ ≤ 2 * ‖z‖^(k+1) := by
  refine (tail_estimate k (by linarith)).trans ?_
  rw [mul_comm 2, mul_div_assoc]
  gcongr
  apply div_le_of_le_mul₀ (by positivity) (by norm_num)
  refine le_trans ?_ (le_mul_of_one_le_right (by norm_num) (by simp))
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma le_exp_pow (hq : 0 < q) {t : ℝ} (ht : 0 < t) : t ≤ exp (t^q / q) :=
  (log_le_iff_le_exp ht).mp (log_le_rpow_div ht.le hq)

lemma correction_bound (hq : k ≤ q) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖correction k z‖ ≤ k * R^q := by
  rw [correction]
  refine (norm_sum_le ..).trans ?_
  have step (j) (hj : j ∈ Finset.Ioc 0 k) : ‖z^j / j‖ ≤ R^q := by
    obtain ⟨jp,jk⟩ := Finset.mem_Ioc.mp hj
    rw [norm_div,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ ‖z‖^j := div_le_self (by positivity) (by exact_mod_cast jp)
      _ ≤ R^j := by gcongr
      _ ≤ _ := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hR (le_trans (by exact_mod_cast jk) hq)
  simpa using Finset.sum_le_sum step

lemma primary_bound (hl : k < q) (hu : q ≤ k+1) :
    ∃ C > 0, ∀ z, ‖primary k z‖ ≤ exp (C * ‖z‖^q) := by
  have qp := lt_of_le_of_lt (Nat.cast_nonneg _) hl
  refine ⟨max 2 ((3:ℝ)^q/q + k*3^q), by positivity, fun z => ?_⟩
  rcases le_total ‖z‖ (1/2) with sm | lg
  · rw [← exp_tailTerm k (by rintro rfl; norm_num at sm), Complex.norm_exp, exp_le_exp]
    refine (Complex.re_le_norm _).trans ((small k sm).trans ?_)
    rw [← rpow_natCast]
    refine mul_le_mul (le_max_left ..) ?_ (by positivity) (by positivity)
    exact rpow_le_rpow_of_exponent_ge_of_imp (by positivity) (by linarith)
      (by simpa using hu) (by intro _ he; norm_cast at he)
  rw [primary, norm_mul, Complex.norm_exp]
  have rp : 0 < 3*‖z‖ := by linarith
  have h : ‖1-z‖ ≤ 3*‖z‖ := (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  refine (mul_le_mul_of_nonneg_right (h.trans (le_exp_pow qp rp)) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  refine le_trans (add_le_add le_rfl ((Complex.re_le_norm _).trans
    (correction_bound hl.le (show 1 ≤ 3*‖z‖ by linarith) (by linarith)))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  rw [mul_rpow (by norm_num) (norm_nonneg _)]
  exact le_of_eq (by ring)

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
