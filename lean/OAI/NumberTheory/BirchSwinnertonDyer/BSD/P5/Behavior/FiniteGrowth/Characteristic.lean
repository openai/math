module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Fractions


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior


namespace FiniteGrowth

open ValueDistribution
variable {P : ℂ → ℝ} (h : FiniteGrowth P) {R : ℝ}

lemma count_eq {r : ℝ} (hr : 1 ≤ r) (hle : r ≤ R) :
    logCounting (Q P) ⊤ r =
      ∑ z ∈ h.atoms R, max (log r - log ‖z‖) 0 := by
  classical
  let D := (MeromorphicOn.divisor (Q P) univ)⁻
  have hD (z : ℂ) : D z = if residue P z ≠ 0 then 1 else 0 := by
    unfold D
    rw [locallyFinsuppWithin.negPart_apply, MeromorphicOn.divisor_apply
      (Q_meromorphicOn h.atomic) (mem_univ _)]
    split
    next hz =>
      rw [Q_order (h.atomic.at_point z) hz]
      decide
    next hz =>
      rw [negPart_eq_zero, WithTop.untop₀_nonneg]
      exact not_lt.mp ((Q_pole_iff (h.atomic.at_point z)).not.mpr hz)
  have rp : 0 < r := by linarith
  let w (z : ℂ) : ℝ := (D.toClosedBall r z) * log (r * ‖z‖⁻¹)
  have hball (z : ℂ) : D.toClosedBall r z = if ‖z‖ ≤ r then D z else 0 := by
    simp [locallyFinsuppWithin.toClosedBall, locallyFinsuppWithin.restrict_apply,
      abs_of_pos rp]
  have hw : support w ⊆ ↑(h.atoms R) := by
    intro z hz
    simp only [mem_support, w, hball, hD] at hz
    split at hz
    · rename_i hz'
      split at hz
      · exact h.mem_atoms.mpr ⟨hz'.trans hle, by assumption⟩
      · simp at hz
    · simp at hz
  have center : D 0 * log r = ∑ z ∈ h.atoms R, if z = 0 then log r else 0 := by
    rw [Finset.sum_ite_eq', hD]
    simp [h.mem_atoms, rp.le.trans hle]
  rw [logCounting_top]
  change (∑ᶠ z, w z) + D 0 * log r = _
  rw [finsum_eq_sum_of_support_subset _ hw, center, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [w,hball,hD, _root_.ite_eq_left (h.mem_atoms.mp hz).2]
  by_cases he : z = 0
  · simp [he, Real.log_nonneg hr]
  rw [_root_.ite_eq_right he, add_zero]
  split
  next hn =>
    rw [Int.cast_one, one_mul, ← div_eq_mul_inv,
      log_div rp.ne' (norm_ne_zero_iff.mpr he)]
    exact (max_eq_left (sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr he) hn))).symm
  next hn =>
    rw [Int.cast_zero,zero_mul]
    exact (max_eq_right (sub_nonpos.mpr (Real.log_le_log rp (le_of_not_ge hn)))).symm

/-- Induct on a radius by doubling. -/
lemma double_induction {A : ℝ} {p : ℝ → Prop} (hA : 0 < A)
    (lo : ∀ x, A ≤ x → x ≤ 2*A → p x)
    (step : ∀ x, A ≤ x → p x → p (2*x))
    (x : ℝ) (hx : A ≤ x) : p x := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (x/A) (by norm_num : (1:ℝ)<2)
  have hh := (div_lt_iff₀ hA).mp hn
  clear hn
  induction n generalizing x with
  | zero => rw [pow_zero] at hh; linarith
  | succ n ih =>
    by_cases h : x ≤ 2*A
    · exact lo x hx h
    rw [pow_succ] at hh
    rw [← mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)]
    exact step _ (by linarith) (ih _ (by linarith) (by linarith))

lemma doubling_growth (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 1))
    (nn : ∀ x, 1 ≤ x → 0 ≤ f x)
    (n : ℕ) (hn : n ≠ 0) (C : ℝ)
    (h : ∀ᶠ x in atTop, f (2*x) - f x ≤ C*x^n) :
    f =O[atTop] fun x => x^n := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have a1 := (hA A le_rfl).2
  obtain ⟨D,dD⟩ := exists_gt (max C (f (2*A)))
  have dA := nn (2*A) (by linarith)
  obtain ⟨dc,da⟩ := max_lt_iff.mp dD
  have d0 := dA.trans da.le
  have hd (x) (hx : A ≤ x) : f x ≤ D*x^n := by
    refine double_induction (p := fun x => f x ≤ D*x^n) (by linarith) ?_ ?_ x hx
    · intro x hx hx'
      exact (hf (a1.trans hx) ((a1.trans hx).trans hx') hx').trans
        (da.le.trans (le_mul_of_one_le_right d0 (one_le_pow₀ (a1.trans hx))))
    intro x hx he
    have xp := zero_le_one.trans (a1.trans hx)
    have hp : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) hn
    calc
      _ ≤ D*x^n + D*x^n :=
          (sub_le_iff_le_add.mp (hA x hx).1).trans (by gcongr)
      _ = D * (2*x^n) := by ring
      _ ≤ D * (2*x)^n := by rw [mul_pow]; gcongr
  refine isBigO_iff.mpr ⟨D,eventually_atTop.mpr ⟨A,fun x hx => ?_⟩⟩
  rw [norm_of_nonneg (nn _ (a1.trans hx)), norm_of_nonneg (pow_nonneg (by linarith) n)]
  exact hd x hx

include h in
lemma counting_growth :
    logCounting (Q P) ⊤ =O[atTop] fun R => R^3 := by
  obtain ⟨C,_,hC⟩ := bigO_bound h.card_growth
  refine doubling_growth _
    (logCounting_monotoneOn.mono (Ici_subset_Ioi.mpr zero_lt_one))
    (fun _ hx => logCounting_nonneg hx) _ (by decide) (8*C) ?_
  have ht : Tendsto (fun R : ℝ => 2*R) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually hC, eventually_ge_atTop 1] with R hC hR
  rw [h.count_eq (by linarith) le_rfl, h.count_eq hR (show R ≤ 2*R by linarith),
      ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _z ∈ h.atoms (2*R), (1 : ℝ) := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [log_mul (by norm_num) (by linarith), sub_le_iff_le_add]
      exact max_le
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
          le_max_left (log R - log ‖z‖) (0:ℝ)])
        (add_nonneg zero_le_one (le_max_right ..))
    _ ≤ C * (2*R)^3 := by simpa using hC
    _ = _ := by ring

private lemma fee (hR : 0 < R) {e : ℝ} (he : 0 < e) (u : ℂ) :
    ∃ g : ℂ → ℝ, CircleIntegrable g 0 R ∧ circleAverage g 0 R ≤ e ∧
      ∀ᶠ z in codiscreteWithin (sphere 0 |R|),
        0 ≤ g z ∧ ‖z-u‖⁻¹ ≤ exp (g z)*2/(e*R) := by
  obtain ⟨v,hv,hmin⟩ := (isCompact_closedBall 0 |R|).exists_isMinOn
    (nonempty_closedBall.mpr (abs_nonneg R))
    (f := fun z => ‖z-u‖) (by fun_prop)
  have vn : ‖v‖ ≤ R := by simpa [abs_of_pos hR] using hv
  let s := 1+e
  have hs : 0 < s := by unfold s; positivity
  let w := s⁻¹ • v
  have sw : s • w = v := smul_inv_smul₀ hs.ne' _
  have hw : w ∈ closedBall 0 |R| := by
    rw [abs_of_pos hR, mem_closedBall_zero_iff]
    unfold w
    rw [norm_smul, norm_inv, norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by unfold s; linarith))).trans vn
  let g (z : ℂ) := log s + (log ‖z-w‖ - log ‖z-v‖)
  have cw := circleIntegrable_log_norm_sub_const (a := w) (c := 0) R
  have cv := circleIntegrable_log_norm_sub_const (a := v) (c := 0) R
  have cs := circleIntegrable_const (log s) 0 R
  refine ⟨g, cs.add (cw.sub cv), ?_, ?_⟩
  · refine le_trans (circleAverage_fun_add cs (cw.sub cv)).le ?_
    rw [ circleAverage_sub cw cv,
      circleAverage_const,
      circleAverage_log_norm_sub_const_of_mem_closedBall hw,
      circleAverage_log_norm_sub_const_of_mem_closedBall hv]
    linarith [log_le_sub_one_of_pos hs]
  have hexc : ∀ᶠ z in codiscreteWithin (sphere 0 |R|), z ≠ v :=
    codiscreteWithin_mono (subset_univ _) (finite_singleton v).compl_mem_codiscrete
  filter_upwards [self_mem_codiscreteWithin (sphere 0 |R|), hexc] with z hz zn
  have zR : ‖z‖ = R := by simpa [abs_of_pos hR] using hz
  have dz : 0 < ‖z-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr zn)
  have zu : ‖z-v‖ ≤ 2*‖z-u‖ := by
    have : ‖v-u‖ ≤ ‖z-u‖ := hmin (sphere_subset_closedBall hz)
    linarith [norm_sub_le_norm_sub_add_norm_sub z u v, norm_sub_rev u v]
  have lower : e*R ≤ ‖s • z - v‖ := by
    refine le_trans ?_ (norm_sub_norm_le ..)
    rw [norm_smul,norm_of_nonneg hs.le,zR]
    unfold s
    linarith
  have grow : ‖z-v‖ ≤ ‖s • z - v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have eq : ‖s • z - v‖^2 =
        ‖z-v‖^2 + e*(‖z-v‖^2 + (R^2 - ‖v‖^2)) + (e*R)^2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul,norm_of_nonneg hs.le,zR,
        real_inner_smul_left]
      unfold s; ring
    have : 0 ≤ R^2 - ‖v‖^2 := sub_nonneg.mpr (by gcongr)
    rw [eq]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have prod : s * ‖z-w‖ = ‖s • z - v‖ := by
    rw [← norm_of_nonneg hs.le, ← norm_smul, smul_sub, sw, norm_of_nonneg hs.le]
  have dw : 0 < ‖z-w‖ :=
    pos_of_mul_pos_right (by rw [prod]; exact dz.trans_le grow) hs.le
  have reach : exp (g z)*‖z-v‖ = ‖s • z - v‖ := by
    unfold g
    rw [exp_add, exp_sub, exp_log hs, exp_log dw, exp_log dz, ← prod]
    field_simp
  refine ⟨by rw [← one_le_exp_iff]; exact le_of_mul_le_mul_right (by rwa [one_mul,reach]) dz, ?_⟩
  have zu' : 0 < ‖z-u‖ := by linarith
  rw [← one_div, div_le_div_iff₀ zu' (mul_pos he hR), one_mul, mul_assoc]
  rw [← reach] at lower
  exact lower.trans (by gcongr)

private lemma avg_mono {f g : ℂ → ℝ} (hf : CircleIntegrable f 0 R)
    (hg : CircleIntegrable g 0 R) (hr : R ≠ 0)
    (he : ∀ᶠ z in codiscreteWithin (sphere 0 |R|), f z ≤ g z) :
    circleAverage f 0 R ≤ circleAverage g 0 R := by
  have e : f =ᶠ[codiscreteWithin (sphere 0 |R|)] fun z => min (f z) (g z) :=
    he.mono fun _ h => (min_eq_left h).symm
  rw [circleAverage_congr_codiscreteWithin e hr]
  exact circleAverage_mono (hf.congr_codiscreteWithin e) hg (fun _ _ => min_le_right ..)

include h in
lemma proximity_growth : proximity (Q P) ⊤ =O[atTop] log := by
  obtain ⟨A,ha,hA⟩ := h.tail_growth
  obtain ⟨B,hb,hB⟩ := bigO_bound h.weight_growth
  obtain ⟨C,hc,hC⟩ := bigO_bound h.card_growth
  have dbl : Tendsto (fun x : ℝ => 2*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine isBigO_iff.mpr ⟨5+8*C, ?_⟩
  filter_upwards [dbl.eventually hA, dbl.eventually hB, dbl.eventually hC,
    eventually_ge_atTop 1, eventually_ge_atTop (2*A+8*B),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with R tail mass card R1 large logR
  have hR : 0 < R := zero_lt_one.trans_le R1
  choose g gi ga gn using fee hR (by positivity : 0 < (R^3)⁻¹)
  let I := h.atoms (2*R)
  let G := ∑ u ∈ I, g u
  have Gi : CircleIntegrable G 0 R := .sum _ (fun u _ => gi u)
  have Ga : circleAverage G 0 R ≤ 8*C := by
    rw [circleAverage_sum (fun u _ => gi u)]
    refine (Finset.sum_le_sum (fun u _ => ga u)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact card.trans (by apply le_of_eq; ring)
  rw [norm_of_nonneg (proximity_nonneg _), norm_of_nonneg (log_nonneg R1), proximity_top]
  refine le_trans (avg_mono
    ((Q_meromorphic h.atomic).meromorphicOn.circleIntegrable_posLog_norm)
    ((circleIntegrable_const (5*log R) 0 R).add Gi) hR.ne' ?_) ?_
  swap
  · rw [circleAverage_add (circleIntegrable_const ..) Gi, circleAverage_const, add_mul]
    gcongr
    exact Ga.trans (le_mul_of_one_le_right (by positivity) logR)
  filter_upwards [self_mem_codiscreteWithin (sphere 0 |R|),
    (eventually_all_finset I).mpr (fun u _ => gn u)] with z hz hfee
  have zz : ‖z‖ = R := by simpa [abs_of_pos hR] using hz
  have Gz : 0 ≤ G z := by
    unfold G
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun u hu => (hfee u hu).1
  have ub (u) (hu : u ∈ I) : ‖z-u‖⁻¹ ≤ exp (G z)*(2*R^2) := by
    refine (hfee u hu).2.trans ?_
    rw [mul_div_assoc, show 2/((R^3)⁻¹*R)=2*R^2 by field_simp]
    gcongr
    unfold G
    rw [Finset.sum_apply]
    exact Finset.single_le_sum (fun v hv => (hfee v hv).1) hu
  have env : h.envelope 0 (2*R) z ≤ (B*(2*R)^2) * (exp (G z)*(2*R^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right mass (by positivity))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (ub u hu) (abs_nonneg _)
  have tz : ‖FiniteGrowth.tail P (h.atoms (2*R)) z‖ ≤ (2*A)*R^4*exp (G z) := by
    refine (tail z (by linarith)).trans ?_
    rw [← mul_assoc, mul_comm A]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr Gz))
    gcongr
    exact le_self_pow₀ R1 (by decide)
  have bound : ‖Q P z‖ ≤ R^5 * exp (G z) := by
    refine (h.pointwise (mem_closedBall_zero_iff.mpr (show ‖z‖ ≤ 2*R by linarith))).trans ?_
    refine (add_le_add tz env).trans ?_
    rw [pow_succ' R 4]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right large (by positivity)) (by positivity))
    exact le_of_eq (by ring)
  change log⁺ ‖Q P z‖ ≤ 5*log R + G z
  unfold Real.posLog
  have : 0 ≤ 5*log R + G z := by linarith
  refine max_le this ?_
  rcases (norm_nonneg (Q P z)).eq_or_lt with hh|hh
  · simpa [←hh]
  refine (Real.log_le_log hh bound).trans ?_
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow]
  norm_num

include h in
lemma characteristic_growth :
    characteristic (Q P) ⊤ =O[atTop] fun R => R^3 := by
  refine (h.proximity_growth.trans ?_).add h.counting_growth
  simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3)).isBigO

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
