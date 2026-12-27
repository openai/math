module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Taper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Pompeiu.Pompeiu


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter MeasureTheory Metric
open scoped Topology Real

/-- Bundle the geometry at scale (H,N). -/
structure Stage (H N : ℕ) (v : ℂ → ℂ) : Prop extends Scale H N, Outline H N v

structure Ready (T : Target) (H N : ℕ) (v : ℂ → ℂ) : Prop extends Stage H N v where
  area : IntegrableOn (Q T N) (closedBall 0 (4 * (H:ℝ)^3)) ∧
    ∫ w in closedBall 0 (4 * (H:ℝ)^3), ‖Q T N w‖ ≤ (H:ℝ)^12
  decay {w : ℂ} (hw : 1 ≤ w.re) :
    ‖Q T N w‖ ≤ H * Real.exp ((1 - w.re) * Real.log N)
  anchor : |potential T N H| ≤ H * Real.exp ((1 - H) * Real.log N)

lemma OpenHeight.ready {T : Target} {H N : ℕ} {v : ℂ → ℂ}
    (h : OpenHeight T H) (s : Stage H N v) : Ready T H N v := by
  have hh : 2 * (340 * amp T) ≤ H := by linarith [amp_pos T, h.amp_bound]
  refine ⟨s, Q_area h s.hi, fun hw => (Q_decay T N _ s.lo hw).trans
    (mul_le_mul_of_nonneg_right (by linarith [amp_pos T]) (Real.exp_pos _).le), ?_⟩
  have := potential_decay T N H s.lo
  rw [natCast_re] at this
  exact (this (by linarith [s.big])).trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)

structure Multiplier (F : ℂ → ℂ) (B : ℝ) : Prop where
  analytic {ζ : ℂ} : 0 < ζ.re → AnalyticAt ℂ F ζ
  bound {ζ : ℂ} : 0 < ζ.re → ‖F ζ‖ ≤ B

def summand (H : ℕ) (v F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  χ H w * F (v w) * deriv v z * exp (v w - v z) / (v z - v w)

def weighted (T : Target) (H N : ℕ) (v F : ℂ → ℂ) (z : ℂ) : ℂ :=
  evalSum (ledger T H N) (summand H v F z)

variable {T : Target} {H N : ℕ} {v f F : ℂ → ℂ} {B : ℝ} {z w : ℂ}

lemma Multiplier.nonneg (p : Multiplier F B) : 0 ≤ B :=
  (norm_nonneg _).trans (p.bound (ζ := 1) (by simp))

lemma Multiplier.one : Multiplier 1 1 := ⟨fun _ => analyticAt_const, fun _ => by simp⟩

namespace Stage

variable (s : Stage H N v)
include s

lemma deriv_bound (hz : z ∈ fieldOfView H) : ‖deriv v z‖ ≤ (H:ℝ)^5 := by
  have a : DifferentiableOn ℂ v (win H) :=
    fun _ hw => (s.analytic hw).differentiableAt.differentiableWithinAt
  simpa using norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (a.diffContOnCl_ball (fun _ hw => s.wide hz hw)) (fun w _ => s.bound w)

lemma distinct (hz : z ∈ win H) (hw : w ∈ win H) (hne : z ≠ w) : v z ≠ v w := by
  have := mul_pos s.logPos (dist_pos.mpr hne)
  intro e
  have k := s.sep hz hw
  rw [e, dist_self, mul_zero] at k
  linarith

private lemma dd_off (hz : z ∈ win H) (hw : w ∈ win H) (hne : w ≠ z) :
    Real.log N / 1000000 ≤ ‖dslope v z w‖ := by
  rw [dslope_of_ne _ hne, slope_def_field, norm_div, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
    le_div_iff₀ (dist_pos.mpr hne)]
  linarith [s.sep hw hz]

lemma deriv_lower (hz : z ∈ fieldOfView H) : Real.log N / 1000000 ≤ ‖deriv v z‖ := by
  have h := (dslope_analytic (s.analytic (s.inside hz)) z).continuousAt
  rw [← dslope_same]
  apply ge_of_tendsto (h.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds z one_pos)] with w hw hk using s.dd_off (s.inside hz) (s.wide hz hk) hw

lemma dd_lower (hz : z ∈ fieldOfView H) (hw : w ∈ win H) :
    Real.log N / 1000000 ≤ ‖dslope v z w‖ := by
  obtain rfl | hn := eq_or_ne w z
  · simpa using s.deriv_lower hz
  · exact s.dd_off (s.inside hz) hw hn

lemma dd_ne (hz : z ∈ fieldOfView H) (hw : w ∈ win H) : dslope v z w ≠ 0 :=
  norm_pos_iff.mp ((div_pos s.logPos (by norm_num)).trans_le (s.dd_lower hz hw))

lemma deriv_ne (hz : z ∈ fieldOfView H) : deriv v z ≠ 0 := by
  simpa using s.dd_ne hz (s.inside hz)

end Stage

namespace Scale

variable (s : Scale H N)
include s

lemma region_win : win H ⊆ region H := by
  intro z hz
  have k := (one_div_pos.mpr (by linarith [s.rpos])).trans_le hz.1
  rcases lt_max_iff.mp k with a|b
  · left
    unfold rad at a
    have := norm_le_norm_sub_add z 1
    rw [norm_one] at this
    linarith
  right
  linarith

lemma record (T : Target) : Record (win H) (potential T N) (Q T N) (ledger T H N) :=
  (corrected T (by exact_mod_cast (show 6 ≤ (H:ℝ) by linarith [s.big])) s.hi).mono s.region_win

lemma view_record (T : Target) :
    Record (fieldOfView H) (potential T N) (Q T N) (ledger T H N) :=
  (s.record T).mono (fun _ => s.inside)

end Scale

open Pompeiu

namespace Frame

variable (m : Frame H f)
include m

private lemma db_bound (w : ℂ) : ‖db f w‖ ≤ (H:ℝ)^2 := by
  have h : ‖fderiv ℝ f w‖ ≤ (H:ℝ)^2 :=
    norm_fderiv_le_of_lipschitz ℝ (C := ⟨_,by positivity⟩)
      (LipschitzWith.of_dist_le_mul m.lip)
  rw [db, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_I, one_mul]
  apply (add_le_add ((fderiv ℝ f w).le_opNorm 1) ((fderiv ℝ f w).le_opNorm I)).trans
  rw [norm_one, norm_I]; linarith

private lemma disk (hw : w ∈ tsupport f) : w ∈ closedBall (0:ℂ) (4 * (H:ℝ)^3) :=
  mem_closedBall_zero_iff.mpr ((m.support hw).2.trans (by gcongr; norm_num))

private lemma compact : HasCompactSupport f :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (fun _ => m.disk)

private lemma edge (hw : db f w ≠ 0) :
    gap H w ≤ 1 / rad H ∨ (H:ℝ)^3 ≤ ‖w‖ := by
  by_contra! he
  have eq : f =ᶠ[𝓝 w] fun _ => 1 := by
    filter_upwards [((gap_lip H).continuous.continuousAt).eventually
      (lt_mem_nhds he.1), continuous_norm.continuousAt.eventually
      (gt_mem_nhds he.2)] with z hz hz'
    exact m.full hz hz'
  apply hw
  simp [db, eq.fderiv_eq]

private lemma far_db (s : Scale H N) (hz : z ∈ fieldOfView H) (hw : db f w ≠ 0) :
    1 ≤ dist z w := by
  rw [dist_comm]
  by_contra! he
  obtain ⟨a,b⟩ := near_view hz he.le
  rcases m.edge hw with ha|hb
  · rw [le_div_iff₀ s.rpos] at ha
    nlinarith [s.rad_one]
  linarith

end Frame

private lemma sheets {ps : Sheet} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (ha : Away ps z) :
    Defect f z (fun w => evalSum ps (fun a => (w-a)⁻¹))
      (evalSum ps (fun a => f a / (z-a))) := by
  induction ps with
  | nil => exact Defect.zero
  | cons p ps ih =>
    have hp := Defect.pole hf hk (ha p (by simp)) p.2
    have d := hp.add (ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)))
    simp only [evalSum_cons, real_smul, ← div_eq_mul_inv]
    exact d

private lemma defects (s : Scale H N) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ win H) (hz : z ∈ win H) (ha : Away (ledger T H N) z) :
    Defect f z (Q T N) (evalSum (ledger T H N) (fun a => f a / (z-a))) := by
  obtain ⟨g,hg,eq⟩ := (s.record T).principal
  have d := (Defect.analytic hf hk (hg.mono hs)).add (sheets hf hk ha)
  rw [zero_add] at d
  refine d.congr (eq z hz ha).symm ?_
  have hae : ∀ᵐ w, ∀ p ∈ ledger T H N, w ≠ p.1 :=
    (eventually_all_finite (List.finite_toSet _)).mpr fun p _ => by simp [ae_iff]
  exact hae.mono fun w aw hw => (eq w (hs hw) aw).symm

private def period (v F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  F (v w) * deriv v z * exp (v w) / dslope v z w

private lemma entry (hw : f w = χ H w) (hne : z ≠ w) :
    (f * period v F z) w / (z-w) = exp (v z) * summand H v F z w := by
  rw [Pi.mul_apply, hw, period, summand, dslope_of_ne _ hne.symm, slope_def_field,
    ← neg_sub (v z) (v w), ← neg_sub z w, neg_div_neg_eq,
    ← mul_div_assoc, div_div_eq_mul_div]
  have hv : exp (v w) = exp (v z) * exp (v w - v z) := by
    rw [← exp_add, add_sub_cancel]
  rw [hv, div_right_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
  rw [neg_sub]
  ring

namespace Ready

variable (s : Ready T H N v) (p : Multiplier F B) (m : Frame H f)

section
include s p m

private lemma holo (hz : z ∈ fieldOfView H) :
    AnalyticOnNhd ℂ (period v F z) (tsupport f) := by
  intro w hw
  have k := m.support hw
  have a := s.analytic k
  exact ((((p.analytic (s.pos k)).comp a).mul analyticAt_const).mul a.cexp).div
    (dslope_analytic a z) (s.dd_ne hz k)

private lemma formula (hz : z ∈ fieldOfView H) (ha : Away (ledger T H N) z)
    (on : ∀ p ∈ ledger T H N, f p.1 = χ H p.1) :
    ∫ w, db f w * period v F z w * Q T N w / (z-w) =
      π * (exp (v z) * (F (v z) * Q T N z - weighted T H N v F z)) := by
  have h := s.holo p m hz
  simp_rw [← db_mul m.smooth h]
  rw [(defects s.toScale (smooth_mul m.smooth h) m.compact.mul_right
    (tsupport_mul_subset_left.trans m.support) (s.inside hz) ha).value]
  have ef : f z = 1 := by
    apply m.full _ (by linarith [hz.2])
    rw [div_lt_iff₀ s.rpos]
    nlinarith [s.rad_one, hz.1]
  have ez : (f * period v F z) z = F (v z) * exp (v z) := by
    rw [Pi.mul_apply, ef, one_mul, period, dslope_same, div_eq_iff (s.deriv_ne hz)]
    ring
  rw [ez, evalSum_congr _ (g := fun w => exp (v z) * summand H v F z w)
    (fun q hq => entry (on q hq) (ha q hq)),
    evalSum_mul, weighted]
  ring

omit p m in
private lemma pay (w : ℂ) :
    Real.exp (max 0 ((w.re-1)*Real.log N)) * ‖Q T N w‖ ≤ ‖Q T N w‖ + H := by
  rcases le_total w.re 1 with hl|hl
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) s.logPos.le),
      Real.exp_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (s.decay hl) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add,
    max_eq_right (mul_nonneg (sub_nonneg.mpr hl) s.logPos.le),
    ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, Real.exp_zero, mul_one]

private lemma pointwise (hz : z ∈ fieldOfView H) (w : ℂ) :
    ‖db f w * period v F z w * Q T N w / (z-w)‖ ≤
      B * H^8 * (‖Q T N w‖ + H) := by
  have hB := p.nonneg
  by_cases hw : db f w = 0
  · rw [hw, zero_mul, zero_mul, zero_div, norm_zero]
    positivity
  have k := m.support (show w ∈ tsupport f from by_contra (fun hn => hw (db_zero hn)))
  rw [norm_div, ← dist_eq_norm_sub]
  apply (div_le_self (norm_nonneg _) (m.far_db s.toScale hz hw)).trans
  rw [period, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_exp]
  let x := max 0 ((w.re-1)*Real.log N)
  have hd : 0 < ‖dslope v z w‖ := norm_pos_iff.mpr (s.dd_ne hz k)
  have cost : Real.exp (v w).re / ‖dslope v z w‖ ≤ Real.exp x * H := by
    rw [div_le_iff₀ hd, mul_assoc]
    refine (Real.exp_le_exp.mpr (s.edge k (m.edge hw))).trans ?_
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have e : Real.exp 1 ≤ 4 := by
      rw [← Real.le_log_iff_exp_le (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      push_cast
      linarith [log_two_bound]
    nlinarith [s.dd_lower hz k, s.ell, mul_le_mul_of_nonneg_right s.big hd.le]
  rw [mul_div_assoc]
  calc
    _ ≤ (H:ℝ)^2 * (B * H^5 * (Real.exp x * H)) * ‖Q T N w‖ := by
      gcongr
      · exact m.db_bound w
      · exact p.bound (s.pos k)
      · exact s.deriv_bound hz
    _ = B * H^8 * (Real.exp x * ‖Q T N w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.pay w) (by positivity)

omit p m in
private lemma vol :
    volume.real (closedBall (0:ℂ) (4 * (H:ℝ)^3)) * H ≤ (H:ℝ)^12 := by
  rw [Measure.real, volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal]
  calc
    _ = (16 * π) * (H:ℝ)^7 := by change _ * π * _ = _; ring
    _ ≤ (H:ℝ) * H^7 := mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_le_four, s.big]) (by positivity)
    _ ≤ _ := by rw [← pow_succ']; gcongr <;> linarith [s.big]

private lemma area_bound (hz : z ∈ fieldOfView H) :
    ‖∫ w, db f w * period v F z w * Q T N w / (z-w)‖ ≤ 2 * B * H^20 := by
  let D := closedBall (0:ℂ) (4 * (H:ℝ)^3)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
  swap
  · intro w hw
    rw [db_zero (fun hc => hw (m.disk hc)), zero_mul, zero_mul, zero_div]
  have hc : Integrable (fun _ => (H:ℝ)) (volume.restrict D) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall (s.pointwise p m hz))).trans ?_
  · exact (s.area.1.norm.add hc).const_mul _
  rw [integral_const_mul, integral_add s.area.1.norm hc, setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add s.area.2 s.vol)
    (mul_nonneg p.nonneg (by positivity))).trans (le_of_eq (by ring))

end

include s p

/-- Weighted residue estimate on the complement of a finite set;
the singularities are removable (see the primitive argument). -/
theorem approximation (hz : z ∈ fieldOfView H) (ha : Away (ledger T H N) z) :
    ‖F (v z) * Q T N z - weighted T H N v F z‖ ≤
      B * H^20 * Real.exp (-(v z).re) := by
  obtain ⟨g,m,eq⟩ := s.frame ((List.finite_toSet (ledger T H N)).image Prod.fst)
  have h := s.area_bound p m hz
  rw [s.formula p m hz ha (fun q hq =>
    eq _ ⟨q,hq,rfl⟩ ((ledger_left hq).trans (by norm_num))),
    norm_mul, norm_mul, norm_exp, Complex.norm_of_nonneg Real.pi_pos.le] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp _)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← mul_assoc 2 B]
  exact le_trans (mul_le_mul_of_nonneg_right Real.two_le_pi (by positivity)) h

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
