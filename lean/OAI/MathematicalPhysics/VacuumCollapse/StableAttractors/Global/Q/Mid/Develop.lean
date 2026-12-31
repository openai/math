module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Stage
import Mathlib.LinearAlgebra.Matrix.DotProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Gauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Sky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary

/-!
# Global development and packing

Two milestones, both using spacelike post barriers:

1. `develop`: wave evolution (`Plan` ⇒ `Sky`).
2. `finish`: with horizon now straight and far piece ready at gate,
   go from `Sky` to `Pieces`.

(The straightening and getting through the gate: `Rays`.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

section

open Set Filter Topology
open Cyl (rad)

open Wave.Energy

/-!
## Wave development

Strategy:

* `height` (log-radius) as a barrier. After choosing K for the
  background, `Fence (K+1)` holds at any nearby solution. Check
  in zoom coordinates (`fence_transfer`).
* Uniqueness on sectors says: solve throughout a height band,
  satisfying Fence, and you necessarily give the `canonical`
  value in the middle.
* For any test sequence solve locally on such a band
  (`Problem.glue_at`). Hence global development. (Use slightly
  nested time intervals.)
* Recover vacuum in sectors intersected with a second barrier,
  depth exponentially decreasing from δ. This works since we're close
  to the reference with its characteristic cylinder. See
  `exists_barrier` (δ³ compared with δ and δ²).
-/

/-! ### Barrier geometry -/

section

variable {g : Mat 4} {u : X 4}

lemma time_ev {G : ℋ (Mat 4)} {U : ℋ (X 4)} (hu : IsTime g dtCov u)
    (hg : Cv G g) (hc : Cv U u) : Ev (IsTime G dtCov U) :=
  (cv_pair hg (cv_pair cv_const hc)).ev hu.eventually

lemma cv_raise {G : ℋ (Mat 4)} {U : ℋ (X 4)} (hg : Temporal g)
    (hc : Cv G g) (hu : Cv U u) : Cv (G.inv.mv U) (g.inv.mv u) :=
  (cv_pair (hc.post (Mat.continuousAt_inv hg.lorentz.det)) hu).post
    Mat.smooth_mv.continuous.continuousAt

lemma limit_time_add {G : ℋ (Mat 4)} {U : ℋ (X 4)} (hg : Temporal g)
    (hc : Cv G g) (hu : Cv U u) (ht : Ev (IsTime G dtCov U)) :
    IsTime g dtCov (dtCov + u) := by
  rw [IsTime, Mat.mv_add, neg_add]
  exact hg.timelike_add hg.timelike_dual
    (future_of_tendsto hc tendsto_const_nhds (cv_raise hg hc hu).neg
      (ht.mono fun h => Timelike.future h))

end

/-! ### Log-radius barrier

Use H(p)=log(1+r²), whose levels trap spatial points. In a zoom,
this changes into a constant plus log(d+r²), d=D⁻².
-/

def level (d : ℝ) (p : X 4) := Real.log (d + rad p ^ 2)
abbrev height := level 1

lemma level_base (p : X 4) : 0 < 1 + rad p ^ 2 := by positivity

lemma level_zoom {D : ℝ} (hd : 0 < D) (p : X 4) :
    height (zoom D p) = Real.log (D^2) + level (D⁻¹ ^ 2) p := by
  unfold height level
  rw [zoom_rad _ _ hd, ← Real.log_mul (by positivity) (by positivity), mul_add, mul_pow,
    ← mul_pow D D⁻¹, mul_inv_cancel₀ hd.ne', one_pow]

lemma radius_sq : ContDiff ℝ (⊤ : ℕ∞) (fun p => rad p ^ 2) := by
  simp only [Cyl.rad, len_sq_dot]
  fun_prop

lemma height_reg : ContDiff ℝ (⊤ : ℕ∞) height :=
  (contDiff_const.add radius_sq).log fun p => (level_base p).ne'

lemma height_diff (p) : DifferentiableAt ℝ height p := height_reg.differentiable (by simp) p

lemma grad_level {d : ℝ} {p : X 4} (h : 0 < d + rad p ^ 2) :
    gradCov (level d) p = (d + rad p ^ 2)⁻¹ • gradCov (fun p => rad p ^ 2) p := by
  funext i
  have hr := radius_sq.differentiable (by simp) p
  simp +unfoldPartialApp only [gradCov, pd, level]
  rw [((hr.hasFDerivAt.const_add d).log h.ne').fderiv]
  rfl

lemma grad_limit {p : ℋ (X 4)} {D : ℋ ℝ} {p₀}
    (hd : Wide D (rad p₀)) (hp : Cv p p₀) :
    ∃ u, Cv (gradCov (level (D⁻¹ ^ 2)) p) u := by
  obtain ⟨d, _, hc, hr⟩ := hd.inv_limit
  have hpos : 0 < d ^ 2 + rad p₀ ^ 2 := by rcases hr with h | h <;> positivity
  have hg := hp.post (gradCov_reg (k := 0)
    (CAt.lower radius_sq.contDiffAt le_top)).continuousAt
  refine ⟨_, Cv.congr_ev ((((hc.pow 2).add ((cv_rad hp).pow 2)).inv₀ hpos.ne').smul hg) ?_⟩
  evt [hd.pos] with h
  exact (grad_level (by positivity)).symm

lemma transpose_grad {D : ℝ} (hd : 0 < D) (p : X 4) :
    (Z D).tp.mv (gradCov height (zoom D p)) = gradCov (level (D⁻¹ ^ 2)) p := by
  rw [← jac_zoom D p]
  change pullCovector (zoom D) (gradCov height) p = _
  rw [← gradCov_comp (height_diff _) diff_zoom,
    show height ∘ zoom D = _ from funext (level_zoom hd)]
  funext i
  simp [gradCov, pd]

lemma fence_scale {D K s : ℝ} {g : Ten} {p : X 4}
    (hd : 0 < D) (hg : Temporal (g (zoom D p))) :
    IsTime (scaled D g p) dtCov (K • dtCov + s • gradCov (level (D⁻¹ ^ 2)) p) ↔
      IsTime (g (zoom D p)) dtCov (K • dtCov + s • gradCov height (zoom D p)) := by
  have he : (Z D).tp.mv dtCov = dtCov := by
    exact dotProduct_eq _ _ fun v => by
      rw [dotProduct_comm, Mat.dot_tp_mv, dtCov_dot, Z_mv, dtCov_dot]; rfl
  rw [← shrink_time hd hg, scaled_eq, Mat.mv_add, Mat.mv_smul, Mat.mv_smul,
    transpose_grad hd, he]

/-- Uniform height speed: `d(Kt + s height)` temporal for s in [-1,1]. -/
def Fence (K : ℝ) (g : Ten) (p : X 4) :=
  ∀ s ∈ Icc (-1 : ℝ) 1, IsTime (g p) dtCov (K • dtCov + s • gradCov height p)

variable {B : RefBox} {β : Ten} {I : Set ℝ}

lemma zoom_tests {P : ℋ (X 4 → Prop)} (hi : IsCompact I)
    (h : ∀ {D : ℋ ℝ} {p : ℋ (X 4)} {p₀}, Wide D (rad p₀) → Cv p p₀ → p₀ 0 ∈ I →
      Ev (p 0 ∈ I) → Ev (P (zoom D p))) :
    Ev (∀ p, p 0 ∈ I → P p) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  obtain ⟨t, ht, hc⟩ := exists_cv_mem hi hp
  obtain ⟨D, x, y, rfl, hd, hx, rfl⟩ := represent_point hc
  exact h hd hx ht hp

lemma exists_fence (h : Base B β) (hc : IsCompact I) (hi : I ⊆ B.time) :
    ∃ K > 0, ∀ p, p 0 ∈ I → Fence K β p := by
  have hb (K : ℋ ℝ) (hK : Follows K atTop) : Ev (∀ p, p 0 ∈ I → Fence K β p) := by
    apply zoom_tests hc
    intro D x y hd hx ht hp
    obtain ⟨_, g, hg, hm⟩ := h.bound hd hx (hi ht)
    obtain ⟨u, hu⟩ := grad_limit hd hx
    refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs => ?_
    obtain ⟨a, _, hs'⟩ := exists_cv_mem isCompact_Icc hs
    have hl : Cv (dtCov + K⁻¹ • s • gradCov (level (D⁻¹ ^ 2)) x) dtCov := by
      simpa using ((tendsto_inv_atTop_zero.comp hK).smul (hs'.smul hu)).const_add dtCov
    evt [time_ev hm.isTime hg hl, hd.pos, hp, hK.eventually (eventually_gt_atTop 0)]
      with ht hd hp hk
    rw [← fence_scale hd (h.metric (zoom D x) (hi hp)).temporal]
    simpa only [smul_add, smul_inv_smul₀ hk.ne'] using ht.smul hk
  obtain ⟨K, hK, hb⟩ := spill_large (p := fun K => ∀ p, p 0 ∈ I → Fence K β p) hb
  exact ⟨K, hK, Ev.const_iff.mp hb⟩

lemma fence_transfer {K : ℝ} (h : Base B β) (hi : I ⊆ B.time)
    (hf : ∀ p, p 0 ∈ I → Fence K β p)
    {D ε : ℋ ℝ} {p : ℋ (X 4)} {p₀} (hd : Wide D (rad p₀)) (hp : Cv p p₀)
    (ht : p₀ 0 ∈ I) (ht' : Ev (p 0 ∈ I))
    {g : ℋ Ten} (hm : Ev (Temporal (g (zoom D p))))
    (he : Close ε (scaled D g p) (scaled D β p)) :
    Ev (Fence (K+1) g (zoom D p)) := by
  obtain ⟨_, b, hb, htb⟩ := h.bound hd hp (hi ht)
  obtain ⟨u, hu⟩ := grad_limit hd hp
  refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs => ?_
  obtain ⟨a, _, hs'⟩ := exists_cv_mem isCompact_Icc hs
  have hc : IsTime b dtCov ((K+1) • dtCov + a • u) := by
    rw [add_comm K, add_smul, one_smul, add_assoc]
    apply limit_time_add htb hb ((hs'.smul hu).const_add _)
    evt [hd.pos, ht', hs] with hd ht hs
    rw [fence_scale hd (h.metric (zoom D p) (hi ht)).temporal]
    exact hf (zoom D p) ht _ hs
  evt [hd.pos, hm, time_ev hc (he.left hb) ((hs'.smul hu).const_add _)] with hd hm ht
  exact (fence_scale hd hm).mp ht

/-! ### Finite propagation windows -/

def band (I : Set ℝ) (L z : ℝ) : Set (X 4) :=
  {p | p 0 ∈ I ∧ |height p - z| ≤ L}

def sector (t K z : ℝ) : Set (X 4) :=
  Wave.slab (uIcc 0 t) ∩ {p | |height p - z| + K * |p 0| < 4*K}

variable {t K z : ℝ}

lemma band_closed {L : ℝ} (hi : IsClosed I) : IsClosed (band I L z) :=
  (hi.preimage (continuous_apply 0)).inter
    (isClosed_le (height_reg.continuous.sub continuous_const).abs continuous_const)

lemma sector_band (hk : 0 < K) (ht : uIcc 0 t ⊆ I) :
    closure (sector t K z) ⊆ band I (4*K) z := by
  have hs : sector t K z ⊆ band (uIcc 0 t) (4*K) z := by
    rintro p ⟨hp, hb⟩
    exact ⟨hp, (le_add_of_nonneg_right (mul_nonneg hk.le (abs_nonneg _))).trans hb.le⟩
  exact (closure_minimal hs (band_closed isClosed_Icc)).trans fun _ h => ⟨ht h.1, h.2⟩

lemma rad_le_exp (p : X 4) : rad p ≤ Real.exp (height p) := by
  rw [height, level, Real.exp_log (level_base _)]
  nlinarith [sq_nonneg (rad p - 1/2)]

lemma sector_window (hk : 0 < K) : Window (uIcc 0 t) (sector t K z) := by
  refine ⟨inter_subset_left, fun p hp => ?_, ?_⟩
  · have ho : IsOpen {p | |height p - z| + K * |p 0| < 4*K} :=
      isOpen_lt ((height_reg.continuous.sub continuous_const).abs.add
        (continuous_const.mul (continuous_apply 0).abs)) continuous_const
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp.2))
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨max |t| (Real.exp (4*K + z)), fun p hp => ?_⟩
  obtain ⟨ht, hb⟩ := sector_band hk subset_rfl (subset_closure hp)
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hb))
  have hr := (norm_le_len _).trans ((rad_le_exp p).trans he)
  rw [mem_closedBall_zero_iff, ← X.cons_tail p, X.norm_cons]
  apply max_le_max _ hr
  rw [Real.norm_eq_abs]
  obtain ⟨hl, hu⟩ := ht
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hl,
    hu.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

lemma sector_here {p : X 4} (hk : 0 < K) (ht : |p 0| < 4) :
    p ∈ sector (p 0) K (height p) := by
  refine ⟨right_mem_uIcc, ?_⟩
  simpa [mul_comm K] using mul_lt_mul_of_pos_right ht hk

lemma time_side {s : ℝ} (hs : s ∈ uIcc 0 t) : Real.sign t * s = |s| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [uIcc_of_ge ht.le] at hs
    rw [Real.sign_of_neg ht, abs_of_nonpos hs.2, neg_one_mul]
  · simp only [uIcc_self, mem_singleton_iff] at hs; simp [hs]
  · rw [uIcc_of_le ht.le] at hs
    rw [Real.sign_of_pos ht, abs_of_nonneg hs.1, one_mul]

lemma sign_bound (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- Outflow thanks to Fence. Freeze signs of the two absolute values in
the inequality defining sector (for time use sign t, not sign (p 0)). -/
lemma sector_escape {g : Ten} (hk : 0 < K)
    (hf : ∀ p ∈ closure (sector t K z), Temporal (g p) ∧ Fence K g p) :
    Escapes g (Real.sign t) (sector t K z) := by
  by_cases ht : t = 0
  · subst t; rw [Real.sign_zero]; exact escapes_zero
  apply Escapes.of_barrier
  intro p hp hn
  have hm := (sector_band hk subset_rfl hp).1
  let a := Real.sign (height p - z)
  let b := Real.sign t
  let e : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd := (((height_diff p).hasFDerivAt.sub_const z).const_mul a).add
    (((e.hasFDerivAt (x := p)).const_mul b).const_mul K)
  refine ⟨_, hd.differentiableAt, ?_, fun v hv => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change a * (height y - z) + K * (b * y 0) ≤ a * (height p - z) + K * (b * p 0)
    unfold a b
    rw [time_side right_mem_uIcc, time_side hm, time_side hy.1]
    have ha : a * (height y - z) ≤ |height y - z| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound _)
    apply (add_le_add_left ha _).trans
    exact hy.2.le.trans (not_lt.mp fun h => hn ⟨hm, h⟩)
  · obtain ⟨hg, hf⟩ := hf p hp
    have hab : |b * a| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sign_bound _)).trans (sign_bound _)
    have h := hg.isTime_iff.mp (hf _ (abs_le.mp hab)) v hv.future hv.ne
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dtCov_dot, grad_dot,
      smul_eq_mul, smul_eq_mul] at h
    rw [hd.fderiv]
    change 0 < b * (a * fderiv ℝ height p v + K * (b * v 0))
    convert h using 1
    unfold b
    rcases Real.sign_apply_eq_of_ne_zero _ ht with e | e <;> rw [e] <;> ring

/-! ### Canonical value in bandwidth -/

def Works (β : Ten) (u : Data) (f : Ten) (K : ℝ) (g : Ten) (p : X 4) :=
  Solution β u f g p ∧ Fence K g p

def Candidate (β : Ten) (u : Data) (f : Ten) (K : ℝ) (I : Set ℝ) (p : X 4) (g : Ten) :=
  ∀ q ∈ band I (4*K) (height p), Works β u f K g q

def canonical (β : Ten) (u : Data) (f : Ten) (K : ℝ) (I : Set ℝ) : Ten :=
  fun p => Classical.epsilon (Candidate β u f K I p) p

section

variable {u : Data} {f g : Ten} {p : X 4}

lemma canonical_value (hk : 0 < K) (hi : uIcc 0 (p 0) ⊆ I) (ht : |p 0| < 4)
    (h : Candidate β u f K I p g) :
    canonical β u f K I p = g p := by
  let v := Classical.epsilon (Candidate β u f K I p)
  have hc : Candidate β u f K I p v := Classical.epsilon_spec (show ∃ g, _ from ⟨g, h⟩)
  have hs := sector_band (z := height p) hk hi
  exact agree (sector_window hk) (fun q hq => (hc q (hs hq)).1)
    (fun q hq => (h q (hs hq)).1)
    (sector_escape hk fun q hq =>
      let ⟨s, f⟩ := hc q (hs hq)
      ⟨s.metric.temporal, f⟩)
    (subset_closure (sector_here hk ht))

lemma canonical_germ (hk : 0 < K) (hi : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hp : p 0 ∈ interior I) (ht : |p 0| < 4)
    (h : ∀ q ∈ band I (5*K) (height p), Works β u f K g q) :
    canonical β u f K I =ᶠ[𝓝 p] g := by
  filter_upwards [
    (continuous_apply 0).continuousAt.eventually (mem_interior_iff_mem_nhds.mp hp),
    (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds ht),
    height_reg.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hk)] with x hx ht he
  refine canonical_value hk (hi.uIcc_subset h0 hx) ht ?_
  rintro q ⟨hq, hb⟩
  apply h q
  refine ⟨hq, ?_⟩
  rw [Real.dist_eq] at he
  linarith only [abs_sub_le (height q) (height x) (height p), hb, he]

lemma Works.congr {g' : Ten} (h : Works β u f K g p) (he : g' =ᶠ[𝓝 p] g) :
    Works β u f K g' p := by
  obtain ⟨⟨hs, hb, hr, hm⟩, hf⟩ := h
  refine ⟨⟨?_, hb, hr, hm⟩, ?_⟩
  · filter_upwards [hs, he.eventuallyEq_nhds] with q hs he
    exact hs.congr .rfl (fun _ => rfl) rfl he
  · rwa [Fence, he.self_of_nhds]

end

/-! ### Locating a band in a fixed patch -/

lemma locate {D : ℋ ℝ} {p : ℋ (X 4)} {p₀} (hd : Wide D (rad p₀)) (hp : Cv p p₀)
    (hi : IsCompact I) (L : ℝ) :
    ∃ r R, Wide D r ∧ 0 < R ∧ ∀ {q : ℋ (X 4)},
      Ev (zoom D q ∈ band I L (height (zoom D p))) →
      ∃ q₀, Cv q q₀ ∧ q₀ 0 ∈ I ∧ rad q₀ ∈ Ioo r R := by
  obtain ⟨d, d0, hc, hs⟩ := hd.inv_limit
  let H := Real.log (d^2 + rad p₀ ^ 2)
  have hl : Cv (level (D⁻¹ ^ 2) p) H :=
    ((hc.pow 2).add ((cv_rad hp).pow 2)).log (by rcases hs with h | h <;> positivity)
  -- Limiting radius at height offset z. If d=0 this stays strictly positive.
  let ρ (z : ℝ) := Real.sqrt (Real.exp (z + H) - d^2)
  have mono : Monotone ρ := by
    intro z w h; unfold ρ; gcongr
  obtain ⟨r, hr, hlo⟩ : ∃ r, Wide D r ∧ r < ρ (-L) := by
    rcases d0.eq_or_lt with h | h
    · have hpos : 0 < ρ (-L) := by
        unfold ρ; rw [← h, sq, zero_mul, sub_zero]; positivity
      obtain ⟨r, hr, hlo⟩ := exists_between hpos
      exact ⟨r, hd.weaken (fun _ => hr), hlo⟩
    · have hm : Cv D d⁻¹ := by simpa using hc.inv₀ h.ne'
      exact ⟨-1, .compact hm (inv_pos.mpr h), neg_one_lt_zero.trans_le (Real.sqrt_nonneg _)⟩
  refine ⟨r, ρ L + 1, hr, by unfold ρ; positivity, fun {q} hq => ?_⟩
  obtain ⟨z, hz, hz'⟩ := exists_cv_mem isCompact_Icc (hq.mono fun h => abs_le.mp h.2)
  have hρ : Cv (rad q) (ρ z) := by
    refine Cv.congr_ev (((hz'.add hl).rexp.sub (hc.pow 2)).sqrt) ?_
    evt [hd.pos] with hd
    rw [level_zoom hd, level_zoom hd, add_sub_add_left_eq_sub, sub_add_cancel, level,
      Real.exp_log (by positivity), add_sub_cancel_left]
    exact Real.sqrt_sq (len_nonneg _)
  obtain ⟨q₀, hcq, ht, hr⟩ := cv_point_of_rad (p := q) hi (hq.mono fun h => h.1) hρ
  refine ⟨_, hcq, ht, ?_⟩
  rw [hr]
  exact ⟨hlo.trans_le (mono hz.1), (mono hz.2).trans_lt (lt_add_one _)⟩

/-! ### Gluing -/

lemma time_bound (h : B.Valid) {t} (ht : t ∈ B.time) : |t| < 2 :=
  abs_lt.mpr ⟨by linarith only [ht.1, h.small.2], by linarith only [ht.2, h.small.2]⟩

lemma unscale_temporal {g : Ten} {p : X 4} {D : ℝ} {k : ℕ∞} (hd : 0 < D)
    (h : TemporalAt k (scaled D g) p) : TemporalAt k g (zoom D p) := by
  rw [← scaled_inv hd g]
  exact scaled_temporalAt (inv_pos.mpr hd) (by rwa [inv_zoom D p hd])

structure Development (β : Ten) (δ : ℋ ℝ) (u : ℋ Data) (f g : ℋ Ten)
    (I : Set ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  works : Ev (∀ p, p 0 ∈ I → Works β u f K g p ∧ TemporalAt 800 g p)
  close {D : ℋ ℝ} {p : ℋ (X 4)} {p₀} : Wide D (rad p₀) → Cv p p₀ → p₀ 0 ∈ I →
    Twin 800 (err (δ^3) D) (scaled D g) (scaled D β) p p

variable {δ : ℋ ℝ} {d u : ℋ Data} {f : ℋ Ten}

namespace Problem

variable (h : Problem B β δ d u f)
include h

/-- Twin estimates and development at any test sequence, by finding the
appropriate band and solving locally in the zoom. -/
lemma glue_at {K a : ℝ} (ha : a ∈ Ioo (0 : ℝ) B.a) (hk : 0 < K)
    (hf : ∀ p, p 0 ∈ span a → Fence K β p)
    {D : ℋ ℝ} {p : ℋ (X 4)} {p₀} (hd : Wide D (rad p₀)) (hp : Cv p p₀)
    (ht : p₀ 0 ∈ times a) :
    let g : ℋ Ten := canonical β u f (K+1) (span a)
    Ev (Works β u f (K+1) g (zoom D p) ∧ TemporalAt 800 g (zoom D p)) ∧
      Twin 800 (err (δ^3) D) (scaled D g) (scaled D β) p p := by
  intro g
  obtain ⟨b, hab, hb⟩ := exists_between ha.2
  have hk' := add_pos hk one_pos
  obtain ⟨r, R, hr, hR, hl⟩ := locate hd hp (I := span a) isCompact_Icc (5*(K+1))
  obtain ⟨w, hw⟩ := h.patch (times_zero (ha.1.trans hab)) (span_times hb) hr hR
  -- Test the resulting solution throughout the band.
  have hb {q : ℋ (X 4)} (hq : Ev (zoom D q ∈ band (span a) (5*(K+1)) (height (zoom D p)))) :
      Ev (Works β u f (K+1) w (zoom D q)) ∧
      Twin 800 (err (δ^3) D) (scaled D w) (scaled D β) q q := by
    obtain ⟨x, hx, ht, hr'⟩ := hl hq
    obtain ⟨hs, hc⟩ := hw hx (span_times hab ht) hr'
    exact ⟨hs.and (fence_transfer h.base (span_times ha.2) hf
      (hr.weaken fun h => h.trans hr'.1) hx ht (hq.mono (·.1))
      (hs.mono fun h => h.metric.temporal) hc.val), hc⟩
  have ha' : Ev (∀ q, zoom D q ∈ band (span a) (5*(K+1)) (height (zoom D p)) →
      Works β u f (K+1) w (zoom D q)) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hq => (hb hq).1
  have htp := (cv_time hp).ev (isOpen_Ioo.mem_nhds ht)
  obtain ⟨hs, hc⟩ := hb (q := p) (by
    evt [htp] with ht
    exact ⟨times_span ht, by rw [sub_self, abs_zero]; positivity⟩)

  -- Thus we have the canonical solution locally.
  have he : Ev (g =ᶠ[𝓝 (zoom D p)] w) := by
    evt [ha', htp, hd.pos] with hall ht hd
    change zoom D p 0 ∈ times a at ht
    refine canonical_germ hk' ordConnected_Icc (times_span (times_zero ha.1))
      (by rw [span, interior_Icc]; exact ht)
      ((time_bound h.valid (span_times ha.2 (times_span ht))).trans (by norm_num)) ?_
    intro q
    simpa only [zoom_inv D q hd] using hall (zoom D⁻¹ q)
  refine ⟨?_, hc.congr_left (he.mono fun h => scaled_congr h)⟩
  evt [hs, hc.reg, he, hd.pos] with hs hr he hd
  refine ⟨Works.congr hs he, TemporalAt.congr ?_ he⟩
  exact unscale_temporal hd ⟨hr, (scaled_temporalAt hd hs.1.metric).eventually_temporal⟩

lemma glue {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) B.a) :
    ∃ (g : ℋ Ten) (K : ℝ), Development β δ u f g (span s) K := by
  obtain ⟨a, hsa, ha⟩ := exists_between hs.2
  have ha' : a ∈ Ioo (0 : ℝ) B.a := ⟨hs.1.trans hsa, ha⟩
  obtain ⟨K, hk, hf⟩ := exists_fence h.base isCompact_Icc (span_times ha)
  exact ⟨canonical β u f (K+1) (span a), K+1, add_pos hk one_pos,
    zoom_tests isCompact_Icc
      (fun hd hp ht _ => (h.glue_at ha' hk hf hd hp (span_times hsa ht)).1),
    fun hd hp ht => (h.glue_at ha' hk hf hd hp (span_times hsa ht)).2⟩

end Problem

/-! ### Spacelike post barriers

The outward conormal at the reference cylinder (negative radial differential)
is null, cooriented. At depth b inside (in the range at issue) the dual quadratic
form on minus dr is O(b), so tilting the covector by Ab·dt is enough (large fixed A).
-/

lemma tilt_time {g : Mat 4} (hg : Temporal g) {n : X 4} {c : ℝ} (hc : 0 < c)
    (hn : 0 < g.inv.bil dtCov n) (h : g.inv.bil n n ≤ c * g.inv.bil dtCov n) :
    IsTime g dtCov (c • dtCov - n) := by
  rw [sub_eq_add_neg]
  constructor
  · rw [Mat.bil_neg_left, Mat.bil_neg_right, neg_neg, hg.isMetric.bil_inv_mv]
    simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
      Mat.bil_neg_left, Mat.bil_neg_right, smul_eq_mul,
      hg.isMetric.symm.inv.bil n dtCov]
    linarith only [mul_pos hc hn, h, mul_neg_of_pos_of_neg (mul_pos hc hc) hg.neg]
  · rw [dotProduct_neg, ← Mat.bil_eq_dot, Mat.bil_add_right, Mat.bil_smul_right,
      Mat.bil_neg_right, smul_eq_mul]
    linarith only [mul_neg_of_pos_of_neg hc hg.neg, hn]

lemma tilt_ev {g g' : ℋ (Mat 4)} {n n' : ℋ (X 4)} {g₀ n₀} {b A : ℋ ℝ}
    (hb : Ev (0 < b)) (ha : Follows A atTop)
    (ht : Temporal g₀) (hp : Lightlike g₀ dtCov (g₀.inv.mv n₀))
    (hg : Cv g' g₀) (hn : Cv n' n₀)
    (hc : Close b g g') (hd : Close b n n')
    (hz : Ev (Temporal g' ∧ Lightlike g' dtCov (g'.inv.mv n')))
    (hm : Ev (Temporal g)) :
    Ev (IsTime g dtCov ((A*b) • dtCov - n)) := by
  have hi := hc.smooth hg ((Mat.smoothAt_inv ht.lorentz.det).lower le_top)
  have hq : Close b (g.inv.bil n n) (g'.inv.bil n' n') :=
    (hi.prod (hd.prod hd)).smooth_all (Mat.smooth_bil.of_le (by norm_cast))
  obtain ⟨C, herr⟩ := hq.error
  let c := g₀.inv.bil dtCov n₀ / 2
  have hpos : 0 < g₀.inv.bil dtCov n₀ := by rw [Mat.bil_eq_dot]; exact hp.2
  have hc0 : 0 < c := half_pos hpos
  have ht : Cv (g.inv.bil dtCov n) (g₀.inv.bil dtCov n₀) := by
    simp only [Mat.bil_eq_dot, dtCov_dot]
    exact cv_time (cv_raise ht (hc.left hg) (hd.left hn))

  evt [hb, hm, hz, herr, ht.ev (lt_mem_nhds (half_lt_self hpos)),
    ha.eventually (eventually_gt_atTop 0), ha.eventually (eventually_ge_atTop (C / c))]
    with hb hm hz herr ht ha ha'
  have he : g'.inv.bil n' n' = 0 := (hz.1.isMetric.bil_inv_mv ..).symm.trans hz.2.1
  rw [he, sub_zero, Real.norm_eq_abs, abs_of_pos hb] at herr
  refine tilt_time hm (mul_pos ha hb) (hc0.trans ht)
    (((le_abs_self _).trans herr).trans ?_)
  rw [mul_right_comm A]
  exact mul_le_mul_of_nonneg_right (((div_le_iff₀ hc0).mp ha').trans
    (mul_le_mul_of_nonneg_left ht.le ha.le)) hb.le

lemma foot {p : ℋ (X 4)} {p₀} {b : ℋ ℝ} (hp : Cv p p₀)
    (hb : Cv b 0) (hr : Ev (rad p = 1-b)) :
    ∃ q : ℋ (X 4), Close b p q ∧ Ev (rad q = 1) := by
  let q : ℋ (X 4) := zoom (1-b)⁻¹ p
  have hc : Cv (1-b) 1 := by simpa using hb.const_sub 1
  have hd := hc.ev (lt_mem_nhds zero_lt_one)
  have hq : Cv q p₀ := by simpa [zoom_one] using cv_zoom (hc.inv₀ one_ne_zero) hp
  have he : Close b (1-b) 1 :=
    ⟨⟨_, hc, cv_const⟩, Gauge.Dom.of_le (.all (by intro; simp))⟩
  have hey : Close b (zoom (1-b) q) (zoom 1 q) :=
    (he.prod (.refl hq)).smooth_all (smooth_zoom.of_le (by norm_cast))
  refine ⟨q, hey.congr (hd.mono fun h => zoom_inv _ p h) (.all (zoom_one _)), ?_⟩
  evt [hd, hr]
  rw [show q = _ from rfl, zoom_rad _ _ (inv_pos.mpr hd), hr, inv_mul_cancel₀ hd.ne']

/-- Uniform exponential tilt rate A works for depths in [δ², δ]. -/
def Barrier (g : Ten) (I : Set ℝ) (δ A : ℝ) :=
  ∀ p, p 0 ∈ I → ∀ b ∈ Icc (δ^2) δ, rad p = 1 - b →
    IsTime (g p) dtCov ((A*b) • dtCov - gradCov rad p)

lemma exists_barrier (hB : B.Valid) (hβ : Base B β) {g : ℋ Ten}
    (hδ : Tiny δ) (hi : IsCompact I) (hs : I ⊆ B.time)
    (hg : Ev (∀ p, p 0 ∈ I → Temporal (g p)))
    (hc : ∀ {p : ℋ (X 4)} {p₀}, Cv p p₀ → p₀ 0 ∈ I → Close (δ^3) (g p) (β p)) :
    ∃ A > 0, Ev (Barrier g I δ A) := by
  apply spill_large
  intro A ha
  unfold Barrier
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun ht =>
    Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun hb => Ev.imp_iff.mpr fun hr => ?_
  have hbp : Ev (0 < b) := by evt [hb, hδ.pos] with hb hd; exact (pow_pos hd _).trans_le hb.1
  have hbc : Cv b 0 :=
    squeeze_zero' (hbp.mono (·.le)) (hb.mono (·.2)) hδ.cv
  have hc1 : Cv (rad p) 1 := by
    refine Cv.congr_ev (x := 1-b) ?_ (hr.mono (·.symm))
    simpa using hbc.const_sub 1
  obtain ⟨p₀, hp, ht₀, hr₀⟩ := cv_point_of_rad hi ht hc1
  obtain ⟨q, hq, hqr⟩ := foot hp hbc hr
  have hd : ordinary.Dom (δ^3) b := by
    refine (hδ.dom (m := 2) (by decide)).trans (Gauge.Dom.of_le ?_)
    evt [hb]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb.1.trans (le_abs_self _)
  have hcv := hq.symm.left hp
  have hreg := hβ.metric p₀ (hs ht₀)
  have hn : CAt 1 (gradCov rad) p₀ := gradCov_reg (reg_rad (by rw [hr₀]; norm_num))
  refine tilt_ev hbp ha hreg.temporal (hβ.edge hB (hs ht₀) hr₀)
    (hcv.post hreg.smooth.continuousAt) (hcv.post hn.continuousAt)
    (((hc hp ht₀).mono hd).trans (hq.smooth hcv (hreg.smooth.lower (by decide))))
    (hq.smooth hcv hn) ?_ ?_
  · evt [hcv.ev (time_nhds (hs ht₀)), hqr] with ht hr
    exact ⟨(hβ.metric _ ht).temporal, hβ.edge hB ht hr⟩
  · evt [hg, ht]; exact hg _ ht

section

variable {k : ℕ} {s : ℝ} {g : ℋ Ten}

lemma Sky.barrier (h : Sky β δ d k s g) (hB : B.Valid) (hβ : Base B β)
    (hδ : Tiny δ) (hs : 0 < s) :
    ∃ A > 0, Ev (Barrier g (Icc 0 1) δ A) := by
  exact exists_barrier hB hβ hδ isCompact_Icc (unit_times hB.small.1)
    (h.metric.mono fun hg _ ht => (hg _ (unit_times hs ht)).temporal)
    (fun hp ht => (h.local_close hp (unit_times hs ht)).val)

end

/-! ### Cut sector for vacuum -/

def depth (c A t : ℝ) := c * Real.exp (-A*t)

def margin (c A : ℝ) (p : X 4) := 1 - depth c A (p 0) - rad p

lemma margin_deriv {p : X 4} (hp : 0 < rad p) (c A : ℝ) :
    DifferentiableAt ℝ (margin c A) p ∧
    gradCov (margin c A) p = (A * depth c A (p 0)) • dtCov - gradCov rad p := by
  let e : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hr := (reg_rad hp).diff1.hasFDerivAt
  have h := (((((e.hasFDerivAt (x := p)).const_mul (-A)).exp).const_mul c).const_sub 1).sub hr
  refine ⟨h.differentiableAt, dotProduct_eq _ _ fun v => ?_⟩
  rw [sub_dotProduct, smul_dotProduct, grad_dot, dtCov_dot, grad_dot]
  refine (congrArg (· v) h.fderiv).trans (congrArg (· - fderiv ℝ rad p v) ?_)
  change -(c * (Real.exp (-A * p 0) * (-A * v 0))) = A * (c * Real.exp (-A * p 0)) * v 0
  ring

def inner (I : Set ℝ) (c A : ℝ) :=
  {p | p 0 ∈ I ∧ 0 ≤ p 0 ∧ margin c A p < 0}

section

variable {c A : ℝ}

lemma margin_cont : Continuous (margin c A) :=
  (continuous_const.sub (continuous_const.mul
    (continuous_const.mul (continuous_apply 0)).rexp)).sub cont_rad

lemma inner_cl (hi : IsClosed I) {p} (hp : p ∈ closure (inner I c A)) :
    p 0 ∈ I ∧ 0 ≤ p 0 ∧ margin c A p ≤ 0 :=
  closure_minimal (s := inner I c A) (t := {p : X 4 | p 0 ∈ I ∧ 0 ≤ p 0 ∧ margin c A p ≤ 0})
    (fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩)
    ((hi.preimage (continuous_apply 0)).inter ((isClosed_le continuous_const
      (continuous_apply 0)).inter (isClosed_le margin_cont continuous_const))) hp

lemma depth_bounds (hc : c ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hs : c ≤ Real.exp (-A * 2)) (ht : t ∈ Icc (0 : ℝ) 2) :
    c^2 ≤ Real.exp (-A*2) * c ∧ Real.exp (-A*2) * c ≤ depth c A t ∧ depth c A t ≤ c := by
  have hn := neg_neg_of_pos hA
  rw [mul_comm _ c, depth, sq]
  refine ⟨mul_le_mul_of_nonneg_left hs hc.1.le, mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hn.le)) hc.1.le, ?_⟩
  exact mul_le_of_le_one_right hc.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le ht.1))

lemma inner_escape {g : Ten} (hi : IsClosed I) (hb : ∀ t ∈ I, t < 2)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hs : c ≤ Real.exp (-A * 2))
    (hg : ∀ p, p 0 ∈ I → Temporal (g p)) (hbar : Barrier g I c A)
    (ht : 0 ≤ t) :
    Escapes g (Real.sign t) (inner I c A) := by
  rcases ht.eq_or_lt with he | ht
  · subst t; rw [Real.sign_zero]; exact escapes_zero
  rw [Real.sign_of_pos ht]
  apply Escapes.of_barrier
  intro p hp hn
  obtain ⟨hpi, hpt, hm⟩ := inner_cl hi hp
  have hz : margin c A p = 0 := hm.eq_or_lt.resolve_right (fun hx => hn ⟨hpi, hpt, hx⟩)
  obtain ⟨hd₁, hd₂, hd₃⟩ := depth_bounds hc hA hs ⟨hpt, (hb _ hpi).le⟩
  have hr := (sub_eq_zero.mp hz).symm
  have hr0 : 0 < rad p := by rw [hr]; exact sub_pos.mpr (hd₃.trans_lt hc.2)
  refine ⟨margin c A, (margin_deriv hr0 c A).1, ?_, fun v hv => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact hq.2.2.le.trans hz.ge
  · rw [one_mul, ← grad_dot, (margin_deriv hr0 c A).2]
    exact (hg p hpi).isTime_iff.mp (hbar p hpi _ ⟨hd₁.trans hd₂, hd₃⟩ hr)
      v hv.future hv.ne

end

lemma sector_vac {c A : ℝ} {u : Data} {f g : Ten}
    (hi : IsClosed I) (ho : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hb : ∀ t ∈ I, t < 2)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hs : c ≤ Real.exp (-A * 2))
    (hk : 0 < K) (hbar : Barrier g I c A)
    (hw : ∀ p, p 0 ∈ I → Works β u f K g p)
    (hf : ∀ p, p 0 ∈ I → 1 - 2*c < rad p → f =ᶠ[𝓝 p] 0)
    (hu : ∀ x, 1 - 2*c < len x → ConstraintsAt 0 u.1 u.2 x)
    {p : X 4} (hp : p 0 ∈ I) (ht : 0 ≤ p 0)
    (hr : 1 - Real.exp (-A * 2) * c < rad p) :
    ric g p = 0 := by
  let S := sector (p 0) K (height p)
  let T := inner I c A
  have hsub := ho.uIcc_subset h0 hp
  have hsol (x) (hx : x ∈ closure S) := hw x (sector_band hk hsub hx).1
  have hregion (x) (hx : x ∈ closure T) : x 0 ∈ I ∧ 1 - 2*c < rad x := by
    obtain ⟨hxi, hxt, hm⟩ := inner_cl hi hx
    have hd := (depth_bounds hc hA hs ⟨hxt, (hb _ hxi).le⟩).2.2
    unfold margin at hm
    exact ⟨hxi, by linarith only [hm, hd, hc.1]⟩

  have hS : Window (uIcc 0 (p 0)) (S ∩ T) := by
    refine (sector_window hk).inter ?_
    intro x hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (margin_cont.continuousAt.eventually
        (gt_mem_nhds hx.2.2.2))] with y hy hm
    have hy' : y 0 ∈ Icc 0 (p 0) := by rw [← uIcc_of_le ht]; exact hy.1
    exact ⟨hsub hy.1, hy'.1, hm⟩
  refine vacuum hS (fun _ hx => (hsol _ (closure_mono inter_subset_left hx)).1)
    ?_ ?_ ?_ (subset_closure ?_)
  · exact (sector_escape hk (fun x hx => ⟨(hsol x hx).1.metric.temporal, (hsol x hx).2⟩)).inter
      (inner_escape hi hb hc hA hs (fun x hx => (hw x hx).1.metric.temporal) hbar ht)
  · intro x hx
    obtain ⟨hi, hr⟩ := hregion x (closure_mono inter_subset_right hx)
    exact hf x hi hr
  · exact fun _ hx _ => hu _ (hregion _ (subset_closure hx.2)).2
  · have ht' := hb _ hp
    refine ⟨sector_here hk (by rw [abs_of_nonneg ht]; exact ht'.trans (by norm_num)), hp, ht, ?_⟩
    have hd := (depth_bounds hc hA hs ⟨ht, ht'.le⟩).2.1
    unfold margin
    linarith only [hr, hd]

/-! ### Conclusion of wave step -/

/-- The wave evolution step. -/
public theorem develop (hb : B.Valid) (hδ : Tiny δ) (hβ : Base B β)
    (hp : Plan B β δ d u f) :
    ∃ g : ℋ Ten, Sky β δ d 800 (B.a / 2) g := by
  let s := B.a / 2
  have hs := half_pos hb.small.1
  have hs' := half_lt_self hb.small.1
  have hz : 0 ∈ span s := times_span (times_zero hs)
  have hsub : span s ⊆ B.time := span_times hs'
  obtain ⟨g, K, h⟩ := Problem.glue ⟨hb, hδ, hβ, hp⟩ ⟨hs, hs'⟩
  refine ⟨g, h.works.mono (fun hw _ ht => (hw _ (times_span ht)).2),
    fun hd hcv ht => h.close hd hcv (times_span ht), ?_, ?_⟩
  · evt [h.works, hp.good, hδ.pos] with hw hg hd
    intro x hx
    have hr : 1 - 2*δ < len x := by
      change 1 - δ < len x at hx; linarith only [hx, hd]
    have he := ((hw (X.cons 0 x) hz).1.1.solves.seed rfl).2.1
    rw [X.tail_cons] at he
    exact he.trans ((hg x).2 hr).1
  obtain ⟨A, hA, hbar⟩ := exists_barrier hb hβ hδ isCompact_Icc hsub
    (h.works.mono fun hw _ ht => (hw _ ht).2.temporal)
    (fun hcv ht => (strip_zoom (h.close .one hcv ht)).val)
  refine ⟨Real.exp (-A*2), Real.exp_pos _, ?_⟩

  evt [h.works, hp.stress, hp.good, hbar, hδ.pos, hδ.lt one_pos, hδ.lt (Real.exp_pos (-A*2))]
    with hw hf hg hbar hd hd1 hds
  intro p hp ht hr
  refine sector_vac isClosed_Icc ordConnected_Icc hz
    (fun _ ht => (abs_lt.mp (time_bound hb (hsub ht))).2) ⟨hd, hd1⟩ hA hds.le h.pos hbar
    (fun x hx => (hw x hx).1) ?_ (fun x hx => ((hg x).2 hx).2) (times_span hp) ht hr
  intro q hq hr
  filter_upwards [time_nhds (hsub hq), cont_rad.continuousAt.eventually (lt_mem_nhds hr)]
    with y hy hr
  exact (hf y hy).2 hr

end

/-!
## Packing pieces

To realize the post margin as a product band, re-space radially by a factor
decreasing in time: the new artificial post boundary is then spacelike
outflow.

Key calculations: `Vital.dr` (how dr changes); `Vital.covector`,
`null`, `out` (therefore the null cylinder is still null, and the post
barrier becomes a constant-radius spacelike cutoff). Bend by factor
`exp(A (1-t))` in radial distance from 1 — identity at gate, just a
radial relabeling at fold.

`finish` takes another fence and post barrier (uniform K,A) now for
the straightened metric. Eventually δ is small enough to accommodate
the band of width δ² even after bending (`Pack.reaches`, `Pack.covers`).
So can apply the packing proof for a single spacetime, `Pack.pack`:
check middle requirements in `ok`; match labels in `seam`.

-/

open Set Filter Topology Function
open Cyl (rad)

/-- Radial re-spacing. -/
def factor (A t : ℝ) := Real.exp (A * (1-t))
def target (A t : ℝ) (x : X 3) := 1 + factor A t * (len x - 1)
def stretch (A t : ℝ) (x : X 3) := target A t x • ang x
def bend (A : ℝ) (p : X 4) := X.cons (p 0) (stretch A (p 0) (X.tail p))

variable {A t : ℝ} {x : X 3} {p : X 4}

lemma factor_pos : 0 < factor A t := Real.exp_pos _

lemma factor_mem (ha : 0 < A) (ht : t ∈ Icc (0 : ℝ) 1) :
    factor A t ∈ Icc 1 (Real.exp A) :=
  ⟨Real.one_le_exp_iff.mpr (mul_nonneg ha.le (sub_nonneg.mpr ht.2)),
    Real.exp_le_exp.mpr (mul_le_of_le_one_right ha.le (sub_le_self _ ht.1))⟩

def goal (A : ℝ) (p : X 4) := target A (p 0) (X.tail p)

/-- Both radii positive, so `bend` is a local coordinate change. -/
structure Vital (A : ℝ) (p : X 4) : Prop where
  pos : 0 < rad p
  goal_pos : 0 < goal A p

lemma goal_eq : goal A p = 1 + factor A (p 0) * (rad p - 1) := rfl

lemma goal_cont (A : ℝ) : Continuous (goal A) :=
  continuous_const.add
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_apply _)))).mul (cont_rad.sub continuous_const))

lemma bend_cons : bend A (X.cons t x) = X.cons t (stretch A t x) := by simp [bend]

namespace Vital

lemma around (h : Vital A p) : ∀ᶠ q in 𝓝 p, Vital A q := by
  filter_upwards [cont_rad.continuousAt.eventually (lt_mem_nhds h.pos),
    (goal_cont A).continuousAt.eventually (lt_mem_nhds h.goal_pos)]
    with q hq hg using ⟨hq, hg⟩

lemma radius (h : Vital A p) : rad (bend A p) = goal A p := by
  rw [Cyl.rad, bend, X.tail_cons]
  exact len_ray (len_ang (len_pos.mp h.pos)) h.goal_pos

lemma back (h : Vital A p) : goal (-A) (bend A p) = rad p := by
  rw [goal_eq, h.radius, goal_eq, add_sub_cancel_left, ← mul_assoc]
  change 1 + (factor (-A) (p 0) * _) * _ = _
  rw [factor, neg_mul, Real.exp_neg, factor, inv_mul_cancel₀ (Real.exp_ne_zero _),
    one_mul, add_sub_cancel]

lemma neg (h : Vital A p) : Vital (-A) (bend A p) :=
  ⟨by rw [h.radius]; exact h.goal_pos, by rw [h.back]; exact h.pos⟩

lemma left (h : Vital A p) : bend (-A) (bend A p) = p := by
  change X.cons (p 0) (goal (-A) (bend A p) • ang (X.tail (bend A p))) = _
  have hu : ang (X.tail (bend A p)) = ang (X.tail p) := by
    rw [bend, X.tail_cons]
    exact ang_ray (len_ang (len_pos.mp h.pos)) h.goal_pos
  rw [h.back, hu, Cyl.rad, len_smul_ang, X.cons_tail]

lemma reg (h : Vital A p) : CAt 780 (bend A) p := by
  have r := reg_rad (k := 780) h.pos
  have l : CAt 780 (fun p : X 4 => p 0) p := (contDiff_apply ..).contDiffAt
  have f := (contDiffAt_const (c := A) |>.mul (contDiffAt_const (c := (1 : ℝ)) |>.sub l)).exp
  have g : CAt 780 (goal A) p := contDiffAt_const.add (f.mul (r.sub contDiffAt_const))
  have u : CAt 780 (fun p => ang (X.tail p)) p :=
    (contDiffAt_ang (len_pos.mp h.pos)).comp _ X.contDiff_tail.contDiffAt
  exact reg_cons l (g.smul u)

lemma dif (h : Vital A p) : DifferentiableAt ℝ (bend A) p := h.reg.diff (by decide)

lemma timely (h : Vital A p) : Timely (jac (bend A) p) :=
  timely_of_time (fun _ => rfl) h.dif
    (jac_left_det h.neg.dif h.dif (h.around.mono fun _ h => h.left))

lemma dr (h : Vital A p) (v : X 4) :
    fderiv ℝ rad (bend A p) ((jac (bend A) p).mv v) =
      factor A (p 0) * (fderiv ℝ rad p v - A * (rad p - 1) * v 0) := by
  let e : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have f := ((((e.hasFDerivAt (x := p)).const_sub 1).const_mul A).exp)
  have r := ((reg_rad h.pos).diff le_rfl).hasFDerivAt
  have dg := (f.mul (r.sub_const 1)).const_add 1
  have dg : HasFDerivAt (rad ∘ bend A) _ p :=
    dg.congr_of_eventuallyEq (h.around.mono fun _ h => h.radius)
  have r' := ((reg_rad h.neg.pos).diff le_rfl).hasFDerivAt.comp p h.dif.hasFDerivAt
  rw [jac_mv]
  refine (congrArg (· v) (r'.unique dg)).trans ?_
  change factor A (p 0) * fderiv ℝ rad p v +
    (rad p - 1) * (factor A (p 0) * (A * -(v 0))) = _
  ring

lemma time (h : Vital A p) : ∀ v : X 4, (jac (bend A) p).mv v 0 = v 0 :=
  jac_time (fun _ => rfl) h.dif

lemma covector (h : Vital A p) :
    (jac (bend A) p).tp.mv
      (gradCov rad (bend A p) + (A * (rad (bend A p) - 1)) • dtCov)
      = factor A (p 0) • gradCov rad p := by
  apply dotProduct_eq
  intro v
  rw [dotProduct_comm, Mat.dot_tp_mv, add_dotProduct, grad_dot, h.dr, smul_dotProduct,
    smul_dotProduct, dtCov_dot, h.time, h.radius, goal_eq, grad_dot]
  simp only [smul_eq_mul]
  ring

lemma shell (h : Vital A p) (hr : rad p = 1) : rad (bend A p) = 1 := by
  rw [h.radius, goal_eq, hr, sub_self, mul_zero, add_zero]

lemma null {g : Ten} (h : Vital A p) (ht : Temporal (g (bend A p))) (hr : rad p = 1)
    (hn : RefBox.cylinderAt (g (bend A p)) (bend A p)) :
    RefBox.cylinderAt (pullMetric (bend A) g p) p := by
  have hcv := h.covector
  rw [h.shell hr, sub_self, mul_zero, zero_smul, add_zero] at hcv
  have h' := ((h.timely.lightcov (ξ := gradCov rad _) ht).mpr hn).smul
    (inv_pos.mpr (factor_pos (A := A) (t := p 0)))
  rwa [hcv, Mat.mv_smul, inv_smul_smul₀ factor_pos.ne'] at h'

lemma out {g : Ten} {b : ℝ} (h : Vital A p) (ht : Temporal (g (bend A p)))
    (hr : rad (bend A p) = 1-b)
    (ho : IsTime (g (bend A p)) dtCov ((A*b) • dtCov - gradCov rad (bend A p))) :
    IsTime (pullMetric (bend A) g p) dtCov (-gradCov rad p) := by
  have e : (A*b) • dtCov - gradCov rad (bend A p) =
      -(gradCov rad (bend A p) + (A * (rad (bend A p) - 1)) • dtCov) := by
    rw [hr, show 1-b-1 = -b by ring, mul_neg, neg_smul]
    abel
  have h' := ((h.timely.isTime ht).mpr ho).smul
    (inv_pos.mpr (factor_pos (A := A) (t := p 0)))
  rwa [e, Mat.mv_neg, h.covector, smul_neg, inv_smul_smul₀ factor_pos.ne'] at h'

end Vital

/-! ### At most linear radius speeds -/

def Slow (g : Ten) (p : X 4) (C : ℝ) :=
  ∀ v, Future (g p) dtCov v → |fderiv ℝ rad p v| ≤ C * rad p * v 0

variable {g : Ten} {C : ℝ}

lemma rate_bound {r u K t : ℝ} (hr : 1/2 ≤ r)
    (h : |(1+r^2)⁻¹ * ((2*r)*u)| ≤ K*t) :
    |u| ≤ 3*K*r*t := by
  have hp : 0 < 2*r := mul_pos zero_lt_two ((half_pos one_pos).trans_le hr)
  have nn := (abs_nonneg _).trans h
  rw [abs_mul, abs_of_pos (by positivity : 0 < (1+r^2)⁻¹),
    abs_mul, abs_of_pos hp,
    inv_mul_le_iff₀ (by positivity)] at h
  have hs : 1 + r^2 ≤ 6*r^2 := by nlinarith only [hr]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (1+r^2) * (K*t) := h
    _ ≤ 6*r^2 * (K*t) := mul_le_mul_of_nonneg_right hs nn
    _ = _ := by ring

lemma Fence.slow {K : ℝ} (hf : Fence K g p) (hg : Temporal (g p))
    (hr : 1/2 ≤ rad p) : Slow g p (3*K) := by
  intro v hv
  have hp : 0 < rad p := (half_pos one_pos).trans_le hr
  have hs : fderiv ℝ (fun p => rad p ^ 2) p v = (2 * rad p) * fderiv ℝ rad p v := by
    simpa using congrArg (· v) (((reg_rad hp).diff le_rfl).hasFDerivAt.pow 2).fderiv
  apply rate_bound hr
  rw [← hs, ← grad_dot, ← smul_eq_mul, ← smul_dotProduct, ← grad_level (level_base p)]
  have l := ((hg.future_iff (hf 1 (by norm_num))).mp hv).2
  have r := ((hg.future_iff (hf (-1) (by norm_num))).mp hv).2
  simp only [height, add_dotProduct, smul_dotProduct, dtCov_dot, smul_eq_mul, one_mul,
    neg_mul, ← sub_eq_add_neg] at l r
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr l, sub_nonneg.mp r⟩

lemma Vital.slow (h : Vital A p) (hg : Temporal (g (bend A p))) (ha : 0 < A)
    (ht : p 0 ∈ Icc (0 : ℝ) 1) (hr : 1/2 ≤ rad p) (hc : 0 < C)
    (hs : Slow g (bend A p) C) : Slow (pullMetric (bend A) g) p (C+A) := by
  intro v hv
  have hu : 0 ≤ v 0 := (dtCov_dot v) ▸ hv.2
  have e := hs _ ((h.timely.future hg).mp hv)
  rw [h.time, h.dr, abs_mul, abs_of_pos factor_pos] at e
  have e' : rad (bend A p) ≤ factor A (p 0) * rad p := by
    rw [h.radius, goal_eq, mul_sub, mul_one]
    rw [add_comm, sub_add]
    exact sub_le_self _ (sub_nonneg.mpr (factor_mem ha ht).1)
  have e'' : |fderiv ℝ rad p v - A * (rad p - 1) * v 0| ≤ C * rad p * v 0 := by
    refine le_of_mul_le_mul_left (e.trans ?_) factor_pos
    rw [← mul_assoc, mul_left_comm (factor A (p 0))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e' hc.le) hu
  rw [add_mul, add_mul]
  rw [← sub_add_cancel (fderiv ℝ rad p v) (A * (rad p - 1) * v 0)]
  refine (abs_add_le ..).trans (add_le_add e'' ?_)
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hu]
  have hb : |rad p - 1| ≤ rad p :=
    abs_le.mpr ⟨by linarith only [hr], sub_le_self _ zero_le_one⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha.le) hu

/-! ### Stretch on the initial band -/

lemma wide_open (δ : ℝ) : IsOpen (wideBand δ) := isOpen_lt continuous_const continuous_len

lemma pre_wide {δ : ℝ} (hδ : 0 < δ) : preBand ⊆ wideBand δ :=
  fun _ hx => (sub_lt_self _ hδ).trans_le hx

lemma rad_cons : rad (X.cons t x) = len x := by rw [Cyl.rad, X.tail_cons]

lemma Vital.pre (A t : ℝ) (hx : x ∈ preBand) :
    Vital A (X.cons t x) ∧ stretch A t x ∈ preBand := by
  have hr : 1 ≤ rad (X.cons t x) := rad_cons.symm ▸ hx
  have hg : 1 ≤ goal A (X.cons t x) :=
    le_add_of_nonneg_right (mul_nonneg factor_pos.le (sub_nonneg.mpr hr))
  have hv : Vital A (X.cons t x) := ⟨zero_lt_one.trans_le hr, zero_lt_one.trans_le hg⟩
  rw [← hv.radius, bend_cons, rad_cons] at hg
  exact ⟨hv, hg⟩

lemma Vital.stretch_reg (h : Vital A (X.cons t x)) : CAt 100 (stretch A t) x := by
  have r := (h.reg.lower (by decide : (100 : ℕ∞) ≤ _)).comp x reg_plane
  have u := X.contDiff_tail.contDiffAt.comp x r
  simpa only [comp_def, bend_cons, X.tail_cons] using u

lemma Vital.stretch_left (h : Vital A (X.cons t x)) :
    stretch (-A) t (stretch A t x) = x := by
  simpa only [bend_cons, X.tail_cons] using congrArg X.tail h.left

lemma Vital.stretch_opp (h : Vital A (X.cons t x)) :
    Opp 100 (stretch A t) (stretch (-A) t) x := by
  have h' := h.neg
  rw [bend_cons] at h'
  have c (x : X 3) := (reg_plane (k := 100) (t := t) (x := x)).continuousAt
  refine ⟨h.stretch_reg, h'.stretch_reg,
    ((c x).eventually h.around).mono (fun _ h => h.stretch_left),
    ((c _).eventually h'.around).mono (fun _ h => ?_)⟩
  simpa only [neg_neg] using! h.stretch_left

lemma stretch_pre (A t : ℝ) : stretch A t '' preBand = preBand := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ hx => (Vital.pre A t hx).2)) ?_
  intro x hx
  obtain ⟨h, y⟩ := Vital.pre (-A) t hx
  exact ⟨_, y, by simpa using h.stretch_left⟩

lemma stretch_gate (A : ℝ) (x : X 3) : stretch A 1 x = x := by
  simp [stretch, target, factor, len_smul_ang]

/-! ### Packing -/

section pack

variable {b c δ : ℝ} {d : Data}

structure Pack (b c A C δ : ℝ) (d : Data) (g : Ten) : Prop where
  times_pos : 0 < b
  A_pos : 0 < A
  C_pos : 0 < C
  pos : 0 < δ
  small : δ < 1 / 2
  room : Real.exp A * δ^2 < δ
  reserve : Real.exp A * δ^2 < c * δ
  metric {p : X 4} : p 0 ∈ times b → TemporalAt 700 g p
  init : ∀ x ∈ wideBand δ, (slice g 0).eval x = d.eval x
  vac {p : X 4} : p 0 ∈ times b → 0 ≤ p 0 → 1 - c * δ < rad p → ric g p = 0
  straight : Straight b g
  barrier : Barrier g (Icc 0 1) δ A
  speed {p : X 4} : p 0 ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ rad p → Slow g p C

def caseMid (A : ℝ) (g : Ten) (L : Labels) : Middle where
  g := pullMetric (bend A) g
  label := L.label ∘ stretch A 0
  loc := stretch (-A) 0 ∘ L.loc

variable {J : ℕ} {E : EarlySlab} {v : AFData} {L : Labels}

lemma Labels.OK.inverse (h : L.OK J E v δ d) (hx : x ∈ wideBand δ) :
    Opp 100 L.label L.loc x := by
  have e := ((wide_open δ).eventually_mem hx).mono fun _ hx => h.left hx
  have l := h.label_reg _ hx
  have r := h.loc_reg _ ⟨x, hx, rfl⟩
  exact .of_left (by decide) l (jac_left_det (r.diff (by decide)) (l.diff (by decide)) e) e

namespace Pack

variable (h : Pack b c A C δ d g)
include h

lemma sq_pos : 0 < δ^2 := pow_pos h.pos _

lemma times_ok : Icc (0 : ℝ) 1 ⊆ times b :=
  unit_times h.times_pos

/-- At depth δ² the bending reaches an allowed barrier depth,
less than both δ (initial-data preparation) and cδ (vacuum reserve). -/
lemma reaches (ht : t ∈ Icc (0 : ℝ) 1) :
    let b := factor A t * δ^2
    δ^2 ≤ b ∧ b < δ ∧ b < c * δ :=
  let ⟨lo, hi⟩ := factor_mem h.A_pos ht
  have hm := mul_le_mul_of_nonneg_right hi h.sq_pos.le
  ⟨le_mul_of_one_le_left h.sq_pos.le lo, hm.trans_lt h.room, hm.trans_lt h.reserve⟩

lemma half : 1 / 2 < 1 - δ := by linarith only [h.small]

lemma covers (hp : p ∈ Middle.domain (δ^2)) :
    Vital A p ∧ 1 / 2 ≤ rad p ∧ 1 - δ < goal A p ∧ 1 - c*δ < goal A p := by
  have hr : 1-δ^2 ≤ rad p := hp.2
  obtain ⟨lo, hi, hhi⟩ := h.reaches hp.1
  have hp2 : 1/2 ≤ rad p :=
    h.half.le.trans ((sub_le_sub_left (lo.trans hi.le) _).trans hr)
  have hg : 1 - factor A (p 0) * δ^2 ≤ goal A p := by
    rw [goal_eq, sub_eq_add_neg, ← mul_neg]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hr]) factor_pos.le) _
  have hx := (sub_lt_sub_left hi _).trans_le hg
  have hpos := half_pos (zero_lt_one' ℝ)
  exact ⟨⟨hpos.trans_le hp2, hpos.trans (h.half.trans hx)⟩,
    hp2, hx, (sub_lt_sub_left hhi _).trans_le hg⟩

lemma temp (hp : Vital A p) (ht : p 0 ∈ times b) :
    TemporalAt 100 (pullMetric (bend A) g) p :=
  pull_temporal ((h.metric (p := bend A p) ht).of_le (by decide))
    (hp.reg.lower (by decide)) hp.timely

lemma good (hp : Vital A p) (ht : p 0 ∈ times b) (ht' : 0 ≤ p 0)
    (hr : 1 - c*δ < goal A p) : (caseMid A g L).GoodAt p := by
  have m := h.temp hp ht
  have g := h.metric (p := bend A p) ht
  refine ⟨m.metricAt, m.temporal, ?_, fun r => hp.null g.temporal r (h.straight _ ht (hp.shell r))⟩
  change ric (pullMetric _ _) _ = _
  rw [ric_pull (g.of_le (by decide)).metricAt (hp.reg.lower (by decide)) hp.timely.det,
    h.vac (p := bend A p) ht ht' (by rwa [hp.radius]), Mat.zero_pull]

omit h in
lemma in_domain (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ wideBand δ) :
    X.cons t x ∈ Middle.domain δ :=
  ⟨ht, by rw [X.tail_cons]; exact le_of_lt (show 1-δ < len x from hx)⟩

lemma start (hx : x ∈ wideBand (δ^2)) :
    Vital A (X.cons 0 x) ∧ stretch A 0 x ∈ wideBand δ := by
  obtain ⟨hp, _, hg, _⟩ := h.covers (p := X.cons 0 x)
    (in_domain (left_mem_Icc.mpr zero_le_one) hx)
  refine ⟨hp, ?_⟩
  rwa [← hp.radius, bend_cons, rad_cons] at hg

lemma loc (l : L.OK J E v δ d) (hx : x ∈ wideBand (δ^2)) :
    Opp 100 (caseMid A g L).label (caseMid A g L).loc x := by
  obtain ⟨hp, hr⟩ := h.start hx
  exact (l.inverse hr).comp hp.stretch_opp

lemma ok (l : L.OK J E v δ d) : (caseMid A g L).OK (δ^2) := by
  refine ⟨?_, ?_, ⟨C+A, add_pos h.C_pos h.A_pos, ?_⟩, ?_,
    fun _ hx => (h.loc l hx).reg, ?_, fun _ hx => (h.loc l hx).eq⟩
  · intro p hp
    obtain ⟨v, _, _, hr⟩ := h.covers hp
    exact h.good v (h.times_ok hp.1) hp.1.1 hr
  · intro x hx
    have hp := in_domain (right_mem_Icc.mpr zero_le_one) hx
    obtain ⟨v, _, _, hr⟩ := h.covers hp
    filter_upwards [v.around, times_nhds (h.times_ok hp.1),
      (continuous_apply 0).continuousAt.eventually (le_mem_nhds (show 0 < X.cons 1 x 0 from zero_lt_one)),
      (goal_cont A).continuousAt.eventually (lt_mem_nhds hr)]
      with p hp ht ht' hr using h.good hp ht ht' hr
  · intro p hp
    obtain ⟨v, hr, hg, _⟩ := h.covers hp
    have ht : bend A p 0 ∈ Icc (0 : ℝ) 1 := hp.1
    exact v.slow (h.metric (h.times_ok ht)).temporal h.A_pos hp.1 hr h.C_pos
      (h.speed ht (by rw [v.radius]; exact (h.half.trans hg).le))
  · intro p hp hr
    obtain ⟨v, _, _, _⟩ := h.covers hp
    have ht : bend A p 0 ∈ Icc (0 : ℝ) 1 := hp.1
    have e : rad (bend A p) = 1-factor A (p 0)*δ^2 := by
      rw [v.radius, goal_eq, hr]; ring
    obtain ⟨lo, hi, _⟩ := h.reaches hp.1
    exact v.out (h.metric (h.times_ok ht)).temporal e
      (h.barrier _ ht _ ⟨lo, hi.le⟩ e)
  · rintro _ ⟨x, hx, rfl⟩
    exact (h.loc l hx).back

lemma slice_eq (hx : x ∈ wideBand (δ^2)) :
    (slice (pullMetric (bend A) g) 0).eval x = (d.pull (stretch A 0)).eval x := by
  obtain ⟨hp, hr⟩ := h.start hx
  refine Eq.trans (slice_relabel (u := 0) (φ := stretch A 0) (.of_forall fun _ => bend_cons)
    ((h.metric (times_zero h.times_pos)).of_le (by decide)) (hp.reg.lower (by decide))
    hp.timely (hp.stretch_reg.lower (by decide)) (hp.stretch_opp.det (by decide))) ?_
  exact CData.pull_congr (h.init _ hr)

lemma gate_eq (L : Labels) (hx : x ∈ wideBand (δ^2)) :
    (induced (X.cons 1) (caseMid A g L).g).eval x = (slice g 1).eval x := by
  have hp := (h.covers (in_domain (right_mem_Icc.mpr zero_le_one) hx)).1
  exact slice_keep (.of_forall fun _ => bend_cons.trans (by rw [stretch_gate]))
    ((h.metric (times_one h.times_pos)).of_le (by decide)) (hp.reg.lower (by decide)) hp.timely

lemma in_zone {z} (hz : z ∈ (caseMid A g L).labels (δ^2)) : z ∈ L.zone δ := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨_, (h.start hx).2, rfl⟩

lemma seam (l : L.OK J E v δ d) {z} (hz : z ∈ (caseMid A g L).labels (δ^2)) :
    (caseMid A g L).foldData.eval z = (d.pull L.loc).eval z := by
  let M := caseMid A g L
  have hi := h.in_zone hz
  obtain ⟨u, hu, e⟩ := hz
  have o : Opp 100 M.loc M.label z := e ▸ (h.loc l hu).symm
  have eu : M.loc z = u := e ▸ (h.loc l hu).eq
  have hx : M.loc z ∈ wideBand (δ^2) := eu.symm ▸ hu
  have eq : L.loc z = stretch A 0 u := e ▸ l.left (h.start hu).2
  have ep : stretch A 0 ∘ M.loc =ᶠ[𝓝 z] L.loc := by
    have e := (h.start hu).1.stretch_opp.right
    rw [← eq] at e
    exact e.comp_tendsto (l.loc_reg _ hi).continuousAt
  have hp := (h.start hx).1
  change (induced (X.cons 0 ∘ M.loc) (pullMetric (bend A) g)).eval z = _
  rw [slice_pre ((h.temp hp (times_zero h.times_pos)).of_le (by decide))
    (o.reg.lower (by decide)) (o.det (by decide)),
    CData.pull_congr (h.slice_eq hx),
    ← CData.pull_comp d (o.reg.diff (by decide)) (hp.stretch_reg.diff (by decide))]
  simp only [CData.eval, CData.pull, pullMetric, ep.self_of_nhds, jac_congr ep]

lemma pack (l : L.OK J E v δ d) (f : GoesFar (δ^2) g) :
    ∃ P : Pieces, P.early = E ∧ P.Sound J ∧ P.FitsInitial v.data := by
  obtain ⟨F, ok, e⟩ := f
  let M := caseMid A g L
  have face : E.face = M.label '' preBand := by
    rw [l.face]
    change _ = (L.label ∘ stretch A 0) '' _
    rw [image_comp, stretch_pre]
  have sub : E.face ⊆ M.labels (δ^2) := by
    rw [face]
    exact image_mono (pre_wide h.sq_pos)
  refine ⟨⟨δ^2, E, M, F⟩, rfl,
    ⟨l.early, h.ok l, ok, face, ?_,
      fun z hz hw => (l.fold z hz hw).trans (h.seam l (sub hz)).symm,
      fun x hx => (h.gate_eq L hx).trans (e x hx), ?_⟩,
    l.ball, fun z hw => (l.late z hw).2.trans (h.seam l (sub (l.late z hw).1)).symm⟩
  · change ∀ z ∈ E.face, len (M.loc z) = 1 ↔ _
    intro z hz
    refine Iff.trans ?_ (l.edge z hz)
    obtain ⟨x, hx, rfl⟩ := sub hz
    obtain ⟨hp, hr⟩ := h.start hx
    have hg := hp.radius
    rw [bend_cons, rad_cons, goal_eq, rad_cons] at hg
    rw [show M.loc _ = _ from (h.loc l hx).eq,
      show L.loc (M.label x) = stretch A 0 x from l.left hr, hg]
    simp [factor, Real.exp_ne_zero, sub_eq_zero]
  · intro z hz
    obtain ⟨ha, hb⟩ := l.level z (h.in_zone hz)
    have g : (d.pull L.loc).eval =ᶠ[𝓝 z] M.foldData.eval := by
      obtain ⟨x, hx, rfl⟩ := hz
      have o := h.loc l hx
      filter_upwards [o.back.continuousAt.eventually ((wide_open _).eventually_mem
        (by rw [o.eq]; exact hx)), o.right] with y hy he
      exact (h.seam l ⟨_, hy, he⟩).symm
    exact ⟨ha.congr (data_fst g), hb.congr (data_snd g)⟩

end Pack
end pack

/-- Assemble pieces given the result of straightening and gate matching. -/
public theorem finish {B : RefBox} {β : Ten} {δ : ℋ ℝ} {d : ℋ Data} {g : ℋ Ten}
    {J : ℕ} {E : ℋ EarlySlab} {v : ℋ AFData}
    (hb : B.Valid) (hδ : Tiny δ) (hβ : Base B β)
    (hg : Sky β δ d 700 (B.a / 4) g)
    (hs : Ev (Straight (B.a / 4) g)) (hf : Ev (GoesFar (δ ^ 2) g))
    (hl : Ev (∃ L : Labels, L.OK J E v δ d)) :
    Ev (∃ P : Pieces, P.early = E ∧ P.Sound J ∧ P.FitsInitial v.data) := by
  have hb0 := hb.small.1
  have hb1 : 0 < B.a / 4 := by positivity
  have sub := unit_times hb1
  have sub' : Icc (0 : ℝ) 1 ⊆ B.time := unit_times hb0
  obtain ⟨A, hA, bar⟩ := hg.barrier hb hβ hδ hb1
  obtain ⟨K, hK, k⟩ := exists_fence hβ isCompact_Icc sub'
  have fence : Ev (∀ p, p 0 ∈ Icc (0 : ℝ) 1 → Fence (K+1) g p) := by
    apply zoom_tests isCompact_Icc
    intro D p p₀ hw hp ht ht'
    refine fence_transfer hβ sub' k hw hp ht ht' ?_ (hg.close hw hp (sub ht)).val
    evt [hg.metric, ht'] with m ht
    exact (m (zoom D p) (sub ht)).temporal

  have spare {c : ℝ} (hc : 0 < c) : Ev (Real.exp A * δ^2 < c * δ) := by
    evt [hδ.lt (div_pos hc (Real.exp_pos A)), hδ.pos] with hd hd'
    rw [sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀' (Real.exp_pos A)).mp hd) hd'

  obtain ⟨c, hc, vac⟩ := hg.vac
  evt [hδ.pos, hδ.lt (half_pos zero_lt_one), spare zero_lt_one, spare hc,
    hg.metric, hg.initial, vac, hs, bar, fence, hl, hf]
    with pos small room reserve metric init vac hs bar fence l f
  obtain ⟨_, l⟩ := l
  refine Pack.pack (C := 3*(K+1))
    ⟨hb1, hA, by positivity, pos, small, by simpa using room, reserve,
     metric _, init, vac _, hs, bar, ?_⟩ l f
  intro p ht hr
  exact (fence p ht).slow (metric p (sub ht)).temporal hr

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid
