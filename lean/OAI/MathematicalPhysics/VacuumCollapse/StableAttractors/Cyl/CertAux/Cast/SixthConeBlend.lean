module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast.SixthConeSoft
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODETransportIntegral
import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Cash averaging and final splice

The guard inequality controls the derivative along unit future velocities
*at fixed terminal time*. Thus when using the average in duration, one
picks up the difference between endpoint values. The strict contraction
of radial slopes from duration 1 to duration 2, combined with pinning on
the graph, means this difference pays quantitatively for the speed in the
certificate, even for our smoothed guard.

Main result `Criterion.cert`, applied in CertAPI.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter Topology
open AffineMap (lineMap lineMap_apply_zero lineMap_apply_one)

variable {s : Side} {k : ℕ} {A : Cast s} {L m : ℝ}
  {x : X 4} {t : ℝ} {w : Cash}

abbrev avg (w : Cash) (x : X 4) := ∫ t in (1:ℝ)..2, w (x, t)
abbrev delta (w : Cash) (x : X 4) := w (x, 1) - w (x, 2)

/-- Splice back to trial depth as its size goes from m²/2 to m². -/
def mark (A : Cast s) (w : Cash) (m : ℝ) (x : X 4) :=
  lineMap (avg w x) (A.depth x) (cut (m^2) (A.depth x)) + 0.25

lemma window (ht : t ∈ uIcc (1:ℝ) 2) : t ∈ durations := by
  simpa only [uIcc_of_le one_le_two] using ht

open intervalIntegral

namespace Buffer
variable (h : A.Buffer k L m w)
include h

/-! ## Inside the band

Average in duration. We want slope and speed directly relative to
trial depth (which will dominate our final depth on the rim side).
-/

section
variable (b : A.Band m x)
include b

/-- Integrate the guard direction via the transport formula
(v: spacetime, c: duration). -/
lemma transport :
    CAt k (avg w) x ∧ ∀ (v : X 4) (c : ℝ), ∃ t ∈ durations,
      fderiv ℝ (avg w) x v - c * delta w x = fderiv ℝ w (x, t) (v, c) := by
  have p := integrate_transport h.one (continuous_const (y := (1:ℝ)))
    (fun t ht => ((h.safe _ b).1 _ (window ht)).1)
  simp only [one_smul] at p
  refine ⟨p.1, fun v c => ?_⟩
  obtain ⟨t, ht, e⟩ := exists_eq_interval_average one_lt_two.ne (p.2 v c).1
  refine ⟨t, window (uIoo_subset_uIcc_self ht), ?_⟩
  rw [sub_eq_add_neg, ← mul_neg, delta, neg_sub, ← smul_eq_mul, (p.2 v c).2,
    e, interval_average_eq_div, show (2:ℝ) - 1 = 1 by norm_num, div_one]

lemma avg_reg : CAt k (avg w) x := (h.transport b).1

lemma avg_slope : out (avg w) x ∈ Icc (m/2) (A.slope x) := by
  obtain ⟨t, ht, e⟩ := (h.transport b).2 (radial x) 0
  rw [zero_mul, sub_zero] at e
  rw [out, e]
  exact ((h.safe _ b).1 _ ht).2.2.1

lemma avg_guard {v : X 4} (hv : UnitVel (A.g x) v) :
    delta w x - m/4 * |A.gap x| ≤ fderiv ℝ (avg w) x (-s.sign • v) := by
  obtain ⟨t, ht, e⟩ := (h.transport b).2 (-s.sign • v) 1
  rw [one_mul] at e
  rw [sub_eq_add_neg, add_comm, ← le_sub_iff_add_le, e]
  exact ((h.safe _ b).1 _ ht).2.2.2 _ hv

lemma delta_slope : DifferentiableAt ℝ (delta w) x ∧ m/2 ≤ out (delta w) x := by
  have slice (t) (ht : t ∈ durations) :=
    ((Moves.id x (radial x)).pair (.const _ _ t)).trans
      (.of_diff (((h.safe _ b).1 _ ht).1.diff h.one))
  have d := (slice _ duration₁).sub (slice _ duration₂)
  exact ⟨d.diff, (h.safe _ b).2.trans d.velocity.ge⟩

lemma traces (he : A.gap x = 0) :
    avg w x = 0 ∧ delta w x = 0 ∧ A.depth x = 0 := by
  have t (t) (ht : t ∈ durations) := ((h.safe _ b).1 _ ht).2.1 he
  exact ⟨(integral_congr fun u hu => t u (window hu)).trans (integral_zero ..),
    sub_eq_zero.mpr ((t _ duration₁).trans (t _ duration₂).symm),
    (h.signs _ (h.tube_mem b)).2.mpr he⟩

-- Radial derivative lower bounds give comparisons with gap.

lemma via_gap {u : X 4 → ℝ} {c : ℝ}
    (tr : ∀ x, A.Band m x → A.gap x = 0 → u x = 0)
    (du : ∀ x, A.Band m x → DifferentiableAt ℝ u x ∧ c ≤ out u x) :
    ∃ p, c ≤ p ∧ u x = p * A.gap x := by
  have p := h.rad_pos b
  have q := (h.hor.span (x := x) trivial).1
  have stay (r) (hr : r ∈ uIcc (A.h x) (rad x)) : A.Band m (ray x r) := by
    have n := (lt_min q p).trans_le hr.1
    rw [Band, Cast.gap, Cyl.gap, ray_rad p n, h.hor.ray_height _ n]
    exact (abs_sub_left_of_mem_uIcc hr).trans b
  obtain ⟨r, hr, e⟩ := ray_mvt q p fun r hr => (du _ (stay _ hr)).1
  rw [ray_self, tr _ (stay _ left_mem_uIcc) (h.hor.foot_gap trivial p), sub_zero] at e
  exact ⟨_, (du _ (stay _ hr)).2, e⟩

lemma avg_gap : ∃ p > (0:ℝ), avg w x = p * A.gap x := by
  obtain ⟨p, hp, eq⟩ := h.via_gap b (fun _ u e => (h.traces u e).1)
    (fun _ u => ⟨(h.avg_reg u).diff h.one, (h.avg_slope u).1⟩)
  exact ⟨p, (half_pos h.margin).trans_le hp, eq⟩

lemma loss : ∃ p, 0 ≤ p ∧ A.depth x - avg w x = p * A.gap x := by
  refine h.via_gap (u := fun x => A.depth x - avg w x) b (fun y g e => ?_) (fun y g => ?_)
  · rw [(h.traces g e).2.2, (h.traces g e).1, sub_zero]
  · have d := (h.depth_moves (h.tube_mem g) (radial y)).sub
      (.of_diff ((h.avg_reg g).diff h.one))
    exact ⟨d.diff, (sub_nonneg.mpr (h.avg_slope g).2).trans d.velocity.ge⟩

lemma avg_le (hz : 0 ≤ A.gap x) : avg w x ≤ A.depth x := by
  obtain ⟨p, hp, e⟩ := h.loss b
  exact sub_nonneg.mp ((mul_nonneg hp hz).trans e.ge)

-- The duration gain exceeds the smoothing error on the rim side.

lemma gain (hz : 0 ≤ A.gap x) : m/2 * A.gap x ≤ delta w x := by
  obtain ⟨p, hp, eq⟩ := h.via_gap b (fun _ g e => (h.traces g e).2.1)
    (fun _ g => h.delta_slope g)
  exact (mul_le_mul_of_nonneg_right hp hz).trans eq.ge

lemma avg_speed (hz : 0 ≤ A.gap x) {v : X 4} (hv : UnitVel (A.g x) v) :
    m^2/4 * A.depth x ≤ fderiv ℝ (avg w) x (-s.sign • v) := by
  have g : m * A.depth x ≤ |A.gap x| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) h.margin.le).trans
      (h.test _ (h.tube_mem b)).2.2.1
  refine le_trans ?_ (h.avg_guard b hv)
  rw [abs_of_nonneg hz] at g ⊢
  linarith only [h.gain b hz, mul_le_mul_of_nonneg_left g h.margin.le]

end

/-! ## Splice

The transition is inside the band; on the rim side it only
helps both derivative inequalities, thanks to `avg_le`.
-/

lemma mark_period : Periodic (A.mark w m) L := by
  intro x
  unfold mark avg depth
  simp_rw [h.per.cert x, show X.cons L 0 = shift L from rfl, h.loops x]

variable (hx : x ∈ tube 1)
include hx

lemma small_band (le : |A.depth x| ≤ m^2) : A.Band m x :=
  (mul_le_mul_iff_right₀ h.margin).mp
    ((h.test _ hx).2.1.trans (by rwa [← sq]))

lemma outside (nb : ¬A.Band m x) : A.mark w m =ᶠ[𝓝 x] A.f := by
  have p : m^2 < |A.depth x| := lt_of_not_ge (mt (h.small_band hx) nb)
  filter_upwards [(h.depth_reg hx).continuousAt.abs.eventually (le_mem_nhds p)] with y q
  rw [mark, cut_large (sq_pos_of_pos h.margin) q, lineMap_apply_one,
    depth, sub_add_cancel]

lemma rim (r : 0.49 ≤ rad x) : A.mark w m x = rad x :=
  (h.outside hx fun b => (h.span b).2.not_ge r).eq_of_nhds.trans (h.pin.rim x trivial hx r)

lemma mark_signs :
    (A.mark w m x < 0.25 ↔ A.gap x < 0) ∧ (A.mark w m x = 0.25 ↔ A.gap x = 0) := by
  rw [← sub_neg, ← sub_eq_zero]
  by_cases b : A.Band m x
  · obtain ⟨p, hp, e⟩ := h.avg_gap b
    obtain ⟨q, hq, g⟩ := h.loss b
    have pos : 0 < cut (m^2) (A.depth x) * q + p :=
      add_pos_of_nonneg_of_pos (mul_nonneg (cut_range ..).1 hq) hp
    rw [mark, add_sub_cancel_right, AffineMap.lineMap_apply_ring', g, e, ← mul_assoc, ← add_mul]
    exact ⟨smul_neg_iff_of_pos_left pos, mul_eq_zero_iff_left pos.ne'⟩
  · rw [(h.outside hx b).eq_of_nhds]
    exact h.signs _ hx

lemma mark_reg : CAt k (A.mark w m) x := by
  by_cases b : A.Band m x
  · have d := h.depth_reg hx
    exact (mix_reg (CAt.thenPost d (cut_reg _ _)) (h.avg_reg b) d).add contDiffAt_const
  · exact (h.reg hx).congr_of_eventuallyEq (h.outside hx b)

variable (hz : 0 ≤ A.gap x)
include hz

lemma depth_nonneg : 0 ≤ A.depth x :=
  le_of_not_gt (mt (h.signs _ hx).1.mp hz.not_gt)

lemma mark_le : A.mark w m x - 0.25 ≤ A.depth x := by
  by_cases b : A.Band m x
  · rw [mark, add_sub_cancel_right]
    exact (convex_Iic (A.depth x)).lineMap_mem (h.avg_le b hz) self_mem_Iic (cut_range ..)
  · rw [(h.outside hx b).eq_of_nhds]

/-- Derivative bound for both pieces on their respective regions
passes to the splice. -/
lemma directional (v : X 4) {c : ℝ} (hc : 0 ≤ c)
    (u : A.Band m x → c ≤ fderiv ℝ (avg w) x v)
    (a : m^2/2 ≤ A.depth x → c ≤ fderiv ℝ A.f x v) :
    c ≤ fderiv ℝ (A.mark w m) x v := by
  have p := sq_pos_of_pos h.margin
  have d := h.depth_nonneg hx hz
  rcases lt_or_ge (A.depth x) (m^2/2) with low | high
  · -- just average active
    have lt : |A.depth x| < m^2/2 := by rwa [abs_of_nonneg d]
    have e : A.mark w m =ᶠ[𝓝 x] fun y => avg w y + 0.25 := by
      filter_upwards [(h.depth_reg hx).continuousAt.abs.eventually (ge_mem_nhds lt)] with y q
      rw [mark, cut_small p q, lineMap_apply_zero]
    rw [e.fderiv_eq, fderiv_add_const]
    exact u (h.small_band hx (lt.le.trans (half_le_self p.le)))
  by_cases b : A.Band m x
  · -- both bounds; variation of cutoff also helps
    have f := a high
    have dd := h.depth_moves hx v
    have ds := dd.deriv ((cut_reg (m^2) _).diff le_rfl).hasDerivAt
    unfold mark
    rw [fderiv_add_const, mix_diff ds.diff ((h.avg_reg b).diff h.one) dd.diff,
      dd.velocity, ds.velocity]
    exact le_add_of_le_of_nonneg (mix_lower (cut_range ..) (u b) f)
      (mul_nonneg (mul_nonneg (hc.trans f) (cut_deriv_nonneg d))
        (sub_nonneg.mpr (h.avg_le b hz)))
  · -- just trial active
    rw [(h.outside hx b).fderiv_eq]
    exact a high

lemma radial_le : m/2 ≤ out (A.mark w m) x :=
  h.directional hx hz _ (half_pos h.margin).le (fun b => (h.avg_slope b).1)
    (fun _ => (half_le_self h.margin.le).trans ((h.test x hx).1 hz))

lemma mark_speed {c : ℝ} (ha : m^2/2 ≤ A.depth x → A.Speed c x)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ min c (m^2/4))
    {v : X 4} (hv : UnitVel (A.g x) v) :
    r * (A.mark w m x - 0.25) ≤ -s.sign * fderiv ℝ (A.mark w m) x v := by
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.mp hr'
  have d := h.depth_nonneg hx hz
  refine (mul_le_mul_of_nonneg_left (h.mark_le hx hz) hr).trans ?_
  rw [← smul_eq_mul (-s.sign), ← map_smul]
  refine h.directional hx hz _ (mul_nonneg hr d)
    (fun b => (mul_le_mul_of_nonneg_right hr₂ d).trans (h.avg_speed b hz hv))
    (fun l => ?_)
  rw [map_smul]
  exact (mul_le_mul_of_nonneg_right hr₁ d).trans (ha l _ hv)

end Buffer

theorem Criterion.cert (h : A.Criterion k L m) :
    ∃ f d, Cert k s A.g univ A.h f d ∧ Periodic f L := by
  obtain ⟨w, b⟩ := h.buffer
  obtain ⟨c, p, e⟩ := h.speed
  have mp := h.margin
  have r : 0 < min (m/2) (min c (m^2/4)) := by positivity
  exact ⟨A.mark w m, _, {
    pos := r
    reg _ _ := b.mark_reg
    rim _ _ := b.rim
    lt _ _ i := (b.mark_signs i).1
    eq _ _ i := (b.mark_signs i).2
    slope _ _ i z := (min_le_left ..).trans (b.radial_le i z)
    speed _ _ i z _ t v := b.mark_speed i z (e _ i) r.le (min_le_right ..) ⟨t, v⟩
  }, b.mark_period⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast
