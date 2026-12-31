module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Delay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.HarborClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Sewing, centering and macroscopic properties

The exterior, delayed and extended to the inner chamber, is still
global in time. Here we choose its final time origin, using the comparison
fill and its identification with the laboratory. We prove:

* existence of `Center` — the event lies on the time axis by exact
  parity of the identification;
* recentering is compatible with all the macroscopic background
  requirements, including wall marking and laboratory gauge;
* to obtain those requirements, it suffices to have agreement with
  the shifted delayed exterior outside, and inner properties `Inner`
  (equation and limits) at limited core radii.

See also `Align.Map.Delay` (passing to EF convention including centering),
`TraceAPI` (unshifted fill and identification), and end-to-end assembly.

Then (section Sewing) we construct the quilt from a kit: exterior in
body coordinates, upper and middle pieces in chamber coordinates,
and lower EF piece extending through the horizon. We give the exact
identities and vacuum criterion, including compatibility of the EF delay
with formulas in the core chart.

Finally we give criteria `Native` on the quilt for the estimates going
into `Inner` and the reversed chamber comparisons alike. These are for
the actual and proxy-Kerr native core metric, not their ends. They apply
with no time restrictions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra Canvas Align Launch WGeo Wave Filter
open G (Outer)
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

abbrev Piece := V 4 → Mat 4 4

/-! ## Some scale facts -/

lemma one_bound {c : ℝ} (hc : 0 < c) : 1 ≲ c :=
  ⟨c⁻¹, inv_pos.mpr hc, .of_forall (by
    intro i; rw [abs_one, abs_of_pos hc, inv_mul_cancel₀ hc.ne'])⟩

lemma tiny_ev {x : Hy ℝ} (hx : x ≺ 1) {c : ℝ} (hc : 0 < c) : Ev (|x| ≤ c) := by
  simpa only [abs_one, mul_one] using hx.little hc

lemma tiny_rpow {x : Hy ℝ} (hx : x ≺ 1) {a : ℝ} (ha : 0 < a) : x ^ a ≺ 1 := by
  rw [← near_zero_iff]
  have h : ContinuousAt (fun y : ℝ => y ^ a) 0 :=
    continuousAt_id.rpow_const (.inr ha.le)
  simpa only [Real.zero_rpow ha.ne'] using (near_zero_iff.mpr hx).map_nhds h

section

variable [Request] [Design] [Scene]

lemma tiny_h : h ≺ 1 :=
  (Bound.of_le (.of_forall h_pos.le) (.of_forall h_lt_d.le)).trans_strict d_small

lemma tiny_M : M ≺ 1 :=
  (Bound.of_le (.of_forall M_pos.le) (.of_forall M_lt_h.le)).trans_strict tiny_h

lemma tiny_m : m ≺ 1 :=
  (Bound.of_le (.of_forall m_pos.le) (.of_forall m_lt_M.le)).trans_strict tiny_M

lemma M_anti {a b : ℝ} (h : b ≤ a) : M ^ a ≲ M ^ b :=
  Bound.of_le (.of_forall (Real.rpow_nonneg M_pos.le _))
    (.of_forall (Real.rpow_le_rpow_of_exponent_ge M_pos
      ((M_lt_h.trans h_lt_d).trans d_lt_one).le h))

end

/-! ## Recenter by translation -/

lemma translate_jet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {A : Hy ℝ} {f : Hy (E → F)} {p : Hy E} (u : Hy E)
    (hf : AllJetAt b A f (p + u)) :
    AllJetAt b A (fun q => f (q + u)) p := by
  simpa only [add_comm] using
    AllJetAt.comp_add_left u (x := p) (hf.congr_point (.of_forall (add_comm ..)))

@[expose] def move (t : ℝ) (p : V 4) := p + tx t 0

lemma sp_move (t : ℝ) (p : V 4) : sp (move t p) = sp p := by
  rw [move, sp_add, sp_tx, add_zero]

lemma smooth_move (t : ℝ) : ContDiff ℝ ∞ (move t) :=
  contDiff_id.add contDiff_const

lemma move_flip (t : ℝ) (p : V 4) : move t (Yard.flip p) = Yard.flip (move t p) := by
  rw [← tx_sp (move t (Yard.flip p)), sp_move,
    Yard.flip, sp_tx, Yard.flip, sp_move]
  rfl

lemma jacmat_move (f : V 4 → V 4) (t : ℝ) (p : V 4) :
    jacmat (f ∘ move t) p = jacmat f (move t p) := by
  simp only [jacmat, pd, Function.comp_def, move, fderiv_comp_add_right]

lemma pull_move (f : V 4 → V 4) (t : ℝ) (g : Piece) (p : V 4) :
    Coord.pullback (f ∘ move t) g p = Coord.pullback f g (move t p) := by
  rw [Coord.pullback, Coord.pullback, jacmat_move]
  rfl

private lemma basic_move {t : ℝ} {g : Piece} {p : V 4} (hg : Basic 1 ∞ g (move t p)) :
    Basic 1 ∞ (shift t g) p where
  pos := hg.pos
  low := hg.low
  high := le_rfl
  mem := by rw [← sp_move t]; exact hg.mem
  near_cd := by
    filter_upwards [(smooth_move t).continuous.continuousAt.eventually hg.near_cd]
      with q hq
    exact hq.comp q (smooth_move t).contDiffAt
  near_sliced := (smooth_move t).continuous.continuousAt.eventually hg.near_sliced

@[expose] def turn (s : Twist) (t : ℝ) : Twist where
  clock u := s.clock (u + t)
  rot u := s.rot (u + t)

lemma turn_map (s : Twist) (t : ℝ) : (turn s t).map = s.map ∘ move t := by
  funext p
  rw [Twist.map, Function.comp_apply, Twist.map, sp_move]
  rfl

private lemma turn_aligned {s : Twist} {g g' : Piece} (hs : s.Aligned g) (t : ℝ)
    (hg : ∀ p, rad (sp p) = π / 2 → g' =ᶠ[𝓝 p] shift t g) :
    (turn s t).Aligned g' where
  smooth_clock := hs.smooth_clock.comp (contDiff_id.add contDiff_const)
  smooth_rot := hs.smooth_rot.comp (contDiff_id.add contDiff_const)
  bijective := hs.bijective.comp (Equiv.addRight t).bijective
  pos u := by
    simp only [turn, deriv, fderiv_comp_add_right]
    exact hs.pos _
  ortho _ := hs.ortho _
  match_jet p hp := by
    rw [turn_map]
    let f := g - Coord.pullback s.map emptyMetric
    have he : g' - Coord.pullback (s.map ∘ move t) emptyMetric
        =ᶠ[𝓝 p] fun q => f (q + tx t 0) := by
      filter_upwards [hg p hp] with q hq
      rw [Pi.sub_apply, hq, pull_move]
      rfl
    rw [jnorm_congr he, jnorm_comp_add_right]
    exact hs.match_jet (move t p) (by rw [sp_move]; exact hp)

private def pan (b : Gauge) (t : ℝ) : Gauge :=
  ⟨b.map ∘ move t, b.scale ∘ move t⟩

private lemma pan_act (b : Gauge) (t : ℝ) (g : Piece) :
    (pan b t).act g = shift t (b.act g) := by
  funext p
  simp only [Gauge.act, pan, pull_move]
  rfl

private lemma pan_good {b : Gauge} {t : ℝ} {p : V 4} (hb : b.Good (move t p)) :
    (pan b t).Good p where
  source := by rw [← sp_move t]; exact hb.source
  target := hb.target
  near_map := by
    filter_upwards [(smooth_move t).continuous.continuousAt.eventually hb.near_map]
      with q hq
    exact hq.comp q (smooth_move t).contDiffAt
  near_scale := by
    filter_upwards [(smooth_move t).continuous.continuousAt.eventually hb.near_scale]
      with q hq
    exact hq.comp q (smooth_move t).contDiffAt
  det := by simpa only [pan, jacmat_move] using hb.det
  pos := hb.pos
  factor_eq := by
    have e : factor 1 p = factor 1 (move t p) := by rw [factor, factor, sp_move]
    exact e.trans hb.factor_eq

lemma near_axis {p : Hy (V 4)} {L : ℝ}
    (hl : Ev (L ≤ rad (sp p))) (hu : rad (sp p) ≲ 1) :
    ∃ z : V 4, L ≤ rad (sp z) ∧ Near (𝓝 z) (move (-p 0) p) := by
  obtain ⟨B, hB⟩ := bound_one_iff.mp hu
  have hx : Ev (move (-p 0) p ∈ Metric.closedBall 0 B) := by
    filter_upwards [hB] with _ hb
    rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp (move _ _), sp_move,
      move, Pi.add_apply, tx_zero, add_neg_cancel, norm_tx, norm_zero,
      sup_eq_right.mpr (norm_nonneg _)]
    exact (norm_le_rad _).trans (le_of_abs_le hb)
  obtain ⟨z, -, hz⟩ := near_of_isCompact (isCompact_closedBall ..) hx
  refine ⟨z, ?_, hz⟩
  exact (Near.const _).le (hz.map_nhds ((continuous_rad.comp continuous_sp).continuousAt))
    (by simpa only [Function.comp_apply, sp_move] using hl)

/-! ## Choosing the event time -/

section Frame

variable [Request] [Design] [Scene]

structure Center [Trace] [Yard] (e : Hy ℝ) : Prop where
  size : e ≲ M ^ (0.43 : ℝ)
  event : Ev (Trace.b.map (tx e 0) = tx labLaunch 0)

theorem center_exists [Gauge.API] [Outer] [Puffer] [Trace] [Yard]
    [TraceAPI] [LabLaunchAPI] : ∃ e : Hy ℝ, Center e := by
  have hb := TraceAPI.b_small
  obtain ⟨i, hi, inv⟩ := Gauge.API.small_inverse (K := 0.1) hb
    (by filter_upwards; norm_num)
    (Budget.strict_base.mpr ((Budget.strict_base.mp hb.tiny).trans_bound (one_bound (by norm_num))))
  have ht := LabLaunchAPI.small
  have hq : Ev (tx labLaunch 0 ∈ Canvas.tube 0.1) := by
    have ht' := ht.trans (tiny_rpow tiny_M (by norm_num))
    filter_upwards [tiny_ev ht' (show (0 : ℝ) < 0.1 by norm_num)] with _ ht
    exact ⟨by rw [sp_tx, rad_zero]; positivity, ht⟩
  let p : Hy (V 4) := i.map (tx labLaunch 0)
  have d : p 0 - labLaunch ≲ M ^ (0.435 : ℝ) := by
    exact (abs_same _).2.trans (Budget.bound_base.mp ((hi.map hq).apply 0).val)
  have s := (d.trans (M_anti (show (0.43 : ℝ) ≤ 0.435 by norm_num))).add
    (ht.bound.trans (M_anti (by norm_num)))
  refine ⟨p 0, by simpa only [sub_add_cancel] using s, ?_⟩
  filter_upwards [inv, Gauge.API.small_injOn hb, hq, TraceAPI.b_flip] with _ inv inj hq flip
  have ep : Trace.b.map p = tx labLaunch 0 := (inv.right _ hq).1.self_of_nhds
  have hp : p ∈ Canvas.tube 0.65 := inv.mapsTo hq
  have hf : Yard.flip p ∈ Canvas.tube 0.65 :=
    ⟨by rw [Yard.flip, sp_tx, rad_neg]; exact hp.1, hp.2⟩
  have ef := inj hf hp (by rw [(flip p hp).1, ep, Yard.flip, tx_zero, sp_tx, neg_zero])
  have z : sp p = 0 := by simpa only [Yard.flip, sp_tx, neg_eq_self] using congrArg sp ef
  rw [show tx (p 0) 0 = p from z ▸ tx_sp p, ep]

namespace Center

variable [Trace] [Yard] {e : Hy ℝ} (he : Center e)
include he

lemma tiny : e ≺ 1 :=
  he.size.trans_strict (tiny_rpow tiny_M (by norm_num))

private lemma plus : Ev (∀ t : ℝ, |t| ≤ 0.5 → |t + e| ≤ 0.65) := by
  filter_upwards [tiny_ev he.tiny (show (0 : ℝ) < 0.1 by norm_num)] with _ he
  exact fun t ht => (abs_add_le _ _).trans ((add_le_add ht he).trans (by norm_num))

private lemma moves {L : ℝ} (hL : L ≤ 0.5) :
    Ev (Set.MapsTo (move e) (Canvas.tube L) (Canvas.tube 0.65)) := by
  filter_upwards [he.plus] with _ he
  exact fun p hp => ⟨by rw [sp_move]; exact hp.1, he _ (hp.2.trans hL)⟩

private lemma moves_mem {L : ℝ} {p : Hy (V 4)} (hL : L ≤ 0.5) (hp : Ev (p ∈ Canvas.tube L)) :
    Ev (move e p ∈ Canvas.tube 0.65) := by
  filter_upwards [he.moves hL, hp] with _ he hp using he hp

end Center

/-! ## The centered frame and the laboratory bridge -/

@[expose, instance_reducible]
def frame [Outer] [Trace] (δ ρ : ℝ) (g : Hy Piece) (e : Hy ℝ) : Portraits where
  δ := δ
  ρ := ρ
  portrait := ⟨g, shift e Trace.fill, Outer.mass⟩
  twist := turn Outer.twist e

theorem bridge [Outer] [Puffer] [Trace] [Yard] [TraceAPI] {e : Hy ℝ}
    (he : Center e) (δ ρ : ℝ) (g : Hy Piece) :
    letI := frame δ ρ g e; PortraitBridgeAPI := by
  let := frame δ ρ g e
  have L : (0.4 : ℝ) ≤ 0.5 := by norm_num
  constructor
  refine ⟨pan Trace.b e, ?_⟩
  constructor
  · filter_upwards [TraceAPI.fill_flip, he.moves L] with _ hf hm
    intro p hp
    change pull (Trace.fill (move e (Yard.flip p))) _ = _
    rw [move_flip, hf _ (hm hp)]
    rfl
  · have hb := TraceAPI.b_small
    have hM := Budget.bound_base.mpr (M_anti (show (0.42 : ℝ) ≤ 0.435 by norm_num))
    refine ⟨Budget.strict_base.mpr (tiny_rpow tiny_M (by norm_num)), ?_, ?_, ?_⟩
    · filter_upwards [hb.good, he.moves L] with _ hb hm using fun p hp => pan_good (hb _ (hm hp))
    · intro p hp
      have h1 := translate_jet (tx e 0) ((hb.map (he.moves_mem L hp)).mono hM)
      have v : ‖(tx e 0 : V 4)‖ ≲ M ^ (0.42 : ℝ) := by
        simpa [norm_tx] using (he.size.abs.trans (M_anti (by norm_num)))
      apply (h1.add (.const (Budget.bound_base.mpr v))).congr
      filter_upwards
      intro i
      filter_upwards with q
      rw [Pi.sub_apply, id_eq, Pi.sub_apply, id_eq, ← sub_sub, sub_add_cancel]
      rfl
    · intro p hp
      exact translate_jet (tx e 0) ((hb.scale (he.moves_mem L hp)).mono hM)
  · filter_upwards [TraceAPI.b_flip, he.moves L] with _ hf hm
    intro p hp
    simpa only [pan, Function.comp_apply, move_flip] using hf _ (hm hp)
  · intro p hp
    simp only [pan_act]
    exact translate_jet (tx e 0) (TraceAPI.b_diff (he.moves_mem L hp))
  · filter_upwards [TraceAPI.b_mark, he.moves L] with _ hf hm
    intro p hp r
    change _ ∧ _ = (turn Outer.twist e).mark p
    rw [Twist.mark, turn_map]
    exact hf (move e p) (by rw [sp_move]; exact r) (hm hp).2
  · simpa only [pan, Function.comp_apply, move, zero_add] using he.event

/-! ## The inner limit input

All-time equation through limited core radii; we leave explicit slack at
the lower end, by also asking the vacuum condition slightly below it. -/

structure Inner (δ : ℝ) (g : Hy Piece) : Prop where
  delta : δ ∈ Set.Ioc 0 0.01
  vacuum {p : Hy (V 4)} :
    Ev (2 - 4 * δ ≤ rad (sp p)) → rad (sp p) ≲ 1 →
    Ev (Seed.Chamber.Vacuum (-3 * m ^ 2) (corePhysical g) p)
  ring_limit {p : Hy (V 4)} : Ev (2.6 ≤ rad (sp p) ∧ rad (sp p) ≤ 3.4) →
    ‖corePhysical g p - schw p‖ ≺ 1
  ring_bounded : Ev (∃ B : ℝ, ∀ p : V 4, 2.6 ≤ rad (sp p) → rad (sp p) ≤ 3.4 →
    jnorm 1 (corePhysical g) p ≤ B)
  core_limit {p : Hy (V 4)} :
    Ev (2 - 4 * δ ≤ rad (sp p)) → rad (sp p) ≲ 1 → 1 ≲ rad (sp p) - 3 →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (corePhysical g - schw) p

namespace Inner

variable {δ : ℝ} {g : Hy Piece} (H : Inner δ g)
include H

lemma close {p : Hy (V 4)} (hp : Ev (2 - 4 * δ ≤ rad (sp p))) (hr : rad (sp p) ≲ 1) :
    ‖corePhysical g p - schw p‖ ≺ 1 := by
  by_cases h : 1 ≲ rad (sp p) - 3
  · obtain ⟨_, ht, hj⟩ := H.core_limit hp hr h
    exact (Budget.bound_base.mp hj.val).trans_strict ht
  · apply H.ring_limit
    filter_upwards [tiny_ev (show rad (sp p) - 3 ≺ 1 from h) (show (0 : ℝ) < 0.1 by norm_num)]
      with _ hr
    constructor <;> linarith only [(abs_le.mp hr).1, (abs_le.mp hr).2]

lemma sliced [EndAPI] {p : Hy (V 4)}
    (hp : Ev (2 - 4 * δ ≤ rad (sp p))) (hr : rad (sp p) ≲ 1) :
    Ev (Sliced (corePhysical g p)) := by
  obtain ⟨z, hz', hz⟩ := near_axis hp hr
  have hrz : 0 < rad (sp z) := by linarith only [H.delta.2, hz']
  have hs : Near (𝓝 (schw z)) (schw p) := by
    apply (hz.map_nhds (EndAPI.smooth_schw hrz).continuousAt).congr
    filter_upwards
    intro i
    simp only [schw, sp_move]
  have hd : Near (𝓝 0) (corePhysical g p - schw p) :=
    near_nhds_iff.mpr (by simpa only [dist_zero_right] using H.close hp hr)
  have hg : Near (𝓝 (schw z)) (corePhysical g p) := by
    simpa only [Near, zero_add, sub_add_cancel] using hd.tendsto.add hs.tendsto
  filter_upwards [hg.ev (EndAPI.sliced_schw hrz).eventually_symm, H.vacuum hp hr] with _ hs hv
  exact hs hv.lorentz.isSymm

lemma core_solution [Canvas.API] [EndAPI] {p : Hy (V 4)}
    (hp : Ev (2 - 2 * δ ≤ rad (sp p))) (hr : rad (sp p) ≲ 1) :
    Ev (Solution m ∞ (dilate m g) p) := by
  obtain ⟨B, hB⟩ := bound_one_iff.mp hr
  -- On an open core belt: vacuum and slicing everywhere.
  have hall : Ev (∀ q, 2 - 4 * δ < rad (sp q) → rad (sp q) < B + 1 →
      Seed.Chamber.Vacuum (-3 * m ^ 2) (corePhysical g) q ∧ Sliced (corePhysical g q)) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hl => ev_imp.mpr fun hu => ?_
    have hh := hl.mono le_of_lt
    have h' := (Bound.of_le (.of_forall (rad_nonneg _)) (hu.mono le_of_lt)).trans (.const _)
    exact (H.vacuum hh h').and (H.sliced hh h')
  have hi : m * rad (sp p) ≺ 1 := by
    simpa only [mul_one] using tiny_m.mul_bound hr (.of_forall one_ne_zero)
  filter_upwards [hp, hB, hall, tiny_ev hi (show (0 : ℝ) < 0.5 by norm_num)] with _ hp hb hall hi
  have mem : m * rad (sp p) < π / 2 :=
    (le_of_abs_le hi).trans_lt (by linarith only [Real.two_le_pi])
  have hu : rad (sp p) < B + 1 := lt_add_of_le_of_pos (le_of_abs_le hb) one_pos
  have hl : 2 - 4 * δ < rad (sp p) := by linarith only [H.delta.1, hp]
  have hn : ContinuousAt (fun q => rad (sp q)) p := (continuous_rad.comp continuous_sp).continuousAt
  have near := hn.eventually (Ioo_mem_nhds hl hu)
  have hc : Valid m ∞ (coat m (corePhysical g)) p :=
    Canvas.API.valid_coat m_pos (WithTop.coe_le_coe.mpr le_top) le_rfl mem
      (near.mono fun q hq => (hall q hq.1 hq.2).1.cd)
      (near.mono fun q hq => (hall q hq.1 hq.2).2) (hall p hl hu).1.ricci
  apply Canvas.API.solution_congr hc.toSolution
  filter_upwards [(continuousAt_const.mul hn).eventually (gt_mem_nhds mem)] with _ hq
  exact coat_phys m_pos hq

lemma solution [Canvas.API] [EndAPI] {p : Hy (V 4)}
    (hp : Ev (m * (2 - 2 * δ) ≤ rad (sp p))) (hr : rad (sp p) ≲ m) :
    Ev (Solution 1 ∞ g p) := by
  let q : Hy (V 4) := m⁻¹ • p
  have er : Ev (rad (sp q) = m⁻¹ * rad (sp p)) := by
    filter_upwards with _
    simp only [q, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr m_pos)]
  have l : Ev (2 - 2 * δ ≤ rad (sp q)) := by
    filter_upwards [hp, er] with _ hp er using er.symm ▸ (le_inv_mul_iff₀ m_pos).mpr hp
  have u : rad (sp q) ≲ 1 := calc
    _ ≲ m⁻¹ * rad (sp p) := .of_ev_eq er
    _ ≲ m⁻¹ * m := Bound.rfl.mul hr
    _ ≲ 1 := .of_ev_eq (.of_forall (inv_mul_cancel₀ m_pos.ne'))
  filter_upwards [H.core_solution l u] with _ hs
  simpa only [dilate_dilate, mul_inv_cancel₀ m_pos.ne', inv_mul_cancel₀ m_pos.ne', dilate_one]
    using Canvas.API.solution_dilate (inv_pos.mpr m_pos) hs

lemma world [Canvas.API] [EndAPI] (F : Map.Delay.FarWorld g) : World δ g where
  solution := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    by_cases hr : rad (sp p) ≲ m
    · exact H.solution (hp.mono fun h => h.1) hr
    · exact F.solution hr (hp.mono fun h => h.2)
  ring_limit hp := H.ring_limit hp
  ring_bounded := H.ring_bounded
  core_limit hp := H.core_limit (hp.mono (le_trans (by linarith only [H.delta.1])))
  ann_limit hp := F.ann_limit hp
  macro_limit hp := F.macro_limit hp

end Inner

/-! ## Macroscopic output -/

variable [Outer]

/-- Final metric agrees as a germ with the shifted, delayed exterior,
at every unlimited core radius. -/
@[expose] def Reach (g : Hy Piece) (e : Hy ℝ) : Prop :=
  ∀ p : Hy (V 4), m ≺ rad (sp p) → Ev (rad (sp p) ≤ π / 2) →
    Ev (g =ᶠ[𝓝 p] shift e (Map.Delay.after Outer.mass (rev Outer.g)))

variable {g : Hy Piece} {e : Hy ℝ}

lemma aligned [BlendAPI] [Gauge.API] (R : Reach g e)
    (ha : Ev (Outer.twist.Aligned (rev Outer.g))) :
    Ev ((turn Outer.twist e).Aligned g) := by
  have wall : Ev (∀ p, rad (sp p) = π / 2 →
      g =ᶠ[𝓝 p] shift e (Map.Delay.after Outer.mass (rev Outer.g))) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have h : 1 ≲ rad (sp p) := (one_bound Real.pi_div_two_pos).trans (.of_ev_eq (hp.mono Eq.symm))
    exact R p (tiny_m.trans_bound h) (hp.mono le_of_eq)
  filter_upwards [ha, wall] with _ ha hw
  apply turn_aligned ha
  intro p hp
  have hr : 0.6 < rad (sp (move e p)) := by
    rw [sp_move, hp]
    linarith only [Real.two_le_pi]
  exact (hw p hp).trans ((smooth_move e).continuous.continuousAt.eventually
    (Map.Delay.after_far hr _ _))

variable [Trace] [Yard]

lemma twist_close (he : Center e)
    (h : ∀ x : Hy ℝ, Ev (|x| ≤ 0.65) →
      AllJetAt .base (M ^ (0.435 : ℝ)) (Outer.twist.clock - id) x ∧
      AllJetAt .base (M ^ (0.435 : ℝ)) (fun y => Outer.twist.rot y - 1) x)
    {x : Hy ℝ} (hx : Ev (|x| ≤ 0.5)) :
    AllJetAt .base (M ^ (0.43 : ℝ)) ((turn Outer.twist e).clock - id) x ∧
    AllJetAt .base (M ^ (0.43 : ℝ)) (fun y => (turn Outer.twist e).rot y - 1) x := by
  obtain ⟨hc, hr⟩ := h (x + e) (by filter_upwards [hx, he.plus] with _ hx he using he _ hx)
  have hm := Budget.bound_base.mpr (M_anti (show (0.43 : ℝ) ≤ 0.435 by norm_num))
  refine ⟨?_, translate_jet e (hr.mono hm)⟩
  apply ((translate_jet e (hc.mono hm)).add (.const (Budget.bound_base.mpr he.size.abs))).congr
  filter_upwards with _
  filter_upwards with t
  rw [Pi.sub_apply, Pi.sub_apply, id_eq, id_eq, ← sub_sub, sub_add_cancel]
  rfl

lemma model [Puffer] [TraceAPI] [Canvas.API] [EndAPI] [Map.Delay.API]
    {δ : ℝ} (H : Inner δ g) (R : Reach g e) (he : Center e)
    (D : Map.Delay.Input (rev Outer.g) Trace.fill Outer.mass) :
    Backdrop.IsModel δ 0.43 ⟨g, shift e Trace.fill, Outer.mass⟩ := by
  have F := Map.Delay.API.transfer D he.tiny R
  refine {
    δ_pos := H.delta.1
    δ_le := H.delta.2
    world := H.world F.toFarWorld
    mass := D.mass
    fill_basic := ?_
    fill_close := ?_
    fill_center := ?_
    residual := ?_
    leading hp := F.leading hp
    far hp := F.far hp
  }
  · filter_upwards [he.moves le_rfl, TraceAPI.fill_basic] with _ he h
    exact fun p hp => basic_move (h _ (he hp))
  · intro p hp
    have h := (TraceAPI.fill_close (he.moves_mem le_rfl hp)).mono
      (Budget.bound_base.mpr (M_anti (show (0.43 : ℝ) ≤ 0.435 by norm_num)))
    apply (translate_jet (tx e 0) h).congr
    filter_upwards with _
    filter_upwards with q
    exact congrArg (_ - ·) (congrFun (shift_emptyMetric e).symm q)
  · simpa only [shift, zero_add] using TraceAPI.fill_center (tiny_ev he.tiny (by norm_num))
  · intro p hp
    have h : Ev (|move e p 0| ≤ 0.65 ∧ rad (sp (move e p)) ≤ 0.225) := by
      filter_upwards [he.plus, hp] with _ he hp
      rw [sp_move]
      exact ⟨he _ (hp.1.trans (by norm_num)), hp.2.trans (by norm_num)⟩
    apply (translate_jet (tx e 0) (TraceAPI.residual h)).congr
    filter_upwards with _
    filter_upwards with q
    simp only [phys_shift]
    exact congrArg (· + _) (Coord.ricci_comp_add_right ..)

end Frame

/-! ## Sewing -/

open Seed.Chamber (Vacuum)
open Ax

lemma srad_smul {t : ℝ} (ht : 0 < t) (p : V 4) : srad (t • p) = t * srad p := by
  rw [srad, sp_smul, rad_smul, abs_of_pos ht]

lemma srad_move (t : ℝ) (p : V 4) : srad (move t p) = srad p := by
  rw [srad, sp_move]

lemma shiftT_eq_move (t : ℝ) : Ax.shiftT t = move t := by
  funext p
  rw [Ax.shiftT, ← tx_sp (move t p), sp_move]
  rfl

lemma vacuum_congr {L : ℝ} {g g' : Piece} {p : V 4} (h : Vacuum L g p)
    (he : g' =ᶠ[𝓝 p] g) : Vacuum L g' p where
  cd := h.cd.congr_of_eventuallyEq he
  lorentz := by rw [he.self_of_nhds]; exact h.lorentz
  ricci := by rw [Coord.ricci_congr he, h.ricci, he.self_of_nhds]

lemma vacuum_shift {L t : ℝ} {g : Piece} {p : V 4} (h : Vacuum L g (move t p)) :
    Vacuum L (shift t g) p where
  cd := h.cd.comp p (smooth_move t).contDiffAt
  lorentz := h.lorentz
  ricci := (Coord.ricci_comp_add_right ..).trans h.ricci

lemma vacuum_pull [CurvatureAPI] {L : ℝ} {g : Piece} {p : V 4} {f : V 4 → V 4}
    (hf : ContDiffAt ℝ ∞ f p) (hdet : (jacmat f p).det ≠ 0)
    (hg : ∀ᶠ q in 𝓝 (f p), Vacuum L g q) : Vacuum L (Coord.pullback f g) p where
  cd := Coord.contDiffAt_pullback hg.self_of_nhds.cd (by simpa using hf)
  lorentz := hg.self_of_nhds.lorentz.pull hdet
  ricci := by
    have hm : Coord.IsMetricAt 2 g (f p) :=
      ⟨hg.self_of_nhds.cd.of_le (WithTop.coe_le_coe.mpr le_top),
        hg.mono fun _ h => h.lorentz.isSymm, hg.self_of_nhds.lorentz.det_ne⟩
    rw [hm.ricci_pullback (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hdet,
      Coord.pullback, hg.self_of_nhds.ricci, smul_pull]
    rfl

section Delay

variable [Request] [Design] [Moment]

lemma core_shift (g : Piece) (e : ℝ) :
    corePhysical (shift e g) = shift (e / m) (corePhysical g) := by
  have eq : dilate m (shift e g) = shift (e / m) (dilate m g) := by
    funext p
    simp only [dilate, shift, smul_add, ← tx_smul, smul_zero, mul_div_cancel₀ _ m_pos.ne']
  rw [corePhysical, eq, phys_shift]
  rfl

open Align.Map.Delay

private def expand (f : V 4 → V 4) (p : V 4) := m • f (m⁻¹ • p)

private lemma expand_deriv {f : V 4 → V 4} {p : V 4} (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (expand f) (fderiv ℝ f p) (m • p) := by
  have d : HasFDerivAt f (fderiv ℝ f p) (m⁻¹ • (m • p)) := by
    rw [inv_smul_smul₀ m_pos.ne']
    exact hf.hasFDerivAt
  have e : m • ((fderiv ℝ f p).comp (m⁻¹ • ContinuousLinearMap.id ℝ (V 4))) =
      fderiv ℝ f p := by
    ext v : 1
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_inv_smul₀ m_pos.ne']
  rw [← e]
  exact (d.comp _ ((hasFDerivAt_id _).const_smul m⁻¹)).const_smul m

private lemma expand_jac {f : V 4 → V 4} {p : V 4} (hf : DifferentiableAt ℝ f p) :
    jacmat (expand f) (m • p) = jacmat f p := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, jacmat_mulVec, (expand_deriv hf).fderiv]

private lemma delay_eq [BlendAPI] (f : HarborClock) {p : V 4} (h : srad p ≤ 0.3) :
    delay f.mass p = (timeFlip ∘ expand f.past) p := by
  rw [delay, cut_one h, one_mul, Function.comp_apply, expand, HarborClock.past,
    timeFlip_smul, timeFlip_tx, ← tx_smul, srad_smul (inv_pos.mpr m_pos),
    sp_smul, smul_inv_smul₀ m_pos.ne', Pi.smul_apply, neg_sub', neg_neg, sub_neg_eq_add,
    mul_add, smul_eq_mul, mul_inv_cancel_left₀ m_pos.ne', ← div_eq_inv_mul]
  rfl

lemma core_delay [Canvas.API] [BlendAPI] {p : V 4} {f : HarborClock}
    (hm : 2 * f.mass < srad p) (hp : 0 < srad p) (hu : m * srad p < 0.3) (g : Piece) :
    corePhysical (after f.mass (rev g)) p = Coord.pullback f.past (corePhysical g) p := by
  have he : delay f.mass =ᶠ[𝓝 (m • p)] timeFlip ∘ expand f.past := by
    rw [← srad_smul m_pos] at hu
    filter_upwards [continuous_srad.continuousAt.eventually (gt_mem_nhds hu)]
      with _ h using delay_eq f h.le
  have dr := (f.past_cd hm hp).differentiableAt (by simp)
  have flip : Coord.pullback timeFlip (rev g) = g := by
    funext q
    rw [Coord.pullback, Canvas.API.jacmat_timeFlip]
    exact congrFun (rev_rev g) q
  rw [corePhysical, phys, dilate, after, (Coord.pullback_congr he _).self_of_nhds,
    Coord.pullback_comp (Canvas.API.smooth_timeFlip.differentiable (by simp) _)
      (expand_deriv dr).differentiableAt,
    flip]
  have factor_past : factor m (f.past p) = factor m p :=
    congrArg (fun r => Real.cos (m * r)) (f.srad_past p)
  rw [Coord.pullback, expand_jac dr, expand, inv_smul_smul₀ m_pos.ne',
    Coord.pullback, corePhysical, phys, dilate, smul_pull, factor_past]

end Delay

/-- Four sectors, from the horizon to the boundary. -/
structure Kit where
  clock : HarborClock
  wick : Piece
  cask : Piece
  shed : Piece
  outer : Piece

namespace Kit

variable [Request] [Design] [Moment] (k : Kit)

@[expose] def inner (p : V 4) : Mat 4 4 :=
  if srad p ≤ 2.72 then k.wick p
  else if srad p ≤ 3.23 then Coord.pullback k.clock.cap k.cask p
  else Coord.pullback k.clock.cap k.shed p

/-- Uncentered quilt. -/
@[expose] def quilt (p : V 4) : Mat 4 4 :=
  if srad (m⁻¹ • p) ≤ 4.33 then coat m k.inner (m⁻¹ • p)
  else Map.Delay.after k.clock.mass (Canvas.rev k.outer) p

@[expose] def core := corePhysical k.quilt

structure Joined : Prop where
  small : m * 4.4 < 0.3
  ratio : k.clock.a ≠ 0
  mass : k.clock.mass ≤ 1.1
  bottom : ∀ p, srad p ∈ Set.Icc 2.69 2.75 →
    k.wick p = Coord.pullback k.clock.cap k.cask p
  mid : ∀ p, srad p ∈ Set.Icc 3.2 3.26 → k.cask p = k.shed p
  top : ∀ p, srad p ∈ Set.Icc 4.32 4.35 →
    Coord.pullback k.clock.screw k.shed p = corePhysical k.outer p

namespace Joined

variable {k} (J : k.Joined) {p : V 4}
include J

private lemma clockP (hl : 2.69 < srad p) :
    2 * k.clock.mass < srad p ∧ 0 < srad p := by
  constructor <;> linarith only [hl, J.mass]

private lemma small' (hu : srad p ≤ 4.35) : m * srad p < 0.3 :=
  (mul_le_mul_of_nonneg_left (hu.trans (show (4.35 : ℝ) ≤ 4.4 by norm_num)) m_pos.le).trans_lt
    J.small

private lemma interior (hp : srad p ≤ 4.33) : k.core p = k.inner p := by
  have hr := J.small' (hp.trans (by norm_num))
  rw [core, corePhysical, phys, dilate, quilt, inv_smul_smul₀ m_pos.ne', ite_eq_left hp]
  exact phys_coat m_pos (hr.trans (by linarith only [Real.two_le_pi]))

lemma on_wick (hp : srad p < 2.75) : k.core =ᶠ[𝓝 p] k.wick := by
  filter_upwards [continuous_srad.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  rw [J.interior (hq.le.trans (by norm_num)), inner]
  split
  · rfl
  · rename_i hlo
    rw [ite_eq_left (hq.le.trans (by norm_num)),
      J.bottom _ ⟨le_trans (by norm_num) (not_le.mp hlo).le, hq.le⟩]

private lemma mid_cap (hp : srad p ∈ Set.Icc 3.2 3.26) :
    Coord.pullback k.clock.cap k.cask p = Coord.pullback k.clock.cap k.shed p := by
  rw [Coord.pullback, Coord.pullback, J.mid _ (by rwa [HarborClock.srad_cap])]

lemma on_cask (hl : 2.69 < srad p) (hu : srad p < 3.26) :
    k.core =ᶠ[𝓝 p] Coord.pullback k.clock.cap k.cask := by
  filter_upwards [continuous_srad.continuousAt.eventually (Ioo_mem_nhds hl hu)] with q hq
  rw [J.interior (hq.2.le.trans (by norm_num)), inner]
  split
  · rename_i hlo
    exact J.bottom _ ⟨hq.1.le, hlo.trans (by norm_num)⟩
  split
  · rfl
  · rename_i hlo
    exact (J.mid_cap ⟨le_trans (by norm_num) (not_le.mp hlo).le, hq.2.le⟩).symm

private lemma interior_shed (hl : 3.2 < srad p) (hu : srad p ≤ 4.33) :
    k.core p = Coord.pullback k.clock.cap k.shed p := by
  rw [J.interior hu, inner, ite_eq_right (not_le.mpr ((show 2.72 ≤ (3.2 : ℝ) by norm_num).trans_lt hl))]
  split
  · rename_i hlo
    exact J.mid_cap ⟨hl.le, hlo.trans (by norm_num)⟩
  · rfl

private lemma top_cap (hp : srad p ∈ Set.Icc 4.32 4.35) :
    Coord.pullback k.clock.cap k.shed p =
      Coord.pullback k.clock.past (corePhysical k.outer) p := by
  obtain ⟨hm, hp'⟩ := J.clockP (lt_of_lt_of_le (by norm_num) hp.1)
  rw [show k.clock.cap = k.clock.screw ∘ k.clock.past from rfl,
    Coord.pullback_comp (k.clock.screw_cd.differentiable (by simp) _)
      ((k.clock.past_cd hm hp').differentiableAt (by simp)),
    Coord.pullback, J.top _ (by rwa [HarborClock.srad_past])]
  rfl

variable [Canvas.API] [BlendAPI]

private lemma exterior (hl : 4.32 < srad p) (hu : m * srad p < 0.3) :
    k.core p = Coord.pullback k.clock.past (corePhysical k.outer) p := by
  by_cases hr : srad p ≤ 4.33
  · exact (J.interior_shed (lt_of_le_of_lt (by norm_num) hl) hr).trans
      (J.top_cap ⟨hl.le, hr.trans (by norm_num)⟩)
  · obtain ⟨hm, hp⟩ := J.clockP (lt_of_le_of_lt (by norm_num) hl)
    rw [core, corePhysical, phys, dilate, quilt, inv_smul_smul₀ m_pos.ne', ite_eq_right hr]
    exact core_delay hm hp hu _

lemma on_shed (hl : 3.2 < srad p) (hu : srad p < 4.35) :
    k.core =ᶠ[𝓝 p] Coord.pullback k.clock.cap k.shed := by
  filter_upwards [continuous_srad.continuousAt.eventually (Ioo_mem_nhds hl hu)] with q hq
  rcases le_or_gt (srad q) 4.33 with hr | hr
  · exact J.interior_shed hq.1 hr
  · have h : 4.32 < srad q := lt_of_le_of_lt (by norm_num) hr
    exact (J.exterior h (J.small' hq.2.le)).trans (J.top_cap ⟨h.le, hq.2.le⟩).symm

lemma on_outer (hl : 4.32 < srad p) (hu : m * srad p < 0.3) :
    k.core =ᶠ[𝓝 p] Coord.pullback k.clock.past (corePhysical k.outer) := by
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hl),
    (continuous_const.mul continuous_srad).continuousAt.eventually (gt_mem_nhds hu)]
    with _ hl hu using J.exterior hl hu

end Joined

/-- Vacuum sewing hypotheses, through a chart reaching radius bottom `b`.
All but the bottom endpoint have strict inequalities to allow pulling
vacuum without a separate near-symmetry hypothesis. -/
structure Active (b : ℝ) : Prop extends Joined k where
  wick : ∀ p, b ≤ srad p → srad p < 2.75 → Vacuum (-3 * m ^ 2) k.wick p
  cask : ∀ p, srad p ∈ Set.Ioo 2.69 3.26 → Vacuum (-3 * m ^ 2) k.cask p
  shed : ∀ p, srad p ∈ Set.Ioo 3.2 4.35 → Vacuum (-3 * m ^ 2) k.shed p
  outer : ∀ p, 4.32 < srad p → m * srad p < 0.3 → Vacuum (-3 * m ^ 2) (corePhysical k.outer) p

/-- Obtaining the outer hypothesis directly from Canvas equations. -/
lemma vacuum_of_solution [Canvas.API] {p : V 4} {g : Piece}
    (hu : m * srad p < 0.3) (hg : Solution 1 ∞ g (m • p)) :
    Vacuum (-3 * m ^ 2) (corePhysical g) p := by
  have h := Canvas.API.solution_dilate m_pos hg
  rw [one_mul] at h
  have hp := hu.trans (show 0.3 < π / 2 by linarith only [Real.two_le_pi])
  have hs := Canvas.API.phys_regular h.toBasic hp
  exact ⟨hs.1, hs.2.toLorentz, h.ricci hp⟩

lemma Active.vacuum [Canvas.API] [BlendAPI] [CurvatureAPI] {k} {b : ℝ}
    (A : Active k b) {p : V 4} (hl : b ≤ srad p) (hu : m * srad p < 0.3) :
    Vacuum (-3 * m ^ 2) k.core p := by
  rcases lt_or_ge (srad p) 2.75 with h | h
  · exact vacuum_congr (A.wick p hl h) (A.on_wick h)
  have h₂ : 2.69 < srad p := lt_of_lt_of_le (by norm_num) h
  obtain ⟨hm, hp⟩ := A.clockP h₂
  have d := k.clock.cap_cd hm hp
  have det := HarborClock.det_cap A.ratio hm hp
  rcases lt_or_ge (srad p) 3.26 with h | h
  · refine vacuum_congr (vacuum_pull d det ?_) (A.on_cask h₂ h)
    exact (continuous_srad.continuousAt.eventually
      (by rw [HarborClock.srad_cap]; exact Ioo_mem_nhds h₂ h)).mono A.cask
  have h₃ : 3.2 < srad p := lt_of_lt_of_le (by norm_num) h
  rcases lt_or_ge (srad p) 4.35 with h | h
  · refine vacuum_congr (vacuum_pull d det ?_) (A.on_shed h₃ h)
    exact (continuous_srad.continuousAt.eventually
      (by rw [HarborClock.srad_cap]; exact Ioo_mem_nhds h₃ h)).mono A.shed
  have h₄ : 4.32 < srad p := lt_of_lt_of_le (by norm_num) h
  refine vacuum_congr
    (vacuum_pull (k.clock.past_cd hm hp) (HarborClock.det_past hm hp) ?_) (A.on_outer h₄ hu)
  rw [← k.clock.srad_past p] at h₄ hu
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds h₄),
    (continuous_const.mul continuous_srad).continuousAt.eventually (gt_mem_nhds hu)] with q
    using A.outer q

/-- The final compact Canvas metric. -/
@[expose] def centered (e : ℝ) : Piece := shift e k.quilt

lemma core_centered (e : ℝ) :
    corePhysical (k.centered e) = shift (e / m) k.core := core_shift ..

lemma Joined.centered_cask {k} (J : Joined k) (e : ℝ) {p : V 4}
    (hl : 2.69 < srad p) (hu : srad p < 3.26) :
    corePhysical (k.centered e) p =
      Coord.pullback (k.clock.cap ∘ shiftT (e / m)) k.cask p := by
  rw [core_centered, shiftT_eq_move, pull_move]
  rw [← srad_move (e / m)] at hl hu
  exact (J.on_cask hl hu).self_of_nhds

lemma Active.centered_vacuum [Canvas.API] [BlendAPI] [CurvatureAPI] {k} {b : ℝ}
    (A : Active k b) (e : ℝ) {p : V 4} (hl : b ≤ srad p) (hu : m * srad p < 0.3) :
    Vacuum (-3 * m ^ 2) (corePhysical (k.centered e)) p := by
  rw [core_centered]
  rw [← srad_move (e / m)] at hl hu
  exact vacuum_shift (A.vacuum hl hu)

end Kit

lemma centered_reach [Request] [Design] [Scene] [Outer] {k : Hy Kit}
    (hm : Ev (k.clock.mass = Outer.mass)) (hg : Ev (k.outer = Outer.g)) (e : Hy ℝ) :
    Reach (k.centered e) e := by
  intro p hr _
  have hi : 4.33 * m ≺ rad (sp p) := (Bound.const_mul _ .rfl).trans_strict hr
  filter_upwards [hm, hg, hi.lt] with _ hm hg hi
  rw [abs_of_nonneg (rad_nonneg _)] at hi
  have h : 4.33 * m < srad p := (le_abs_self _).trans_lt hi
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds h)] with q hq
  change k.quilt (move e q) = _
  have h' : 4.33 < srad (m⁻¹ • move e q) := by
    rwa [srad_smul (inv_pos.mpr m_pos), srad_move, lt_inv_mul_iff₀ m_pos, mul_comm]
  rw [Kit.quilt, ite_eq_right h'.not_ge, hm, hg]
  rfl

/-! ## Criteria for the core estimates

We need through all orders away from the ring, but on it a coarse
bound on first derivatives and convergence without derivatives suffice
here. All limits are uniform in time. We state the criteria on the
unshifted core.

Two rates include losses inflationary with respect to the construction's
slots but subpower-scale at chamber accuracy: `fee₁` relative to h for
the Kerr-to-Schwarzschild comparison, and `fee₂` relative to h² for the
actual-to-Kerr comparison. -/

open Seed (loss poly)
open Seed.Chamber (gap KCore)

variable [Request] [Design]

@[expose] def fee₁ [Moment] : ℝ := h * d ^ (-(S 370 : ℝ))
@[expose] def fee₂ [Moment] : ℝ := h ^ 2 * d ^ (-(S 370 : ℝ))

lemma fee₂_pos [Moment] : 0 < fee₂ :=
  mul_pos (pow_pos h_pos _) (Real.rpow_pos_of_pos d_pos _)

variable [Scene]

lemma hv : Huge 0 h⁻¹ := by
  intro x hx
  obtain ⟨B, e⟩ := std_zero_iff.mp hx
  price [e]

section
variable [Sparse]

lemma fee₁_tiny : fee₁ ≺ 1 := by
  unfold fee₁
  price []

lemma fee₂_bound : fee₂ ≲ fee₁ := by
  unfold fee₂ fee₁
  price []

lemma loss_allow : loss.ok (d ^ (-(S 370 : ℝ))) := by
  refine hv.subpow_ok_iff.mpr fun ε hs hp => ?_
  obtain ⟨a, e⟩ := std_zero_iff.mp hs
  price [e, hp]

lemma fee₁_loss : fee₁ ≲[loss] h := by
  unfold fee₁
  exact Budget.Bound.rfl.mul_right (loss.bound_one.mpr loss_allow)

lemma fee₂_loss : fee₂ ≲[loss] h ^ 2 := by
  unfold fee₂
  exact Budget.Bound.rfl.mul_right (loss.bound_one.mpr loss_allow)

lemma spin_bound : holeSpin ≲ fee₁ := by
  unfold holeSpin photonWidth ridgeRatio fee₁
  price []

lemma highRoom : 1 ≺[poly] d ^ (-(S 440 : ℝ)) := by
  refine hv.strict_poly_iff.mpr fun a ha => ?_
  obtain ⟨b, e⟩ := std_zero_iff.mp ha
  price [e]

lemma m_poly : m ≺[poly] 1 := by price [highRoom]

lemma highTiny : d ^ (S 500 : ℝ) ≺[poly] 1 := by price [highRoom]

lemma below_high {x : Hy ℝ} (hx : x ≲[poly] 1) : Ev (x < d ^ (-(S 440 : ℝ))) := by
  price [hx, highRoom]

lemma macro_small {x : Hy ℝ} (hx : x ≲[poly] 1) : Ev (m * x < 0.3) := by price [hx, m_poly]

end

omit [Request] [Design] [Scene] in
lemma rad_bound (p : Hy (V 4)) : srad p ≲ ‖p‖ :=
  calc
    _ ≲ Real.sqrt (3 : ℕ) * ‖p‖ := Bound.of_le (.of_forall (rad_nonneg _)) (.of_forall
      ((rad_le _).trans (mul_le_mul_of_nonneg_left (norm_sp_le _) (Real.sqrt_nonneg _))))
    _ ≲ ‖p‖ := Bound.const_mul _ .rfl

omit [Request] [Design] [Scene] in
lemma gap_move (t : ℝ) (p : V 4) : gap (move t p) = gap p := by
  have hx : move t p 3 = p 3 := congrFun (sp_move t p) 2
  rw [gap, hx, sp_move]
  rfl

omit [Request] [Design] [Scene] in
lemma schw_move (t : ℝ) (p : V 4) : schw (move t p) = schw p := by
  simp only [schw, sp_move]

omit [Request] [Design] [Scene] in
lemma schw_jet [EndAPI] {p : Hy (V 4)} (hl : Ev (1 ≤ srad p)) (hu : srad p ≲ 1) :
    AllJetAt .base 1 schw p := by
  obtain ⟨z, hz', hz⟩ := near_axis hl hu
  apply (translate_jet (tx (-p 0) 0) (.of_near
    (EndAPI.smooth_schw (one_pos.trans_le hz')) hz)).congr
  filter_upwards with _
  filter_upwards with q
  exact (schw_move _ _).symm

structure Native (δ : ℝ) (k : Hy Kit) (Kc : Hy KCore) : Prop where
  delta : δ ∈ Set.Ioc 0 0.01
  active : Ev (k.Active (2 - 4 * δ))
  proxy {p : Hy (V 4)} : Ev (2 - 4 * δ ≤ srad p) → srad p ≲ 1 →
    AllJetAt .base fee₁ (Kc.g - schw) p
  away {p : Hy (V 4)} : Ev (2 - 4 * δ ≤ srad p) → srad p ≲ 1 → 1 ≲ gap p →
    AllJetAt .base fee₂ (k.core - Kc.g) p
  still : Ev (∀ p, 2 - 4 * δ ≤ srad p → ∀ t, Kc.g (move t p) = Kc.g p)
  ring : ∃ B : Hy ℝ, 1 ≲ B ∧ ∀ p : Hy (V 4), srad p - 3 ≺ 1 →
    ‖k.core p - schw p‖ ≺ 1 ∧ jnorm 1 k.core p ≲ B

namespace Native

variable [Sparse] {δ : ℝ} {k : Hy Kit} {Kc : Hy KCore} (N : Native δ k Kc)
include N

lemma limit {p : Hy (V 4)}
    (hl : Ev (2 - 4 * δ ≤ srad p)) (hu : srad p ≲ 1) (hd : 1 ≲ srad p - 3) :
    AllJetAt .base fee₁ (k.core - schw) p := by
  have hh : 1 ≲ gap p := calc
    _ ≲ |srad p - 3| := hd.trans (abs_same _).2
    _ ≲ gap p := .of_le (.of_forall (abs_nonneg _)) (.of_forall
        (le_add_of_nonneg_right (abs_nonneg _)))
  have h : fee₂ ≲[Budget.base] fee₁ := Budget.bound_base.mpr fee₂_bound
  apply (((N.away hl hu hh).mono h).add (N.proxy hl hu)).congr
  filter_upwards with _
  filter_upwards with q
  exact (sub_add_sub_cancel ..).symm

lemma limited (e : Hy ℝ) :
    Seed.Chamber.Limited δ Kc (corePhysical (k.centered e)) := by
  intro p hp hu hh
  let q : Hy (V 4) := move (e / m) p
  have hl : Ev (2 - 4 * δ < srad p) := by
    filter_upwards [hp] with _ hp
    exact lt_trans (by linarith only [N.delta.1]) hp.1
  have h := N.away (p := q)
    (by simpa only [q, srad_move] using hl.mono le_of_lt)
    (by simpa only [q, srad_move] using (rad_bound p).trans hu)
    (by simpa only [q, gap_move] using hh)
  apply ((translate_jet (tx (e / m) 0) (h.mono_budget (Budget.base_le loss))).mono fee₂_loss).congr
  filter_upwards [hl, N.still] with _ hl hs
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hl)] with z hz
  rw [Pi.sub_apply, Kit.core_centered, ← hs z hz.le (e / m)]
  rfl

lemma rough [EndAPI] : ∃ B : Hy ℝ, 1 ≲ B ∧ ∀ p : Hy (V 4), Ev (srad p ∈ Set.Icc 2.6 3.4) →
    ‖k.core p - schw p‖ ≺ 1 ∧ jnorm 1 k.core p ≲ B := by
  obtain ⟨B, hb, h⟩ := N.ring
  refine ⟨B, hb, ?_⟩
  intro p hp
  by_cases hd : srad p - 3 ≺ 1
  · exact h p hd
  have hl : Ev (2 - 4 * δ ≤ srad p) := hp.mono fun hp => le_trans (by
    linarith only [N.delta.1]) hp.1
  have hu : srad p ≲ 1 :=
    (Bound.of_le (.of_forall (rad_nonneg _)) (hp.mono fun hp => hp.2)).trans (.const _)
  have hj := N.limit hl hu (not_not.mp hd)
  refine ⟨(Budget.bound_base.mp hj.val).trans_strict fee₁_tiny, ?_⟩
  have hg : AllJetAt .base 1 k.core p := by
    have hs := schw_jet (hl.mono fun h => le_trans (by linarith only [N.delta.2]) h) hu
    apply ((hj.mono (Budget.bound_base.mpr fee₁_tiny.bound)).add hs).congr
    filter_upwards with _
    filter_upwards with _
    exact (sub_add_cancel ..).symm
  exact (Budget.bound_base.mp (hg 1).bound).trans hb

variable [Canvas.API] [BlendAPI] [CurvatureAPI]

lemma exact_core (e : Hy ℝ) : Seed.Chamber.Exact δ (corePhysical (k.centered e)) := by
  intro p hp hu
  have hh := macro_small ((poly.of_bound (rad_bound p)).trans hu)
  filter_upwards [hp, hh, N.active] with _ hp hh ha
  exact ha.centered_vacuum e (le_trans (by linarith only [N.delta.1]) hp.1.le) hh

lemma inner [EndAPI] (e : Hy ℝ) : Inner δ (k.centered e) where
  delta := N.delta
  vacuum hl hu := by
    filter_upwards [hl, macro_small (poly.of_bound hu), N.active] with _ hl hh ha
    exact ha.centered_vacuum e hl hh
  core_limit {p} hl hu hd := by
    change Ev (2 - 4 * δ ≤ srad p) at hl
    have hj := N.limit (p := move (e / m) p)
      (by simpa only [srad_move])
      (by simpa only [srad_move] using hu)
      (by simpa only [srad_move] using hd)
    refine ⟨fee₁, fee₁_tiny, (translate_jet (tx (e / m) 0) hj).congr ?_⟩
    filter_upwards with _
    filter_upwards with q
    rw [Kit.core_centered, Pi.sub_apply, ← schw_move (e / m) q]
    rfl
  ring_limit {p} hp := by
    obtain ⟨_, -, hr⟩ := N.rough
    have h := (hr (move (e / m) p) (by simpa only [srad_move, Set.mem_Icc] using hp)).1
    simp only [schw_move] at h
    simp only [Kit.core_centered]
    exact h
  ring_bounded := by
    obtain ⟨B, -, hr⟩ := N.rough
    refine ev_exists.mpr ⟨d⁻¹ * |B|, ev_forall.mpr fun p =>
      ev_imp.mpr fun hl => ev_imp.mpr fun hu => ?_⟩
    obtain ⟨C, _, h⟩ := (hr (move (e / m) p)
      (by simpa only [srad_move, Set.mem_Icc] using hl.and hu)).2
    have hs := (Bound.const C).mul_strict d_small (.of_forall one_ne_zero)
    filter_upwards [h, hs.lt] with _ h hs
    rw [Kit.core_centered]
    unfold shift
    rw [jnorm_comp_add_right]
    have hC : C ≤ d⁻¹ := by
      rw [← one_div, le_div_iff₀ d_pos]
      simpa only [one_mul, abs_one] using (le_of_abs_le hs.le)
    exact (le_of_abs_le h).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))

end Native

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt
