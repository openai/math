module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl

/-!
# Alignment and signal

To identify the curvature in a launch at knob zero, work through
the erasing fill, alignment gauge and yard. Ordinary Weyl curvature
suffices: this gives accuracy for the electric/magnetic curvature with
defining weight, adequate by interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix PolyFamily Ultra.Auction Ultra.VPrice

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real
open Geo Years Launch Align Ultra ADS.Wave CEFE.Wave Wave.WStable WGeo
open scoped InnerProductSpace FastInstances.Euclidean Launch.Price
set_option linter.unusedSectionVars false

/-! ### Stability of curvature as an operator -/

open Coord.CurvatureFn

section
variable {b : Budget} {A : Hy ℝ} {x : Hy (V 4)} {f g : Hy Rep}

lemma jet_j2 (h : AllJetAt b A f x) : AllJetAt b A (j2 f) x :=
  h.prodMk ((AllJetAt.pi fun _ => h.pd _).prodMk
    (.pi fun _ => .pi fun _ => (h.pd _).pd _))

lemma jet_pd (hf : AllJetAt b 1 f x) (hg : AllJetAt b 1 g x)
    (h : AllJetAt b A (f-g) x) (i : Fin 4) : AllJetAt b A (pd i f - pd i g) x := by
  apply (h.pd i).congr
  filter_upwards [(hf 1).cd, (hg 1).cd] with _ p q
  filter_upwards [p.eventually (by decide), q.eventually (by decide)] with y a b
  exact (pd_sub (a.differentiableAt (by decide)) (b.differentiableAt (by decide))).symm

lemma jet_j2_sub (hf : AllJetAt b 1 f x) (hg : AllJetAt b 1 g x)
    (h : AllJetAt b A (f-g) x) : AllJetAt b A (j2 f - j2 g) x :=
  h.prodMk ((AllJetAt.pi fun _ => jet_pd hf hg h _).prodMk
    (.pi fun _ => .pi fun _ => jet_pd (hf.pd _) (hg.pd _) (jet_pd hf hg h _) _))

lemma near_step {E : Type} [NormedAddCommGroup E] {v : E} {y z : Hy E}
    (hz : Near (𝓝 v) z) (d : ‖y-z‖ ≺ 1) : Near (𝓝 v) y := by
  have n : Near (𝓝 0) (y-z) := near_nhds_iff.mpr (by simpa)
  simpa [Near] using n.tendsto.add hz.tendsto

structure Mild (b : Budget) (x : Hy (V 4)) (f : Hy Rep) : Prop where
  jet : AllJetAt b 1 f x
  std : ∃ j : J2 4, j.1.det ≠ 0 ∧ Near (𝓝 j) (j2 f x)

namespace Mild
open SmoothBranching.Extensions

lemma eq (h : Mild b x f) : Ev (Coord.weyl f =ᶠ[𝓝 x] fun y => weyl (j2 f y)) := by
  obtain ⟨j, d, u⟩ := h.std
  have m : Continuous (fun v : J2 4 => v.1.det) := continuous_fst.matrix_det
  filter_upwards [(h.jet 2).cd, u.ev (m.continuousAt.eventually_ne d)] with i c n
  change (f x).det ≠ 0 at n
  filter_upwards [c.eventually (by decide), c.continuousAt.matrix_det.eventually_ne n]
    with _ e r
  exact (weyl_j2 e r).symm

lemma step (h : Mild b x g) (c : AllJetAt b A (f-g) x) (a : A ≺[b] 1) :
    Mild b x f ∧ AllJetAt b A (Coord.weyl f - Coord.weyl g) x := by
  have fjet : AllJetAt b 1 f x :=
    ((c.mono (by aprice [a])).add h.jet).congr (.of_forall (.of_forall (by simp)))
  obtain ⟨j, d, n⟩ := h.std
  have q := jet_j2_sub fjet h.jet c
  have n' : Near (𝓝 j) (j2 f x) := near_step n (by aprice [q.val, a])
  have k : Mild b x f := ⟨fjet, j, d, n'⟩
  refine ⟨k, (q.comp_sub_of_near (jet_j2 fjet) (jet_j2 h.jet) (cd_weyl d) n' n).congr ?_⟩
  filter_upwards [k.eq, h.eq] with _ u v
  exact u.sub v

end Mild

end

def lowCL (e : Mat 4 4) : Two LorAlg →L[ℝ] T4 4 :=
  have l : IsLinearMap ℝ (lowerR e) := by
    unfold lowerR pull; poly_fam
  LinearMap.toContinuousLinearMap l.mk'

lemma cd_lowCL : ContDiff ℝ 1 lowCL :=
  contDiff_clm_apply_iff.mpr fun _ => contDiff_iff_contDiffAt.mpr fun _ =>
    cd_lowerR contDiffAt_id contDiffAt_const

def pullCL (j : Mat 4 4) : T4 4 →L[ℝ] T4 4 :=
  have l : IsLinearMap ℝ (fun r => pull4 r j) := by
    unfold pull4 eval4; poly_fam
  LinearMap.toContinuousLinearMap l.mk'

lemma pullCL_eq (j r) : pullCL j r = pull4 r j := rfl

lemma cd_pullCL : ContDiff ℝ 1 pullCL := by
  apply contDiff_clm_apply_iff.mpr
  intro r
  simp only [pullCL_eq]
  unfold pull4 eval4
  simp only [Matrix.col_apply]
  fun_prop

lemma near_bound {E : Type} [NormedAddCommGroup E] {x : E} {y : Hy E} (h : Near (𝓝 x) y) :
    ‖y‖ ≲ 1 := by
  have d : ‖y-x‖ ≺ 1 := by simpa [dist_eq_norm] using near_nhds_iff.mp h
  have e : Ev (y = y-x+x) := .of_forall (by simp)
  avprice [d, e]

lemma varies {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E → F} (h : ContDiff ℝ 1 L) {x : E} {y : Hy E} (d : ‖y-x‖ ≺ 1) :
    ‖L y - L x‖ ≲ ‖y-x‖ := by
  obtain ⟨K, t, m, l⟩ := h.contDiffAt (x := x) |>.exists_lipschitzOnWith
  have n : Near (𝓝 x) y := near_nhds_iff.mpr (by simpa [dist_eq_norm])
  have e : Ev (‖L y - L x‖ ≤ K * ‖y-x‖) :=
    (n.ev m).mono fun a => by simpa [dist_eq_norm] using l.dist_le_mul _ a _ (mem_of_mem_nhds m)
  aprice [e]

lemma raised (r : Hy (Two LorAlg)) : ‖r‖ ≲ ‖lowCL 1 r‖ := by
  have i : Function.Injective (lowCL 1) :=
    Function.LeftInverse.injective (raiseD_lowerR (m := 1) (by simp))
  obtain ⟨g, h⟩ := (lowCL 1).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr i)
  let l := LinearMap.toContinuousLinearMap g
  have e : Ev (l (lowCL 1 r) = r) := .of_forall (DFunLike.congr_fun h r)
  avprice [e]

def actionCL (t : ℝ × Mat 4 4) := t.1 ^ 2 • pullCL t.2

lemma cd_actionCL : ContDiff ℝ 1 actionCL :=
  (contDiff_fst.pow 2).smul (cd_pullCL.comp contDiff_snd)

lemma action_one (r) : actionCL (1, 1) r = r := by
  simp [actionCL, pullCL_eq, pull4_one]

variable [ConformalAPI] [CurvatureAPI]

lemma weyl_act {f : Canvas.Gauge} {g : Rep} {x}
    (h : f.Good x) (m : Coord.IsMetricAt 2 g (f.map x)) :
    Coord.weyl (f.act g) x = actionCL (f.scale x, jacmat f.map x) (Coord.weyl g (f.map x)) := by
  have t := m.pullback (h.cd_map.of_le (by decide)) h.det
  have s : ContDiffAt ℝ 2 f.scale x := h.cd_scale.of_le (by decide)
  have a : Coord.IsMetricAt 2 (f.act g) x :=
    ⟨(s.pow 2).smul t.contDiffAt, t.eventually_isSymm.mono fun _ u => u.smul _, by
      rw [Canvas.Gauge.act, Matrix.det_smul]
      exact mul_ne_zero (by positivity [h.pos]) t.det_ne⟩
  rw [a.conformal_weyl t s h.pos.ne' (.of_forall fun _ => rfl),
      m.weyl_pullback (h.cd_map.of_le (by decide)) h.det]
  rfl

variable [Atlas] [Theory]

lemma gain_eq {g x} (h : lens.Fits g 0 x) (hz : 0 ≤ lens.z x) :
    let y := page g (lens.showP x)
    Coord.weyl g x = lens.z x • pullCL (lens.jac x) (lowCL y.solder y.F) := by
  change _ = _ • pull4 (lowerR _ _) _
  rw [lowerR_pull, page, h.output.weyl hz]
  simp [Skin.correction, Cartan.metricTrace, show kulkarni (g x) 0 = 0 by ext; simp [kulkarni]]

lemma weyl_bg {x} (hx : x ∈ lens.dom) (hz : 0 ≤ lens.z x) : Coord.weyl lens.bg x = 0 := by
  rw [gain_eq (lens.fits_bg hx) hz, page, lens.rep_bg hx]
  change _ • pullCL _ (lowCL _ 0) = 0
  simp

lemma compact_tube (r : ℝ) : IsCompact (Canvas.tube r) := by
  have e : Canvas.tube r =
      (fun y : ℝ × V 3 => tx y.1 y.2) '' (Icc (-r) r ×ˢ {v | rad v ≤ π/2}) := by
    ext x
    constructor
    · intro h; exact ⟨(_, _), ⟨abs_le.mp h.2, h.1⟩, tx_sp x⟩
    · rintro ⟨y, ⟨a, b⟩, rfl⟩
      simpa [Canvas.tube] using And.intro (show rad y.2 ≤ _ from b) (abs_le.mpr a)
  rw [e]
  apply (isCompact_Icc.prod (isCompact_rad_le _)).image
  apply continuous_pi
  intro i; cases i using Fin.cases <;> simp <;> fun_prop

variable [Request] [Design]

lemma into_dom {x : V 4} (h : rad (sp x) ≤ π/2) : x ∈ lens.dom :=
  h.trans_lt (by linarith [Real.pi_pos])

lemma short_convex [Moment] : Convex ℝ short := by
  intro x hx y hy a b ha hb e
  constructor
  · exact abs_le.mpr (convex_Icc _ _ (abs_le.mp hx.1) (abs_le.mp hy.1) ha hb e)
  · rw [sp_add, sp_smul, sp_smul]
    apply (rad_add_le ..).trans
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans ?_
    rw [← add_mul, e, one_mul]

variable [Scene] [Sparse] {x : Hy (V 4)}

lemma short_near (h : Ev (x ∈ short)) : ∃ y ∈ lens.dom, Near (𝓝 y) x := by
  have m : Ev (x ∈ Canvas.tube 1) := by
    filter_upwards [h, show Ev (10^6 * r0 ≤ 1) by price []] with _ a e
    exact ⟨a.2, a.1.trans e⟩
  obtain ⟨y, a, n⟩ := near_of_isCompact (compact_tube 1) m
  exact ⟨y, into_dom a.1, n⟩

lemma bg_mild (h : Ev (x ∈ short)) : Mild b1 x lens.bg := by
  obtain ⟨y, a, n⟩ := short_near h
  refine ⟨.of_near lens.cd_bg.contDiffAt n, j2 lens.bg y, ?_,
    n.map (cd_j2 (k := ∞) lens.cd_bg.contDiffAt).continuousAt⟩
  change (lens.bg y).det ≠ 0
  have c := lens.chartAt a
  rw [c.bg, c.jac_eq_inv]
  exact det_pull_eta (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero c.coord_det)

variable [Arenas] [ArenaAPI]

local notation "wt" => M ^ (0.4 : ℝ)
local notation "err" => M ^ (0.8 : ℝ)

lemma fill_step (h : Ev (x ∈ short)) :
    Mild b1 x arena.fill ∧ AllJetAt b1 wt (Coord.weyl arena.fill - Coord.weyl lens.bg) x :=
  (bg_mild h).step (((ArenaAPI.alignment .cap).fill_close h).mono_budget b1.base_le) (by price [])

lemma w_zero (h : Ev (x ∈ short)) : Ev (Coord.weyl lens.bg x = 0) :=
  h.mono fun a => weyl_bg (into_dom a.2) ((Skin.polar_half (into_dom a.2)).mpr a.2)

lemma fill_w (h : Ev (x ∈ short)) : ‖Coord.weyl arena.fill x‖ ≲[b1] wt := by
  have v := (fill_step h).2.val
  simp only [Pi.sub_apply] at v
  have e : Ev (Coord.weyl arena.fill x - Coord.weyl lens.bg x = Coord.weyl arena.fill x) :=
    (w_zero h).mono fun a => by rw [a, sub_zero]
  vprice [v, e]

variable [Puffer] [Yard] [Stands] [StandsAPI] [Canvas.Gauge.API]

lemma map_short (h : Ev (x ∈ standsTube)) : Ev (stand.map x ∈ short) := by
  have l : Ev (10^4*r0 < 10^6*r0) := by filter_upwards with i; linarith [r0_pos]
  have k := Canvas.Gauge.API.small_mapsTo StandsAPI.small l (by price [])
  filter_upwards [k, h] with _ s a
  exact ⟨(s a).2, (s a).1⟩

lemma stands_short (h : Ev (x ∈ standsTube)) : Ev (x ∈ short) :=
  h.mono fun a => ⟨a.2.trans (by linarith [r0_pos]), a.1⟩

lemma fill_lip (h : Ev (x ∈ standsTube)) :
    ‖Coord.weyl arena.fill (stand.map x) - Coord.weyl arena.fill x‖ ≲[b1] err := by
  have tx := stands_short h
  have ty := map_short h
  have j := (StandsAPI.small.map h).mono_budget b1.base_le
  have v : AllJetAt b1 1 id x := by
    obtain ⟨p, _, n⟩ := short_near tx
    exact .of_near contDiffAt_id n
  have u : AllJetAt b1 1 stand.map x :=
    ((j.mono (by price [])).add v).congr (.of_forall (.of_forall (by simp)))
  have k := j.comp_sub u v (fun _ z => (fill_step (by
    filter_upwards [tx, ty, z] with _ a b m
    exact short_convex.segment_subset b a m)).2)
  have t := k.val
  simp only [Pi.sub_apply, id_eq] at t
  have e : Ev (Coord.weyl arena.fill (stand.map x) - Coord.weyl lens.bg (stand.map x) -
        (Coord.weyl arena.fill x - Coord.weyl lens.bg x) =
      Coord.weyl arena.fill (stand.map x) - Coord.weyl arena.fill x) := by
    filter_upwards [w_zero tx, w_zero ty] with _ a b
    rw [a, b, sub_zero, sub_zero]
  vprice [t, e]

def driver [UIdx] (x : V 4) := (stand.scale x, jacmat stand.map x)

lemma action_bound (h : Ev (x ∈ standsTube)) :
    ‖actionCL (driver x) - actionCL (1, 1)‖ ≲ wt := by
  have j := StandsAPI.small.map h
  have k : AllJetAt .base wt (jacmat (stand.map - id)) x :=
    AllJetAt.pi fun _ => .pi fun _ => (j.pd _).apply _
  have e : Ev (driver x - (1, 1) = (stand.scale x - 1, jacmat (stand.map - id) x)) := by
    filter_upwards [StandsAPI.small.good, h] with _ g a
    refine Prod.ext rfl ?_
    change jacmat stand.map x - 1 = _
    rw [← jacmat_id (z := x)]
    ext
    exact (congr_fun (pd_sub ((g _ a).cd_map.differentiableAt (by decide)) differentiableAt_id) _).symm
  have v := ((StandsAPI.small.scale h).prodMk k).val
  have t : ‖driver x - (1, 1)‖ ≲ wt := by vprice [v, e]
  exact (varies cd_actionCL (by price [t])).trans t

def carried [UIdx] := stand.act arena.fill
def house [UIdx] := Yard.polar Yard.g

lemma carried_w (h : Ev (x ∈ standsTube)) :
    ‖Coord.weyl carried x - Coord.weyl arena.fill x‖ ≲[b1] err := by
  have e : Ev (Coord.weyl carried x - Coord.weyl arena.fill x =
      (actionCL (driver x) - actionCL (1, 1)) (Coord.weyl arena.fill (stand.map x)) +
      (Coord.weyl arena.fill (stand.map x) - Coord.weyl arena.fill x)) := by
    filter_upwards [StandsAPI.small.good, h, map_short h,
      (ArenaAPI.alignment .cap).fill_basic] with _ g a b m
    have basic := m _ b
    have t : Coord.IsMetricAt 2 arena.fill (stand.map x) :=
      ⟨basic.near_cd.self_of_nhds.of_le (by decide),
       basic.near_sliced.mono fun _ s => s.isSymm, basic.near_sliced.self_of_nhds.det_ne⟩
    rw [carried, weyl_act (g _ a) t, driver, sub_apply, action_one]
    abel
  vprice [e, action_bound h, fill_w (map_short h), fill_lip h]

lemma carried_mild (h : Ev (x ∈ standsTube)) : Mild b1 x carried := by
  have s := StandsAPI.small
  refine ((fill_step (stands_short h)).1.step
    (Canvas.Gauge.API.jet_act_sub (by price [])
      ((s.map h).mono_budget b1.base_le) ((s.scale h).mono_budget b1.base_le)
      (fun _ z => (fill_step ?_).1.jet)) (by price [])).1
  filter_upwards [stands_short h, map_short h, z] with _ a b m
  exact short_convex.segment_subset a b m

lemma triangle {b : Budget} {A : Hy ℝ} {E : Type} [NormedAddCommGroup E] {u v w : Hy E}
    (h : ‖u-v‖ ≲[b] A) (k : ‖v-w‖ ≲[b] A) : ‖u-w‖ ≲[b] A := by
  avprice [h, k, show Ev (u-v + (v-w) = u-w) from .of_forall (by intro; abel)]

lemma reverse {b : Budget} {A : Hy ℝ} {E : Type} [NormedAddCommGroup E] {u v : Hy E}
    (h : ‖u-v‖ ≲[b] A) : ‖v-u‖ ≲[b] A := by
  avprice [h, show Ev (-(u-v) = v-u) from .of_forall (by intro; abel)]

lemma house_fill (h : Ev (x ∈ standsTube)) :
    ‖Coord.weyl house x - Coord.weyl arena.fill x‖ ≲[b1] err := by
  have j : AllJetAt bM m (house - carried) x :=
    (StandsAPI.diff h).neg.congr (.of_forall (.of_forall (by simp [house, carried])))
  have k : AllJetAt b1 err (house - carried) x :=
    fun n => ⟨(j n).cd, by price [(j n).bound]⟩
  exact triangle ((carried_mild h).step k (by price [])).2.val (carried_w h)

/-! ### Identifying the signal in the curvature -/

def turn (s : Skin) (p : ESU) := pullCL (s.toCoord p)
def scan (s : Skin) (g : Rep) (p : ESU) := turn s p (Coord.weyl g (s.back p))

lemma undo {s z p} (c : s.ChartAt z p) (e r) :
    turn s p (pullCL (s.jac z) (lowCL e r)) = lowCL e r := by
  rw [turn, pullCL_eq, pullCL_eq, ← pull4_mul, c.jac_eq_inv,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c.coord_det), pull4_one]

lemma scan_change {g : Rep} (m : ∀ y, Coord.IsMetricAt 2 g y)
    {p} (hp : p ∈ ESU.half) :
    scan lens (Yard.polar g) p = scan .disk g p := by
  have c := lens.chart_half hp
  change scan _ (Coord.pullback (lens.change .disk) g) p = _
  have e : lens.change .disk (lens.back p) = Skin.disk.back p := by rw [Skin.change, c.showP]
  rw [scan, (m _).weyl_pullback (lens.contDiffAt_change _ c.mem) (lens.det_change _ c.mem),
    turn, pullCL_eq, ← pull4_mul, lens.jacmat_change _ c.mem, Matrix.mul_assoc, c.showP, e,
    c.jac_eq_inv, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c.coord_det), Matrix.mul_one]
  rfl

variable [SecMetric] [Compass]

lemma undo_launch [Moment] (q : Tune) {p} (hp : p ∈ ESU.half) :
    turn .disk p (launchFig q (Skin.disk.back p)) = ESU.z p • lowCL 1 (eyeMix q p) := by
  have c := Skin.disk.chart_half hp
  have z : defZ (Skin.disk.back p) = ESU.z p := c.z
  rw [Compass.launch _ _ (by rw [z]; exact hp), map_smul, z, c.showP, ← undo c]
  rw [pullCL_eq]
  conv_rhs => enter [2, 2]; change pull4 (lowerR _ _) _
  rw [lowerR_pull, one_mul]

variable [YardOK] [Signal] [LaunchFig] {p : Hy ESU}
variable [Dial] [Motives] [Fleet] [Decks] [Voyage] [LightBase] [DeckBase] [DeckPrice]
variable [Quantitative] [Canvas.EmptyAPI]

lemma On.stands (hp : On p) : Ev (lens.back p ∈ standsTube) :=
  hp.spot.mono fun a =>
    ⟨(Skin.polar_half a.dom).mp a.half, by rw [a.time, abs_of_pos r0_pos]; linarith [r0_pos]⟩

lemma On.turn (hp : On p) (s : Skin) : ‖Charge.turn s p‖ ≲ 1 := by
  obtain ⟨y, a, n⟩ := short_near (stands_short hp.stands)
  have c := lens.chartAt a
  have m := n.map c.show_cd.continuousAt
  have t : Near (𝓝 (lens.showP y)) p := m.tendsto.congr' hp.showP
  exact near_bound ((t.map (s.cmAt_toCoord (k := 1) c.off).continuousAt).map
    cd_pullCL.continuous.continuousAt)

def predicted [UIdx] (p) := √M • ESU.z p • lowCL 1 (eyeMix Signal.signal p)

lemma prediction (hp : On p) : ‖scan lens house p - predicted p‖ ≲ err := by
  let v : Hy (T4 4) := Coord.weyl Yard.g (Skin.disk.back p) -
    √M • launchFig Signal.signal (Skin.disk.back p)
  have e : Ev (scan lens house p - predicted p = turn .disk p v) := by
    filter_upwards [hp, YardOK.setup] with i a b
    have m (y) : Coord.IsMetricAt 2 Yard.g y :=
      ⟨b.long.smooth.contDiffAt.of_le (by decide), .of_forall fun z => (b.long.sliced z).isSymm,
        (b.long.sliced y).det_ne⟩
    dsimp only [v]
    rw [house, scan_change m a.2, predicted, map_sub, map_smul, undo_launch _ a.2, scan]
  have t : Ev (‖v‖ ≤ err) := by
    filter_upwards [hp, LaunchFig.accurate, show Ev (r0 ≤ 1) by price []] with i a b k
    have c := Skin.disk.chart_half a.2
    have w : p.1 = r0 := a.1
    exact b _ (by rwa [c.time, w, abs_of_pos r0_pos]) (show 0 ≤ Skin.disk.z _ by rw [c.z]; exact a.2)
  vprice [e, t, hp.turn .disk]

lemma scan_base (hp : On p) : ‖scan lens base p - predicted p‖ ≲[b1] err := by
  have j : AllJetAt b1 err (base - arena.fill) (lens.back p) :=
    hp.base.error.mono (by price [])
  have w := ((fill_step (stands_short hp.stands)).1.step j (by price [])).2.val
  have k := triangle w (reverse (house_fill hp.stands))
  refine triangle (v := scan lens house p) ?_ (by price [prediction hp])
  simp only [scan, ← map_sub]
  vprice [k, hp.turn lens]

lemma scan_eq (hp : On p) :
    Ev (scan lens base p = ESU.z p • lowCL (page base p).solder (page base p).F) := by
  filter_upwards [hp, hp.spot, er_ready] with i a h r
  have c := lens.chart_half a.2
  rw [scan, gain_eq (r.fits h.dom h.half h.clock) h.half, c.z, c.showP, map_smul, undo c]

variable [PairingAPI]

lemma flat_scan (hp : On p) :
    ‖ESU.z p • lowCL 1 (page base p).F - predicted p‖ ≲[b1] err := by
  refine triangle ?_ (scan_base hp)
  apply reverse
  have k := er_bound hp
  have l := varies (x := 0) (y := page base p)
    (cd_lowCL.comp (PairingAPI.solder_smooth.of_le (by decide))) (by simp only [sub_zero]; price [k])
  simp only [Function.comp_apply, solder_zero, sub_zero] at l
  have e : Ev (scan lens base p - ESU.z p • lowCL 1 (page base p).F =
      ESU.z p • (lowCL (page base p).solder - lowCL 1) (page base p).F) := by
    filter_upwards [scan_eq hp] with _ a
    rw [a, sub_apply, smul_sub]
  obtain ⟨y, _, n⟩ := short_near (stands_short hp.stands)
  have z : ‖ESU.z p‖ ≲ 1 := near_bound ((n.map lens.cd_z.continuous.continuousAt).tendsto.congr'
    (hp.mono fun a => (lens.chart_half a.2).z))
  vprice [k, l, linear_est Flin k, e, z]

def delta [UIdx] := fOf erased - eyeMix Signal.signal

lemma weighted (hp : On p) : ESU.z p * ‖delta p‖ ≲[b1] M ^ (0.3 : ℝ) := by
  let v : Hy (Two LorAlg) := √M • ESU.z p • delta p
  have e : Ev (lowCL 1 v = ESU.z p • lowCL 1 (page base p).F - predicted p) := by
    filter_upwards with i
    dsimp only [v]
    rw [delta, Pi.sub_apply, smul_sub, smul_sub, smul_comm (√M) _ (fOf erased p), fOf, erased,
        Pi.smul_apply, Flin.map_smul, smul_inv_smul₀ (Real.sqrt_pos.mpr M_pos).ne',
        map_sub, map_smul, map_smul, map_smul, predicted]
  have l : ‖v‖ ≲[b1] err := by vprice [raised v, e, flat_scan hp]
  simp only [v, norm_smul] at l
  price [l]

/-- A collar estimate in latitude coordinates. -/
lemma collar {E : Type} [NormedAddCommGroup E] {f : ESU → E} {s a b d : ℝ}
    (d0 : 0 ≤ d) (d1 : d ≤ 1)
    (h : ∀ p ∈ slice s, ‖f p‖ ≤ a ∧ (d < ESU.z p → ‖f p‖ ≤ b)) :
    northL2 s f ^ 2 ≤ d * (a^2 * area2.real univ) + b^2 * area2.real univ := by
  rw [northL2, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  by_cases j : Integrable (fun q => ‖f (s, q)‖ ^ 2) μ
  swap
  · rw [integral_undef j]
    positivity
  rw [S3.integral_latitude_half j, intervalIntegral.integral_of_le zero_le_one]
  let v := (Ioc 0 d).indicator (fun _ => a^2 * area2.real univ)
  have iv : IntegrableOn v (Ioc 0 1) := (integrable_const _).indicator measurableSet_Ioc
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (iv.add (integrable_const (b^2 * area2.real univ))) ?_).trans ?_
  swap
  · rw [integral_add' iv (integrable_const _)]
    dsimp only [v]
    rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (Ioc_subset_Ioc le_rfl d1)]
    simp [d0]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))).trans ?_
  have z (u) : ESU.z (s, S3.latitude u t) = t :=
    S3.z_latitude u ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1.le, ht.2⟩
  have k u := h (s, S3.latitude u t)
    ⟨rfl, show 0 ≤ ESU.z _ by rw [z]; exact ht.1.le⟩
  dsimp only [v]
  rcases le_or_gt t d with g|g
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨ht.1, g⟩)]
    refine le_add_of_le_of_nonneg (norm_integral_le_of_norm_le_const ?_) (by positivity)
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact (k u).1
  · rw [indicator_of_notMem (by exact fun m => g.not_ge m.2), zero_add]
    apply norm_integral_le_of_norm_le_const
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact (k u).2 (by rwa [z])

variable [SignalOK] [GeoExterior]

lemma erased_model : Model erased Signal.signal := by
  have n : Note Signal.signal :=
    ⟨SignalOK.echoes.mono fun h => h.cut, SignalOK.echoes.mono fun h => h.small,
      SignalOK.echoes.mono fun h => h.real⟩
  refine ⟨n, erased_rough, ?_⟩
  change northL2 r0 delta ≺[bh] 1
  have k : Ev (∀ p ∈ slice r0, ‖delta p‖ ≤ M ^ (-0.11 : ℝ) ∧
      (M ^ (0.25 : ℝ) < ESU.z p → ‖delta p‖ ≤ M ^ (0.04 : ℝ))) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun h => ev_and.mpr ⟨?_, ev_imp.mpr fun e => ?_⟩
    · simp only [delta, Pi.sub_apply, fOf]
      vprice [linear_est Flin (erased_rough.bound h), n.cost y]
    · price [e, weighted h]
  have d : Ev (0 ≤ M ^ (0.25 : ℝ) ∧ M ^ (0.25 : ℝ) ≤ 1) := by price []
  price [(k.and d).mono (fun h => collar h.2.1 h.2.2 h.1)]

variable [GeoCart] [EulerLagrangeAPI] [KV.TractorAPI] [Beacons] [BeaconsOK] [LightSpot]
variable [LightLift] [DeckEnd] [WC.LightWall] [WC.LightEuler] [Duet] [EdgeAPI]
variable [BlueGram] [Rack] [Balanced]

lemma read : Reading := reading erased_model (SignalOK.echoes.mono fun h => h.inv)

omit [Voyage] in
theorem point : Point where
  energy := by
    let : Voyage := ⟨flagship⟩
    exact read.energy
  responsive _ ε e := by
    filter_upwards [read.responsive, show Ev (h ≤ ε) by price [e]] with _ g k
    exact ⟨_, k, g⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Charge.point

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
