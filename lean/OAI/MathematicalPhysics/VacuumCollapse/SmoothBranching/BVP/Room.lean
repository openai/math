module

public import Mathlib.Analysis.Calculus.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVPPlots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.ReelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Box

/-!
# The small box

We start the mixed problem of Hb4. There is a long flight, on the order
of log inverse wavelength. Use each period a chart with straightened
wings and a scalar motion carrying the clocks. Here we are concerned
with calibrating one step, including quantitative hyperbolicity of
the transverse directions (using pinching with a little slack).

Our convention: `Rig` is the raw reel in a window. `Room` fixes a
small, but standard, radius R. We stay in radius R, but have estimates
out to a few times R. Later, R will also be subject to some geometric
requirements (`Cabin`); here R can still be taken as small as desired.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/- Reduce the cost of repeated typeclass synthesis on the transverse factor. -/

namespace Quick
@[reducible] scoped instance (priority := 1005) : NormedAddCommGroup Side := by infer_instance
@[reducible] scoped instance (priority := 1005) : NormedSpace ℝ Side := by infer_instance
@[reducible] scoped instance (priority := 1005) : Norm Side := by infer_instance
@[reducible] scoped instance (priority := 1005) : TopologicalSpace Side := by infer_instance
@[reducible] scoped instance (priority := 1005) : AddCommMonoid Side := by infer_instance
@[reducible] scoped instance (priority := 1005) : Module ℝ Side := by infer_instance
scoped instance (priority := 1005) : CompleteSpace Side := by infer_instance
scoped instance (priority := 1005) : FiniteDimensional ℝ Side := by infer_instance
end Quick

open scoped Quick

class Rig [Scale] where
  r : Hy Reel
  raw : Raw r

export Rig (r raw)

lemma std_haze : Std YY haze := by upar

variable [Scale] [Rig]

def F : Hy (BP → BP) := r.cell.chart.step
def f : Hy (ℝ → ℝ) := r.cell.chart.f
def θ (s : End) : Hy (ℝ → ℝ) := r.cell.chart.clock s r.D
def win : Hy ℝ := r.base.win.r

lemma valid : Ev (Hb.Valid r.cell.win (r.cell.datum r.P r.g) r.cell.chart) :=
  raw.valid.mono fun g => g.chart

lemma convergence : Ev (TendsBox 8 (onFiber YY) (fun i => (@r _ _ i).cell) r.base) :=
  raw.cell.mono fun g => g.boxAt

lemma std_win : Std YY win := raw.std_base.map fun c => c.win.r

lemma win_eq : Ev (win = r.cell.win.r) :=
  raw.fixed.mono fun h => congrArg Window.r h.1.symm

lemma win_clear : Clear win :=
  .std std_win (raw.pinned.mono fun h => h.valid.chart.pos)

lemma period : Clear r.P := .std raw.std_P raw.pos

lemma rate : Clear r.rate := .std raw.std_rate (by upar [raw.rate])

lemma speed : Clear r.μ := ⟨raw.speed_pos, raw.speed⟩

lemma opening : Ev (0 < r.D) := (ev_and.mp raw.opening).1

lemma plot_F_base {x : Hy BP} (hx : Std YY x) (h : Ev (‖x‖ ≤ win)) :
    Plot 8 x F (r.base.chart.step x) :=
  .fiber hx (raw.std_base.map fun c => c.chart.step)
    (filter_all _ => (¡convergence).step _ ¡h)

lemma plot_F_zero : Plot 8 0 F 0 := by
  have hw : Ev (‖(0 : BP)‖ ≤ win) := win_clear.pos.mono fun h => by simpa using h.le
  refine (plot_F_base (.const _) hw).target (.eq (raw.pinned.mono fun h => ?_))
  rw [h.valid.chart.step_zero, h.zero]; rfl

/-! ## Exponential rates per step -/

def pulse : Hy ℝ := r.rate * r.P
def σ : Hy ℝ := Real.exp (-(1 - haze/2) * pulse)
def τ : Hy ℝ := Real.exp (-(1 + haze/2) * pulse)
def ripple : Hy ℝ := Real.exp (-0.6 * pulse)

lemma pulse_clear : Clear pulse := rate.mul period

lemma std_pulse : Std YY pulse := by
  unfold pulse
  ustd [raw.std_rate, raw.std_P]

lemma std_σ : Std YY σ := by unfold σ; ustd [std_haze, std_pulse]
lemma std_τ : Std YY τ := by unfold τ; ustd [std_haze, std_pulse]
lemma std_ripple : Std YY ripple := std_pulse.map fun x => Real.exp (-0.6 * x)

lemma σ_clear : Clear σ := .std std_σ (.of_forall (Real.exp_pos _))
lemma τ_clear : Clear τ := .std std_τ (.of_forall (Real.exp_pos _))
lemma ripple_clear : Clear ripple := .std std_ripple (.of_forall (Real.exp_pos _))

lemma σ_pos : Ev (0 < σ) := σ_clear.pos
lemma σ_ripple : Ev (σ < ripple) :=
  (show Ev (-(1-haze/2)*pulse < -0.6*pulse) by upar [pulse_clear.pos]).mono Real.exp_lt_exp.mpr

lemma ripple_lt : Ev (ripple < 1) :=
  pulse_clear.pos.mono fun p => Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) p)

lemma σ_lt : Ev (σ < 1) := filter_all _ => lt_trans ¡σ_ripple ¡ripple_lt

lemma σ_slack : Clear (1-σ) := .std (by ustd [std_σ]) (σ_lt.mono sub_pos.mpr)
lemma ripple_slack : Clear (1-ripple) :=
  .std (by ustd [std_ripple]) (ripple_lt.mono sub_pos.mpr)

def tight : Hy ℝ := Real.exp ((-r.rate + ι^2) * r.P)
def wide : Hy ℝ := Real.exp ((r.rate + ι^2) * r.P)

lemma tight_pos : Ev (0 < tight) := .of_forall (Real.exp_pos _)

lemma tight_inv : Ev (tight⁻¹ = Real.exp ((r.rate - ι^2) * r.P)) :=
  filter_all _ => by unfold tight; rw [← Real.exp_neg]; congr 1; rarith

/-- Slack for cones, transverse contraction, and ripple. -/
def slack : Hy ℝ :=
  (min (min (σ - tight) (tight⁻¹ - σ⁻¹))
    (min (τ⁻¹ - wide) (min (σ⁻¹ - 1) (1 - ripple)))) / 10

lemma std_slack : Std YY slack := by
  unfold slack tight wide
  ustd [std_σ, std_τ, std_ripple, show Std YY ι by upar, raw.std_rate, raw.std_P]

lemma slack_clear : Clear slack := by
  apply Clear.std std_slack
  have p : Ev (ι^2 < haze/2 * r.rate) := by upar [raw.rate]
  filter_upwards [p, σ_pos, σ_lt, ripple_lt, tight_pos, raw.pos] with _ p s s' w t hp
  have h : tight < σ := Real.exp_lt_exp.mpr (by unfold pulse; rarith [p * hp])
  have g : wide < τ⁻¹ := by
    unfold τ
    rw [← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by unfold pulse; rarith [p * hp])
  apply div_pos _ (by norm_num)
  simp only [lt_min_iff, sub_pos]
  exact ⟨⟨h, (inv_lt_inv₀ s t).mpr h⟩, g, (one_lt_inv₀ s).mpr s', w⟩

lemma slack_spec : Ev (10 * slack ≤ σ - tight ∧ 10 * slack ≤ tight⁻¹ - σ⁻¹ ∧
    10 * slack ≤ τ⁻¹ - wide ∧ 10 * slack ≤ σ⁻¹ - 1 ∧ 10 * slack ≤ 1 - ripple) :=
  filter_all _ => by
    unfold slack
    rw [mul_div_cancel₀ _ (by norm_num : (10:ℝ) ≠ 0)]
    rw [← and_assoc, ← le_min_iff]
    repeat rw [← le_min_iff]

/-! ## Radius choice -/

def T : Hy (BP × BP → BP →L[ℝ] BP) := chord F

def center : Hy (BP →L[ℝ] BP) := fderiv ℝ F 0

def deviation : Hy (BP × BP → ℝ) := fun z => ‖T z - center‖

class Room where
  R : Hy ℝ
  std : Std YY R
  pos : Ev (0 < R)
  fits : Ev (8 * R ≤ min (win / 2) (1/10))
  tight : Ev (∀ z, ‖z‖ ≤ 8 * R → deviation z ≤ slack)

export Room (R)

lemma room {d : Hy ℝ} (hd : Std YY d) (p : Ev (0 < d)) :
    ∃ _ : Room, Ev (R ≤ d) := by
  obtain ⟨s,hs,sp,g⟩ := OnPatch.of_ev (p := fun z => deviation z ≤ slack) (x := 0) (k := YY)
    fun z hz => ((Plot.chord (k := 7) plot_F_zero).halo hz).lt std_slack slack_clear.pos |>.mono le_of_lt
  let b : Hy ℝ := min (win / 2) (1/10)
  let r₀ : Hy ℝ := min d (min s b / 8)
  have br : Ev (8 * r₀ ≤ min s b) :=
    .of_forall (by intro; have h : r₀ ≤ min s b / 8 := min_le_right ..; rarith [h])
  have t : Ev (∀ z, ‖z‖ ≤ 8 * r₀ → deviation z ≤ slack) := by
    rw [ev_forall]; intro z; rw [ev_imp]; intro hz; apply g
    filter_upwards [br,hz] with _ b h
    rw [sub_zero]; exact h.trans (le_min_iff.mp b).1
  have rp : Ev (0 < r₀) := by
    filter_upwards [p,sp,win_clear.pos] with _ p sp g
    unfold r₀ b
    positivity
  have rs : Std YY r₀ := by unfold r₀ b; ustd [hd, hs, std_win]
  let : Room := ⟨r₀, rs, rp, br.mono fun h => (le_min_iff.mp h).2, t⟩
  exact ⟨this, .of_forall (min_le_left ..)⟩

variable [Room]

lemma R_pos : Ev (0 < R) := Room.pos

lemma R_clear : Clear R := .std Room.std R_pos

lemma R_clear_mul (c : ℝ) (cp : 0 < c := by positivity) : Clear (c * R) :=
  (Clear.const _ cp).mul R_clear

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]

/-- In so many radii. -/
def In (c : ℝ) (x : Hy E) := Ev (‖x‖ ≤ c * R)

namespace In

variable {c : ℝ} {x y : Hy E}

lemma ev (h : In c x) : Ev (‖x‖ ≤ c * R) := h

lemma zero (hc : 0 ≤ c := by positivity) : In c (E := E) 0 :=
  R_pos.mono fun p => by rw [norm_zero]; exact mul_nonneg hc p.le

lemma widen (h : In c x) (b : ℝ) (e : c ≤ b := by norm_num) : In b x :=
  filter_all _ => le_trans ¡h.ev (mul_le_mul_of_nonneg_right e (le_of_lt ¡R_pos))

lemma one (h : Ev (‖x‖ ≤ R)) : In 1 x := by simpa only [In, one_mul] using h

lemma bound (h : In 1 x) : Ev (‖x‖ ≤ R) := by simpa only [one_mul] using h.ev

lemma halo_strict (h : In c x) (b : ℝ) (e : y ≈₀ x) (l : c < b := by norm_num) :
    Ev (‖y‖ < b * R) := by
  have g := R_clear_mul (b-c) (sub_pos.mpr l)
  have d := e.lt (Room.std.map _) g.pos
  filter_upwards [d,h.ev] with _ d hx
  rarith [hx,d, norm_sub_norm_le y x]

lemma halo (h : In c x) (b : ℝ) (e : y ≈₀ x) (l : c < b := by norm_num) :
    In b y :=
  (h.halo_strict b e l).mono le_of_lt

lemma pair {y : Hy G} (h : In c x) (g : In c y) : In c (x, y) :=
  filter_all _ => max_le ¡h.ev ¡g.ev

lemma fst {p : Hy (E × G)} (h : In c p) : In c p.1 :=
  h.ev.mono fun e => (norm_fst_le _).trans e

lemma snd {p : Hy (E × G)} (h : In c p) : In c p.2 :=
  h.ev.mono fun e => (norm_snd_le _).trans e

lemma lim (h : In c x) : Lim x :=
  Lim.of_le (.std (Room.std.map (c * ·))) h.ev

lemma segment [NormedSpace ℝ E] {z : Hy E} (h : In c x) (g : In c y)
    (hz : Ev (z ∈ segment ℝ x y)) : In c z := by
  unfold In
  filter_upwards [h.ev, g.ev, hz] with _ h g z'
  rw [← mem_closedBall_zero_iff] at h g ⊢
  exact (convex_closedBall (0 : E) _).segment_subset h g z'

lemma axis {x : Hy ℝ} (h : In c x) : In c (Hb.axis x) :=
  h.ev.mono fun e => by rw [norm_axis]; exact e

lemma wing (s : End) {x : Hy Wing} (h : In c x) : In c (s.embed x) :=
  h.ev.mono fun e => by rw [s.norm_embed]; exact e

lemma shadow [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : In c x) :
    ∃ x₀ : Hy E, Std YY x₀ ∧ In c x₀ ∧ x ≈₀ x₀ := by
  let := FiniteDimensional.proper_real E
  obtain ⟨x₀,h₀,g⟩ := NearStd.of_compact
    (Room.std.map fun R => Metric.closedBall (0 : E) (c*R))
    (.of_forall (by intro; exact isCompact_closedBall ..)) (h.ev.mono mem_closedBall_zero_iff.mpr)
  exact ⟨x₀,g.std,h₀.mono mem_closedBall_zero_iff.mp, g.bvp⟩

lemma win_lt (h : In c x) (hc : c ≤ 8 := by norm_num) : Ev (‖x‖ < win) := by
  filter_upwards [(h.widen 8 hc).ev, Room.fits,win_clear.pos] with _ h b p
  rarith [h,p,(le_min_iff.mp b).1]

lemma base (h : In c x) (hc : c ≤ 8 := by norm_num) : Ev (‖x‖ ≤ win) :=
  (h.win_lt hc).mono le_of_lt

lemma fits (h : In c x) (hc : c ≤ 8 := by norm_num) : Ev (‖x‖ ≤ r.cell.win.r) :=
  filter_all _ => le_trans ¡(h.base hc) (le_of_eq ¡win_eq)

lemma small (h : In c x) (hc : c ≤ 8 := by norm_num) : Ev (‖x‖ ≤ 1/10) :=
  filter_all _ => le_trans ¡(h.widen 8 hc).ev (le_min_iff.mp ¡Room.fits).2

end In

variable {u v : Hy BP} {a : Hy ℝ} {c : ℝ}

lemma plot_F (hu : In c u) (hc : c ≤ 8 := by norm_num) : Plot 8 u F (F u) := by
  obtain ⟨u₀,h₀,i₀,g⟩ := hu.shadow
  exact ((plot_F_base h₀ (i₀.base hc)).source g).image

lemma jet_F (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 8 1 F u :=
  (plot_F hu hc).jet .refl

lemma plot_f (ha : In c a) (hc : c ≤ 8 := by norm_num) : Plot 8 a f (f a) :=
  (((Plot.id ha.lim 8).map axisL).andThen (plot_F ha.axis hc)).fst.fst

lemma wing_step (s : End) {u : Hy Wing} (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev (F (s.embed u) = s.embed (f u.1, side s (F (s.embed u)))) :=
  filter_all _ => (¡valid).step_wing ¡(hu.fits hc)

lemma axis_step (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev (F (axis a) = axis (f a)) :=
  filter_all _ => (¡valid).step_axis ¡(ha.fits hc)

lemma jet_T {z : Hy (BP × BP)} (hz : In c z) (hc : c ≤ 8 := by norm_num) :
    JetAt Y 7 1 T z :=
  .chord fun _ h => jet_F (hz.fst.segment hz.snd h) hc

lemma chord_F (hu : In c u) (hv : In c v) (hc : c ≤ 8 := by norm_num) :
    Ev (T (u,v) (u-v) = F u - F v) :=
  segment_chord fun _ h => (jet_F (hu.segment hv h) hc).of_le (.of_forall (by intro; decide))

omit [Room] in
lemma deviation_nonneg {z : Hy (BP × BP)} : Ev (0 ≤ deviation z) := .of_forall (norm_nonneg _)

lemma deviation_slack {z : Hy (BP × BP)} (hz : In c z) (hc : c ≤ 8 := by norm_num) :
    Ev (deviation z ≤ slack) :=
  filter_all _ => (¡Room.tight) _ ¡(hz.widen 8 hc).ev

lemma deviation_bound {z : Hy (BP × BP)} (hz : In c z) (hc : c ≤ 8 := by norm_num) :
    deviation z ≲[Y] ‖z‖ := by
  have i0 : In 8 (E := BP × BP) 0 := .zero
  have h : ‖T z - T 0‖ ≲[Y] ‖z - 0‖ := segment_lipschitz fun _ e =>
    (jet_T ((hz.widen 8 hc).segment i0 e)).of_le (.of_forall (by intro; decide))
  have e : Ev (deviation z = ‖T z - T 0‖) := filter_all _ => by
    have t : T 0 = center := chord_diag ..
    rw [t]; rfl
  simp only [sub_zero] at h
  ugrow [h, e]

/-! ## Block form -/

open ContinuousLinearMap

def ax : BP →L[ℝ] ℝ := (fst ..).comp (fst ..)
def px : BP →L[ℝ] Side := (snd ..).comp (fst ..)
def qx : BP →L[ℝ] Side := snd ..
def piL : Side →L[ℝ] BP := (inl ..).comp (inr ..)
def qiL : Side →L[ℝ] BP := inr ..

omit [Scale] [Rig] [Room] in
lemma diagonal {w : Window} {g : Datum} {b : Hb.Chart} (h : Hb.Valid w g b)
    {a : ℝ} (ha : |a| < w.r) (v : BP) :
    let L := fderiv ℝ b.step (axis a)
    L v = bp (deriv b.f a * v.1.1)
      (fderiv ℝ (fun p => (b.step (bp a p 0)).1.2) 0 v.1.2)
      (fderiv ℝ (fun q => (b.step (bp a 0 q)).2) 0 v.2) := by
  intro L
  have da : HasFDerivAt b.step L (axis a) :=
    ((h.reg.cd_step _ (by rw [norm_axis]; exact ha.le)).differentiableAt (by decide)).hasFDerivAt
  have axial (t : ℝ) : L (axis t) = axis (deriv b.f a * t) := by
    have d := axisL.hasFDerivAt.comp a
      (((h.cd_f ha.le).differentiableAt (by decide)).hasDerivAt.hasFDerivAt)
    have eq := (da.comp (f := axisL) a axisL.hasFDerivAt).unique
      (d.congr_of_eventuallyEq (by
        filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with x hx
        exact h.step_axis (le_of_lt hx)))
    rw [mul_comm]
    exact DFunLike.congr_fun eq t
  have wing : ∀ᶠ p : Side in 𝓝 0, max |a| ‖p‖ ≤ w.r := by
    filter_upwards [Metric.ball_mem_nhds 0 h.pos] with p hp
    exact max_le ha.le (le_of_lt (mem_ball_zero_iff.mp hp))
  have cp := hasFDerivAt_const (𝕜 := ℝ) a (0 : Side)
  have cq := hasFDerivAt_const (𝕜 := ℝ) (0 : Side) (0 : Side)
  have ca := hasFDerivAt_const (𝕜 := ℝ) (b.f a) (0 : Side)
  have p (t : Side) : L (bp 0 t 0) = bp 0 (fderiv ℝ (fun p => (b.step (bp a p 0)).1.2) 0 t) 0 := by
    have d := da.comp (f := fun p => bp a p 0) 0
      ((cp.prodMk (hasFDerivAt_id _)).prodMk cq)
    have eq := d.unique (((ca.prodMk d.fst.snd).prodMk cq).congr_of_eventuallyEq
      (wing.mono fun p hp => h.step_wing (s := .stable) (x := (a,p)) hp))
    have e : fderiv ℝ (fun p => (b.step (bp a p 0)).1.2) 0 = _ := d.fst.snd.fderiv
    rw [e]
    exact DFunLike.congr_fun eq t
  have q (t : Side) : L (bp 0 0 t) = bp 0 0 (fderiv ℝ (fun q => (b.step (bp a 0 q)).2) 0 t) := by
    have d := da.comp (f := fun q => bp a 0 q) 0
      ((cp.prodMk cq).prodMk (hasFDerivAt_id _))
    have eq := d.unique (((ca.prodMk cq).prodMk d.snd).congr_of_eventuallyEq
      (wing.mono fun p hp => h.step_wing (s := .unstable) (x := (a,p)) hp))
    have e : fderiv ℝ (fun q => (b.step (bp a 0 q)).2) 0 = _ := d.snd.fderiv
    rw [e]
    exact DFunLike.congr_fun eq t
  have add (x : ℝ) (y z : Side) : axis x + bp 0 y 0 + bp 0 0 z = bp x y z := by
    simp [axis, bp]
  have e : axis v.1.1 + bp 0 v.1.2 0 + bp 0 0 v.2 = v := add ..
  exact (congrArg L e.symm).trans (by rw [map_add,map_add,axial,p,q,add])

omit [Room] in
lemma center_act :
    Ev (∀ v, center v = bp v.1.1 (r.cell.chart.blocks.1 v.1.2) (r.cell.chart.blocks.2 v.2)) :=
  valid.mono fun h v => by
    have e := diagonal h (a := 0) (by simpa using h.pos) v
    dsimp only at e
    rw [h.dynamics.linear, one_mul] at e
    exact e

omit [Room] in
lemma center_norm : Ev (∀ v, (center v).1.1 = v.1.1 ∧ ‖(center v).1.2‖ ≤ tight * ‖v.1.2‖ ∧
    tight⁻¹ * ‖v.2‖ ≤ ‖(center v).2‖ ∧ ‖(center v).2‖ ≤ wide * ‖v.2‖) := by
  filter_upwards [center_act,raw.pinch,tight_inv] with _ e h i v
  rw [e, i]; unfold bp
  refine ⟨rfl, ?_, ?_⟩
  · by_cases p : v.1.2 = 0
    · simp [p]
    exact (h.stable _ p).2.le
  · by_cases p : v.2 = 0
    · simp [p]
    exact ⟨(h.unstable _ p).1.le, (h.unstable _ p).2.le⟩

/-! ## Cone lemma -/

def cone (v : BP) : Prop := ‖v‖ ≤ ‖v.2‖

structure Step [UIdx] (z : BP × BP) (v : BP) : Prop where
  ax : |(T z v).1.1 - v.1.1| ≤ deviation z * ‖v‖
  px : ‖(T z v).1.2‖ ≤ σ * ‖v‖
  fore : ‖(T z v).1‖ ≤ (1 + deviation z) * ‖v‖
  qx : ‖(T z v).2‖ ≤ τ⁻¹ * ‖v‖
  robust : cone v → ∀ w : BP, ‖w - T z v‖ ≤ slack * ‖v‖ →
    cone w ∧ σ⁻¹ * ‖v‖ ≤ ‖w.2‖ ∧ ‖v‖ ≤ ‖w‖
  exact : cone v → cone (T z v) ∧ σ⁻¹ * ‖v‖ ≤ ‖(T z v).2‖

omit [Scale] [Rig] [Room] in
lemma norm_gain (x y : E) : ‖x‖ - ‖y‖ ≤ ‖x-y‖ ∧ ‖y‖ - ‖x‖ ≤ ‖x-y‖ :=
  ⟨norm_sub_norm_le .., (norm_sub_norm_le ..).trans (norm_sub_rev ..).le⟩

lemma step {z : Hy (BP × BP)} (hz : In c z) (hc : c ≤ 8 := by norm_num) :
    Ev (∀ v, Step z v) := by
  filter_upwards [deviation_slack hz hc, deviation_nonneg (z := z), center_norm, slack_spec,
    tight_pos, σ_lt] with _ ds dp block hs tp slt v
  obtain ⟨ha,hp,hq,hq'⟩ := block v
  obtain ⟨s₁,s₂,s₃,s₄,-⟩ := hs
  have vp := norm_nonneg v
  have gap : ‖T z v - center v‖ ≤ deviation z * ‖v‖ :=
    (T z - center).le_opNorm v
  have ga : |(T z v).1.1 - v.1.1| ≤ deviation z * ‖v‖ := by
    rw [← ha]
    exact (norm_fst_le _).trans ((norm_fst_le _).trans gap)
  have gp : ‖(T z v).1.2‖ ≤ σ * ‖v‖ := by
    have g : ‖(T z v).1.2‖ - ‖(center v).1.2‖ ≤ deviation z * ‖v‖ :=
      (norm_sub_norm_le ..).trans ((norm_snd_le _).trans ((norm_fst_le _).trans gap))
    rarith [g, hp, tp * ((norm_snd_le v.1).trans (norm_fst_le v)), s₁*vp, ds*vp, dp*vp]
  have gf : ‖(T z v).1‖ ≤ (1+deviation z)*‖v‖ := by
    refine max_le ?_ (gp.trans (by rarith [slt*vp,dp*vp]))
    have ga' := (norm_sub_norm_le (T z v).1.1 v.1.1).trans ga
    rarith [ga', (norm_fst_le v.1).trans (norm_fst_le v)]
  have gq : ‖(T z v).2 - (center v).2‖ ≤ deviation z * ‖v‖ :=
    (norm_snd_le _).trans gap
  have robust (gv : cone v) (w : BP) (err : ‖w - T z v‖ ≤ slack * ‖v‖) :
      cone w ∧ σ⁻¹ * ‖v‖ ≤ ‖w.2‖ ∧ ‖v‖ ≤ ‖w‖ := by
    rw [← gv.antisymm (norm_snd_le v)] at hq
    have lo : σ⁻¹ * ‖v‖ ≤ ‖w.2‖ := by
      have e : ‖(T z v).2‖ - ‖w.2‖ ≤ slack * ‖v‖ :=
        (norm_gain ..).2.trans ((norm_snd_le _).trans err)
      rarith [(norm_gain ..).2.trans gq, e, hq, s₂*vp, dp*vp, ds*vp]
    have e : ‖w.1‖ - ‖(T z v).1‖ ≤ slack * ‖v‖ :=
      (norm_sub_norm_le ..).trans ((norm_fst_le _).trans err)
    refine ⟨max_le ?_ le_rfl, lo, ?_⟩
    · rarith [lo, e, gf, s₄*vp, dp*vp, ds*vp]
    · rarith [norm_snd_le w, lo, s₄*vp, dp*vp, ds*vp]
  refine ⟨ga,gp,gf, ?_, robust, ?_⟩
  · have w : 0 < wide := Real.exp_pos _
    rarith [(norm_sub_norm_le ..).trans gq, hq', w * norm_snd_le v, s₃*vp, ds*vp, dp*vp]
  · intro gv
    have h := robust gv (T z v) (by rw [sub_self,norm_zero]; exact mul_nonneg (dp.trans ds) vp)
    exact ⟨h.1,h.2.1⟩

/-! ## Wing factorization -/

def dropP : BP →L[ℝ] BP := (ax.prod 0).prod qx
def dropQ : BP →L[ℝ] BP := (fst ..).prod 0

lemma In.nonneg {x : Hy E} (h : In c x) : 0 ≤ c :=
  ev_const.mp <| show Ev (0 ≤ c) from filter_all _ =>
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ¡h.ev) ¡R_pos

lemma In.dropP (hu : In c u) : In c (dropP u) :=
  (hu.fst.fst.pair (.zero hu.nonneg)).pair hu.snd

lemma In.dropQ (hu : In c u) : In c (dropQ u) :=
  hu.fst.pair (.zero hu.nonneg)

def TP : Hy (BP → BP →L[ℝ] BP) := fun u => T (u, dropP u)
def TQ : Hy (BP → BP →L[ℝ] BP) := fun u => T (u, dropQ u)

def P : Hy (BP → Block) := fun u => px ∘L TP u ∘L piL
def Q : Hy (BP → Block) := fun u => qx ∘L TQ u ∘L qiL

def slip : Hy (BP → Side →L[ℝ] ℝ) := fun u => ax ∘L TP u ∘L piL

/-- Two-factor coefficient of the scalar error, acting on q then p. -/
def mist : Hy (BP → Side →L[ℝ] Side →L[ℝ] ℝ) :=
  fun u => (chord slip (u, dropQ u)) ∘L qiL

lemma jet_TP (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 7 1 TP u := by
  have i := JetAt.id (k := 7) hu.lim.bound
  exact (i.prodMk (i.map dropP)).comp_left (jet_T (hu.pair hu.dropP) hc) (.const _)

lemma jet_TQ (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 7 1 TQ u := by
  have i := JetAt.id (k := 7) hu.lim.bound
  exact (i.prodMk (i.map dropQ)).comp_left (jet_T (hu.pair hu.dropQ) hc) (.const _)

lemma jet_P (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 7 1 P u :=
  ((jet_TP hu hc).map ((compL ℝ _ _ _).flip piL)).map (compL ℝ _ _ _ px)

lemma jet_Q (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 7 1 Q u :=
  ((jet_TQ hu hc).map ((compL ℝ _ _ _).flip qiL)).map (compL ℝ _ _ _ qx)

lemma jet_slip (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 7 1 slip u :=
  ((jet_TP hu hc).map ((compL ℝ _ _ _).flip piL)).map (compL ℝ _ _ _ ax)

lemma jet_mist (hu : In c u) (hc : c ≤ 8 := by norm_num) : JetAt Y 6 1 mist u := by
  have i := JetAt.id (k := 6) hu.lim.bound
  have ch : JetAt Y 6 1 (chord slip) (u,dropQ u) :=
    .chord fun _ e => jet_slip (hu.segment hu.dropQ e) hc
  exact ((i.prodMk (i.map dropQ)).comp_left ch (.const _)).map ((compL ℝ _ _ _).flip qiL)

omit [Scale] [Rig] [Room] in
lemma dropP_sub (v : BP) : v - dropP v = piL v.1.2 := by
  change ((v.1.1-v.1.1, v.1.2-0),v.2-v.2) = _
  rw [sub_self, sub_zero, sub_self]; rfl

omit [Scale] [Rig] [Room] in
lemma dropQ_sub (v : BP) : v - dropQ v = qiL v.2 := by
  change (v.1-v.1, v.2-0) = _
  rw [sub_self,sub_zero]; rfl

lemma P_action (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev ((F u).1.2 = P u u.1.2 ∧ (F u).1.1 = f u.1.1 + slip u u.1.2) := by
  filter_upwards [chord_F hu hu.dropP hc, wing_step .unstable (hu.fst.fst.pair hu.snd) hc]
    with _ e g
  rw [dropP_sub] at e
  have t : F u = TP u (piL u.1.2) + F (dropP u) := (eq_sub_iff_add_eq.mp e).symm
  change F (dropP u) = _ at g
  rw [t,g]
  exact ⟨add_zero _, add_comm ..⟩

lemma step_p (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev ((F u).1.2 = P u u.1.2) :=
  (ev_and.mp (P_action hu hc)).1

lemma step_q (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev ((F u).2 = Q u u.2) := by
  filter_upwards [chord_F hu hu.dropQ hc, wing_step .stable hu.fst hc] with _ e g
  rw [dropQ_sub] at e
  have t : F u = TQ u (qiL u.2) + F (dropQ u) := (eq_sub_iff_add_eq.mp e).symm
  change F (dropQ u) = _ at g
  rw [t,g]
  exact add_zero _

lemma step_a (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev ((F u).1.1 = f u.1.1 + mist u u.2 u.1.2) := by
  have ch := segment_chord fun _ e =>
    (jet_slip (hu.segment hu.dropQ e) hc).of_le (.of_forall (by intro; decide))
  filter_upwards [P_action hu hc, P_action hu.dropQ hc, wing_step .stable hu.fst hc, ch]
    with _ e g h ch
  rw [dropQ_sub] at ch
  change mist u u.2 = _ at ch
  have hh : (F (dropQ u)).1.1 = f u.1.1 := congrArg (fun v => v.1.1) h
  have van : slip (dropQ u) u.1.2 = 0 := add_left_cancel (g.2.symm.trans (hh.trans (add_zero _).symm))
  rw [ch, sub_apply, van, sub_zero]
  exact e.2

lemma mist_bound (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    (F u).1.1 - f u.1.1 ≲[Y] ‖u.1.2‖ * ‖u.2‖ := by
  vgrow [(jet_mist hu hc).val,(step_a hu hc).mono sub_eq_iff_eq_add'.mpr]

omit [Scale] [Rig] [Room] in
lemma pi_norm (p : Side) : ‖piL p‖ = ‖p‖ := by
  change ‖bp 0 p 0‖ = _
  simp [norm_bp, norm_nonneg]

omit [Scale] [Rig] [Room] in
lemma qi_norm (q : Side) : ‖qiL q‖ = ‖q‖ := by
  change ‖bp 0 0 q‖ = _
  simp [norm_bp, norm_nonneg]

omit [Scale] [Rig] [Room] in
lemma cone_q (q : Side) : cone (qiL q) := (qi_norm _).le

lemma P_norm (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev (‖P u‖ ≤ σ) := by
  filter_upwards [step (hu.pair hu.dropP) hc, σ_pos] with _ h p
  refine opNorm_le_bound _ p.le fun x => ?_
  have g := (h (piL x)).px
  rwa [pi_norm] at g

lemma Q_norm (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev (∀ q, ‖q‖ ≤ σ * ‖Q u q‖ ∧ τ * ‖Q u q‖ ≤ ‖q‖) := by
  filter_upwards [step (hu.pair hu.dropQ) hc, σ_pos, τ_clear.pos] with _ h p t q
  have lo := ((h (qiL q)).exact (cone_q q)).2
  have hi := (h (qiL q)).qx
  rw [qi_norm] at lo hi
  exact ⟨(inv_mul_le_iff₀ p).mp lo, (le_inv_mul_iff₀ t).mp hi⟩

lemma p_shrinks (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev (‖(F u).1.2‖ ≤ σ * ‖u.1.2‖) := by
  filter_upwards [P_norm hu hc, step_p hu hc] with _ h e
  rw [e]
  exact ((P u).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma q_expands (hu : In c u) (hc : c ≤ 8 := by norm_num) :
    Ev (‖u.2‖ ≤ σ * ‖(F u).2‖ ∧ τ * ‖(F u).2‖ ≤ ‖u.2‖) := by
  filter_upwards [Q_norm hu hc, step_q hu hc] with _ h e
  rw [e]; exact h _

/-! ## Scalar and clocks -/

omit [Scale] [Rig] [Room] in
lemma taylor2 {g : ℝ → ℝ} {x : ℝ} (d : ∀ t ∈ uIcc 0 x, ContDiffAt ℝ 2 g t) :
    ∃ t ∈ uIcc 0 x, g x - g 0 - x * deriv g 0 = deriv (deriv g) t * x^2 / 2 := by
  by_cases h : 0 = x
  · subst x; exact ⟨0,left_mem_uIcc, by simp⟩
  obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h
    (f := g) (fun x hx => (d x hx).contDiffWithinAt)
  refine ⟨t,⟨ht.1.le,ht.2.le⟩, ?_⟩
  rw [taylorWithinEval_succ g 0, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
    ((d 0 left_mem_uIcc).of_le (by decide)) left_mem_uIcc,
    iteratedDeriv_succ (n := 1)] at e
  norm_num [Nat.factorial] at e
  rarith [e]

variable {a' : Hy ℝ}

lemma In.interval (ha : In c a) (hb : In c a') {z : Hy ℝ} (hz : Ev (z ∈ uIcc a a')) : In c z :=
  ha.segment hb (hz.mono fun h => by rwa [segment_eq_uIcc])

omit [Room] in
lemma f_zero : Ev (f 0 = -(r.D ^ 2)) := raw.detune
omit [Room] in
lemma df_zero : Ev (deriv f 0 = 1) := valid.mono fun h => h.dynamics.linear

lemma parabola (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev (f a ≤ a - a^2/2 - r.D^2) := by
  have g : Ev (∀ t ∈ uIcc 0 a, ContDiffAt ℝ 2 f t ∧ deriv (deriv f) t ≤ -1) := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro ht
    have h := ((In.zero ha.nonneg).interval ha ht).fits hc
    exact filter_all _ =>
      ⟨((¡valid).cd_f ¡h).of_le (by decide), ((¡valid).dynamics.parabola ¡h).2⟩
  filter_upwards [g, f_zero, df_zero] with _ g e d
  obtain ⟨t,ht,q⟩ := taylor2 (fun t ht => (g t ht).1)
  rw [e,d] at q
  rarith [q,(g t ht).2 * sq_nonneg a]

lemma f_decr (ha : In c a) (hc : c ≤ 8 := by norm_num) : Ev (f a ≤ a) :=
  (parabola ha hc).mono fun h => by rarith [h, sq_nonneg a, sq_nonneg r.D]

lemma df_lo (ha : In c a) (hc : c ≤ 8 := by norm_num) : Ev (1/2 ≤ deriv f a) :=
  filter_all _ => ((¡valid).dynamics.parabola ¡(ha.fits hc)).1

omit [Room] [Rig] [Scale] in
lemma Plot.deriv {g : Hy (ℝ → ℝ)} {x y : Hy ℝ} {k : ℕ} (h : Plot (k+1) x g y)
    (hk : 1 ≤ k := by decide) : Plot k x (deriv g) (deriv g x) :=
  (h.fderiv hk).map (ContinuousLinearMap.apply ℝ ℝ 1)

lemma plot_df (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Plot 7 a (deriv f) (deriv f a) :=
  (plot_f ha hc).deriv

lemma df_clear (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Clear (deriv f a) := by
  have p := df_lo ha hc
  exact ⟨p.mono fun h => lt_of_lt_of_le (by norm_num) h,
    by ugrow [p, (plot_df ha hc).lim.real]⟩

/-- Linear log increment for the scalar map. -/
def jog : Hy (ℝ → ℝ) := fun a => Real.log (deriv f a)

lemma plot_jog (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Plot 7 a jog (jog a) :=
  (plot_df ha hc).andThen ((df_clear ha hc).log_plot _)

omit [Room] in
lemma jog_zero : Ev (jog 0 = 0) :=
  df_zero.mono fun e => by unfold jog; rw [e, Real.log_one]

lemma jog_deriv : Ev (deriv jog 0 = -2) := by
  filter_upwards [(plot_df (In.zero (c := 8))).dif .refl,df_zero,valid] with _ d e g
  have q : deriv (deriv f) 0 = -2 := g.dynamics.quadratic
  unfold jog
  rw [(d.hasDerivAt.log (by rw [e]; exact one_ne_zero)).deriv,q,e,div_one]

lemma jog_bound (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    jog a ≲[Y] a := by
  have g := segment_lipschitz fun _ e =>
    ((plot_jog (ha.segment (.zero ha.nonneg) e) hc).lower 1).jet .refl
  vgrow [g, jog_zero]

/-- Chord of scalar map via step chord. -/
def link : Hy (ℝ × ℝ → ℝ →L[ℝ] ℝ) :=
  fun z => ax ∘L T (axis z.1,axis z.2) ∘L axisL

lemma jet_link {z : Hy (ℝ × ℝ)} (hz : In c z) (hc : c ≤ 8 := by norm_num) :
    JetAt Y 7 1 link z := by
  have i := JetAt.id (k := 7) hz.lim.bound
  have t := ((i.fst.map axisL).prodMk (i.snd.map axisL)).comp_left
    (jet_T (hz.fst.axis.pair hz.snd.axis) hc) (.const _)
  exact (t.map ((compL ℝ _ _ _).flip axisL)).map (compL ℝ _ _ _ ax)

lemma link_gap (ha : In c a) (hb : In c a') (hc : c ≤ 8 := by norm_num) :
    Ev (f a - f a' = link (a,a') (a - a')) := by
  filter_upwards [chord_F ha.axis hb.axis hc] with _ g
  have e : axis a - axis a' = axis (a-a') := (axisL.map_sub ..).symm
  rw [e] at g
  exact congrArg (fun v => v.1.1) g.symm

lemma link_norm (ha : In c a) (hb : In c a') (hc : c ≤ 8 := by norm_num) :
    Ev (‖link (a,a')‖ ≤ 1 + deviation (axis a,axis a')) := by
  filter_upwards [step (ha.axis.pair hb.axis) hc, deviation_nonneg (z := (axis a,axis a'))]
    with _ g d
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have h := (g (axis x)).fore
  rw [norm_axis] at h
  exact (norm_fst_le _).trans h

lemma link_lip (ha : In c a) (hb : In c a') (hc : c ≤ 8 := by norm_num) :
    Ev (|f a - f a'| ≤ (1 + deviation (axis a,axis a')) * |a-a'|) :=
  filter_all _ => by
    rw [¡(link_gap ha hb hc)]
    exact ((link (a,a')).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ¡(link_norm ha hb hc) (norm_nonneg _))

lemma f_in (ha : In 4 a) : In 8 (f a) := by
  have h0 : In 4 (E := ℝ) 0 := .zero
  have g : Ev (slack ≤ 1/2) := by
    filter_upwards [slack_spec,ripple_clear.pos] with _ s p
    rarith [s.2.2.2.2, p]
  have e0 : Ev (|f 0| < R) := by
    have t : f 0 ≺[Y] 1 := by ugrow [f_zero, raw.D]
    exact Budget.infinitesimal_level_iff.mp t _ Room.std R_pos
  unfold In
  filter_upwards [link_lip ha h0,ha.ev,e0,g,deviation_slack (ha.axis.pair h0.axis)]
    with _ h ha' e s d
  rw [sub_zero] at h
  rw [Real.norm_eq_abs] at ha' ⊢
  have t : |f a| - |f 0| ≤ |f a - f 0| := norm_sub_norm_le (f a) (f 0)
  rarith [t,h,ha',e,d.trans s * abs_nonneg a, abs_nonneg (f 0)]

lemma clock_ok (s : End) (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev (r.cell.win.onClock s r.D a) :=
  filter_all _ => ⟨⟨(¡opening).le,(¡raw.opening).2⟩, ¡(ha.fits hc), Or.inl (¡opening).ne'⟩

lemma θ_dif (s : End) (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev (DifferentiableAt ℝ (θ s) a) :=
  filter_all _ => ((¡valid).reg.cd_clock ¡(clock_ok s ha hc)).differentiableAt (by decide)

lemma θ_abel (s : End) (ha : In c a) (hc : c ≤ 4 := by norm_num) :
    Ev (θ s (f a) = θ s a - 1) := by
  have i := ha.widen 4 hc
  filter_upwards [clock_ok s i, clock_ok s (f_in i), valid, raw.detune] with _ h g v d
  have t : r.cell.chart.stepD r.D a = f a := by
    unfold Hb.Chart.stepD f; rw [d]; rarith
  rw [← t] at g ⊢
  exact v.clock.abel h g

lemma θ_slip (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev (θ .unstable a - θ .stable a = Real.pi / r.D) :=
  filter_all _ => (¡valid).clock.slip ¡opening (¡raw.opening).2 ¡(ha.fits hc)

lemma θ_slope (s : End) (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev ((a^2 + r.D^2) * deriv (θ s) a ∈ Icc (1/2) 2) :=
  filter_all _ => (¡valid).clock.slope ¡(clock_ok s ha hc)

lemma θ_lo (s : End) (ha : In c a) (hc : c ≤ 8 := by norm_num) :
    Ev (1 ≤ deriv (θ s) a) := by
  have d : Ev (r.D^2 < 1/10) := by ugrow [raw.D]
  filter_upwards [ha.small hc, d, θ_slope s ha hc] with _ h d g
  rw [Real.norm_eq_abs, abs_le] at h
  by_contra! l
  have t : 0 ≤ a^2 + r.D^2 := by positivity
  rarith [t*l, g.1, h.1*h.2, d]

omit [Scale] [Rig] [Room] in
lemma mean {g : ℝ → ℝ} {x y : ℝ} (d : ∀ t ∈ uIcc x y, DifferentiableAt ℝ g t) :
    ∃ t ∈ uIcc x y, g x - g y = deriv g t * (x - y) := by
  have aux {x y} (h : x < y) (d : ∀ t ∈ uIcc x y, DifferentiableAt ℝ g t) :
      ∃ t ∈ uIcc x y, g y - g x = deriv g t * (y - x) := by
    rw [uIcc_of_le h.le] at *
    obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope g h
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
    exact ⟨t,Ioo_subset_Icc_self ht, (div_eq_iff (sub_pos.mpr h).ne').mp e.symm⟩
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨t,b,e⟩ := aux h d
    exact ⟨t,b,by rarith [e]⟩
  · exact ⟨x,left_mem_uIcc, by simp⟩
  · rw [uIcc_comm] at d ⊢
    exact aux h d

lemma θ_mean (s : End) (ha : In c a) (hb : In c a') (hc : c ≤ 8 := by norm_num) :
    ∃ t : Hy ℝ, Ev (t ∈ uIcc a a') ∧ Ev (θ s a - θ s a' = deriv (θ s) t * (a-a')) := by
  have g : Ev (∀ t ∈ uIcc a a', DifferentiableAt ℝ (θ s) t) := by
    rw [ev_forall]; intro t
    rw [ev_imp]; intro ht
    exact θ_dif s (ha.interval hb ht) hc
  obtain ⟨t,e⟩ := ev_exists.mp (g.mono mean)
  exact ⟨t,ev_and.mp e⟩

lemma θ_barrier (s : End) (ha : In c a) (hb : In c a') (hc : c ≤ 8 := by norm_num) :
    Ev (a' ≤ a → a - a' ≤ θ s a - θ s a') := by
  obtain ⟨t,ht,g⟩ := θ_mean s ha hb hc
  filter_upwards [g, θ_lo s (ha.interval hb ht) hc] with _ g l h
  rarith [g,l*h]

lemma θ_reflect (s : End) (ha : In c a) (hb : In c a') {d : Cut} (h : Gap d (θ s a) (θ s a'))
    (hc : c ≤ 8 := by norm_num) : Gap d a a' := by
  obtain ⟨t,ht,g⟩ := θ_mean s ha hb hc
  exact h.smaller (by vgrow [g, θ_lo s (ha.interval hb ht) hc])

/-- Far from the bottleneck. -/
def Far (s : End) (a : Hy ℝ) := Clear (signed s a)

omit [Scale] [Rig] [Room] in
lemma Far.clear {s : End} (h : Far s a) : Clear (signed s a) := h

omit [Scale] [Rig] [Room] in
lemma Far.unit {s : End} (h : Far s a) : a ≐[Y] 1 := by
  have g := h.clear.unit
  cases s <;> simp only [signed] at g <;> ugrow [g]

omit [Scale] [Rig] [Room] in
lemma Far.halo {s : End} (h : Far s a) (g : a' ≈₀ a) : Far s a' :=
  h.clear.of_halo (by cases s; exact g; exact g.neg)

lemma plot_θ {s : End} (ha : In c a) (far : Far s a) (hc : c ≤ 8 := by norm_num) :
    Plot 8 a (θ s) (θ s a) := by
  obtain ⟨x,hx,i,g⟩ := ha.shadow
  have h : Ev (r.base.win.onClock s (0 * 1) x) :=
    filter_all _ => by
      rw [zero_mul]
      exact ⟨⟨le_rfl, (¡raw.pinned).valid.chart.bound.le⟩, ¡(i.base hc),
        .inr ¡(far.halo g.symm).clear.pos⟩
  let σ : Hy ℝ := r.D
  have t : Ev (Tendsto @σ (onFiber YY) (𝓝 0)) := fiber_zero.mpr raw.D
  have p : Ev (∀ᶠ i in onFiber YY, 0 ≤ @σ i) := (opening.mono le_of_lt).fiber _
  let G : Hy (ℝ × ℝ × ℝ → ℝ) :=
    fun z => r.cell.chart.clock s (r.D * z.2.1) z.2.2
  let G₀ : Hy (ℝ × ℝ × ℝ → ℝ) :=
    fun z => r.base.chart.clock s (0 * z.2.1) z.2.2
  have ht : Ev (TendsCAt 8 (onFiber YY) @G G₀ (0,1,x)) :=
    filter_all _ => (¡raw.cell).chart.clock ¡t ¡p zero_lt_one ¡h
  have e := Plot.fiber (hx.map fun x => ((0:ℝ),(1:ℝ),x))
    (raw.std_base.map fun b (z : ℝ × ℝ × ℝ) => b.chart.clock s (0 * z.2.1) z.2.2) ht
  have k := ((Plot.zero).pair ((Plot.const (.const _)).pair (Plot.id i.lim 8))).andThen e
  apply Plot.image
  refine (k.source g).congr ?_
  intro y _
  exact filter_all _ => by dsimp [G,θ]; rw [mul_one]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
