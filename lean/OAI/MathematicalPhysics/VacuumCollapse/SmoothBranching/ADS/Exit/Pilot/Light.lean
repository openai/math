module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot.Room
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Panel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Formula of the exit chart and panel geometry

Here is the real-variable expression for our exit chart as a function
of the model, margin and field. It interpolates an explicit null-frame
formula with the required sleeve map near the early cuts, and with
an inversion formula near the spatial center.

We set up geometric estimates and the environments in which we'll
be using it:

* `Light`: panels for work with the cone formula. Flexible about
  parameters.
* `Conic`: more particularly the near-cone panels with their
  specified parameters.
* `Body`: isotropic panels; still light if clear of the center.

The panel conditions are unaffected by raising the order in the
environment. Everything works with finite fixed jet orders, on
whole monads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Cartan Sec Rate

/-! ### Chart formulas -/

def cut (a s : ℝ) := Real.smoothTransition (9 - ((s-1)/a)^2)

theorem cut_one {a s} (ha : 0 < a) (hs : |s-1| ≤ 2*a) : cut a s = 1 := by
  have h : |(s-1)/a| ≤ 2 := by rwa [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact Real.smoothTransition.one_of_one_le (by nlinarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2])

theorem cut_zero {a s} (ha : 0 < a) (hs : 3*a ≤ |s-1|) : cut a s = 0 := by
  have h : 3 ≤ |(s-1)/a| := by rwa [abs_div, abs_of_pos ha, le_div_iff₀ ha]
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs ((s-1)/a)])

theorem cut_cd (a) {k : ℕ∞ω} (hk : k ≤ ∞) : ContDiff ℝ k (cut a) :=
  (Real.smoothTransition.contDiff.of_le hk).comp
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const a).pow 2))

def centerCut (q : ℝ) := Real.smoothTransition (2 - 100*q)

theorem centerCut_one {q} (h : q ≤ 1/100) : centerCut q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem centerCut_zero {q} (h : 2/100 ≤ q) : centerCut q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem centerCut_cd : ContDiff ℝ ∞ centerCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

namespace Place

variable (l : Sleeve) (a : ℝ) (f : Rig)

/-- Compact point for the main branch. -/
def pos (p : V 4) := (f.cal l).pos (l.view p)

def target (p : V 4) :=
  let c := l.view p
  c 0 • (f.cal l).L f c + (1/2 : ℝ) • (f.cal l).vel c - (f.cal l).N f c

def dir (p : V 4) :=
  dualMap f (pos l f p) (middle (target l f p))

def alpha (p : V 4) :=
  (target l f p - solder f (pos l f p) (dir l f p)) 1

def beta (p : V 4) :=
  let H := dir l f p;
  -(1/2 * pair (second f (pos l f p) H H) ((f.cal l).vel (l.view p)))

def den (p : V 4) :=
  (f.cal l).lam (l.view p) * (rad (sp p) + 1/2 * Panel.scale l p) + alpha l f p

def step (p : V 4) :=
  let k := (den l f p)⁻¹
  (k * (1 - k * beta l f p)) • dir l f p

/-- Displacement, patched near the sleeve. -/
def patch (p : V 4) :=
  step l f p +
    cut a (l.view p 0) • ((l.entry p - pos l f p) - step l f p)

/-- Placement in the cone branch. -/
def cone (p : V 4) :=
  pos l f p + patch l a f p

/-- Time with origin chosen for inversion. -/
def T (p : V 4) := p 0 - l.early + 1

def sq (p : V 4) := sp p ⬝ᵥ sp p

theorem sq_eq (p : V 4) : sq p = rad (sp p)^2 := (rad_sq ..).symm

def ratio (p : V 4) := sq p * ((T l p)^2)⁻¹

def D (p : V 4) := (T l p)^2 - sq p

/-- Inversion coordinate. -/
def invert (p : V 4) := (2 * (D l p)⁻¹) • tx (-(T l p)) (sp p)

/-- Placement near the spatial center. -/
def center (p : V 4) :=
  let tip := (f.cal l).pos Lace.pole
  tip + ((f.cal l).lam Lace.pole)⁻¹ •
    dualMap f tip ((f.cal l).alignment *ᵥ invert l p)

end Place

/-- The proposed exit chart. Model enters only via sleeve. -/
def chart : Pilot := fun m a f p =>
  Place.cone m.sl a f p +
    centerCut (Place.ratio m.sl p) • (Place.center m.sl f p - Place.cone m.sl a f p)

section

variable {m : Model} {p : V 4}

theorem chart_cone (h : 2/100 ≤ Place.ratio m.sl p) (a f) :
    chart m a f p = Place.cone m.sl a f p := by
  rw [chart, centerCut_zero h, zero_smul, add_zero]

theorem chart_center (h : Place.ratio m.sl p ≤ 1/100) (a f) :
    chart m a f p = Place.center m.sl f p := by
  rw [chart, centerCut_one h, one_smul, add_sub_cancel]

theorem Place.cone_entry {l : Sleeve} {a : ℝ} (ha : 0 < a)
    (h : |l.view p 0 - 1| ≤ 2*a) (f) : Place.cone l a f p = l.entry p := by
  rw [Place.cone, Place.patch, cut_one ha h, one_smul, add_sub_cancel, add_sub_cancel]

end

/-! ### Generic through-point estimates -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : Env} {y : Hy (V 4)}

private theorem mvt {x y : V 4} {f : V 4 → E}
    (hc : ∀ z ∈ Metric.closedBall x ‖y-x‖, ContDiffAt ℝ 1 f z) :
    ∃ z ∈ Metric.closedBall x ‖y-x‖,
      ‖f y - f x‖ ≤ ‖fderiv ℝ f z‖ * ‖y - x‖ := by
  have hx := Metric.mem_closedBall_self (x := x) (norm_nonneg (y-x))
  have hy : y ∈ Metric.closedBall x ‖y-x‖ := by rw [Metric.mem_closedBall, dist_eq_norm]
  have cd : ContinuousOn (fun z => ‖fderiv ℝ f z‖) (Metric.closedBall x ‖y-x‖) := fun z hz =>
    ((hc z hz).fderiv_right (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨z, hz, max⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨x, hx⟩ cd
  exact ⟨z, hz, (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hc t ht).differentiableAt one_ne_zero) (fun _ ht => max ht) hx hy⟩

/-- On the monad; ordinary bound after accounting for the magnitude. -/
def Plain (e : Env) (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop :=
  ∀ y : Hy (V 4), e.Nbh y → AllJetAt .base A f y

namespace Plain

variable {f : Hy (V 4 → E)} {A : Hy ℝ}

theorem small (h : Plain e f A) (ha : Ev (A ≠ 0)) (hy : e.Nbh y) :
    ‖f y - f e.x‖ ≺ A := by
  have nbh (z : Hy (V 4)) (hz : Ev (z ∈ Metric.closedBall e.x ‖y-e.x‖)) : e.Nbh z := by
    have g : Ev (‖z-e.x‖ ≤ ‖y-e.x‖) := hz.mono fun h => by rw [← dist_eq_norm]; exact h
    unfold Env.Nbh at hy ⊢
    ugrow [g, hy]
  have cd : Ev (∀ z ∈ Metric.closedBall e.x ‖y-e.x‖, ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => by
      simpa only [Nat.cast_one] using (h z (nbh z hz) 1).cd
  have q : Ev (∃ z ∈ Metric.closedBall e.x ‖y-e.x‖,
      ‖f y - f e.x‖ ≤ ‖fderiv ℝ f z‖ * ‖y-e.x‖) :=
    cd.mono fun hc => mvt hc
  obtain ⟨z, hz⟩ := ev_exists.mp q
  obtain ⟨mem, le⟩ := ev_and.mp hz
  have b := ((h z (nbh z mem) 1).fderiv (k := 0)).val
  unfold Env.Nbh at hy
  ugrow [le, hy, b, ha]

theorem micro (h : Plain e f 1) (hy : e.Nbh y) : ‖f y - f e.x‖ ≺ 1 :=
  h.small (.of_forall one_ne_zero) hy

theorem val (h : Plain e f A) (hy : e.Nbh y) : ‖f y‖ ≲ A := by
  ugrow [(h y hy 0).val]

theorem mono {B : Hy ℝ} (h : Plain e f A) (le : A ≲ B) : Plain e f B :=
  fun y hy => (h y hy).mono (by ugrow [le])

theorem unit (h : Plain e f 1) : Plain e f (e.amount 1) := by
  simpa only [Env.amount_one] using h

theorem at_R (h : Plain e f e.z.R) : Plain e f (e.amount R) :=
  h.mono (by ugrow [e.amount_r])

theorem at_U (h : Plain e f e.u) : Plain e f (e.amount U) := by
  simpa only [Env.amount_u] using h

variable {r : Rate}

def toSec (h : Plain e f (e.amount r)) : Sec e E :=
  build (fun y hy => (h y hy _).mono_budget (Budget.base_le _))

theorem cost (h : Plain e f (e.amount r)) : h.toSec ◁ r :=
  costs_build _

theorem scale {f : Hy (V 4 → ℝ)} (h : Plain e f (e.amount r))
    (hx : Ev (0 < f e.x)) (lo : e.amount r ≲ f e.x) : Scale h.toSec r := by
  have hn : Ev (e.amount r ≠ 0) := (e.amount_pos r).mono fun h => h.ne'
  exact ⟨h.cost, fun {y} hy => show Ev (0 < f y) from by ugrow [h.small hn hy, lo, hx],
    fun {y} hy => show f y ≐ _ from by ugrow [h.small hn hy, lo, h.val hy]⟩

end Plain

/-! ### Time-space section -/

namespace Sec

variable {r : Rate}

def pairOf (x : Sec e E) (y : Sec e F) : Sec e (E × F) :=
  ⟨fun t => (x.run t, y.run t), fun hy => (x.good hy).prodMk (y.good hy)⟩

theorem Costs.pairOf {x : Sec e E} {y : Sec e F}
    (hx : x ◁ r) (hy : y ◁ r) : pairOf x y ◁ r :=
  ⟨fun h => (hx.jet h).prodMk (hy.jet h)⟩

def box (a : Sec e ℝ) (x : Sec e (V 3)) : Sec e (V 4) :=
  fixed (txCLE 3).toContinuousLinearMap ◆ pairOf a x

theorem Costs.box {a : Sec e ℝ} {x : Sec e (V 3)}
    (ha : a ◁ r) (hx : x ◁ r) : box a x ◁ r :=
  (ha.pairOf hx).map _

variable (a b c : Sec e ℝ) (x z : Sec e (V 3))

@[simp] theorem box_run [UIdx] (t : V 4) : (box a x).run t = tx (a.run t) (x.run t) := rfl

theorem box_add : box (a+b) (x+z) = box a x + box b z := ext_run fun _ => tx_add ..
theorem box_sub : box (a-b) (x-z) = box a x - box b z := ext_run fun _ => tx_sub ..
theorem box_smul : box (c*a) (c•x) = c • box a x := ext_run fun _ => tx_smul ..

theorem ix_box : fixed (ix 0) ◆ box a x = a := rfl
theorem sp_box : fixed (spCLM 3) ◆ box a x = x := rfl

private theorem pair_sum (u : Sec e E) (v : Sec e F) :
    fixed (ContinuousLinearMap.inl ℝ E F) ◆ u +
      fixed (ContinuousLinearMap.inr ℝ E F) ◆ v = pairOf u v := by
  apply ext_run
  intro _ t
  change (u.run t, (0:F)) + ((0:E), v.run t) = (_, _)
  simp

@[gcongr] theorem Matches.pairOf {u u' : Sec e E} {v v' : Sec e F}
    (h : u ≗ u') (k : v ≗ v') : pairOf u v ≗ pairOf u' v' := by
  rw [← pair_sum, ← pair_sum]
  gcongr

@[gcongr] theorem Matches.box {a b : Sec e ℝ} {x y : Sec e (V 3)}
    (h : a ≗ b) (k : x ≗ y) : box a x ≗ box b y :=
  (h.pairOf k).map _

end Sec

/-! ### Environment conditions -/

namespace Env

variable (e : Env)

def guide : Hy (V 4 → V 4) := Panel.out e.l e.z.R e.u ∘ e.p

def arcs := e.m.Arcs e.δ

def IsPanel : Prop := Ev (e.p = Panel.into e.l e.z.R e.u)

def IsIso : Prop := Ev (e.p = fun y => e.z.R • y)

theorem a_pos : 0 < e.a := div_pos e.pad.pos (by norm_num)
theorem a_small : e.a < 1/640 := by unfold a padding; linarith [e.pad.small]
theorem a_eq : e.δ = 64 * e.a := by unfold a padding; ring

end Env

structure Light (e : Env) : Prop where
  normal : Panel.Normal (e.guide e.x)
  guide : Plain e e.guide 1
  arc : Close e.arcs (e.l.view (e.p e.x))
  quiet : 1 ≺ e.u → e.m.quiet = true

structure Conic (e : Env) : Prop extends Light e where
  panel : e.IsPanel
  fast : e.u ≺ e.z.R

structure Body (e : Env) : Prop where
  iso : e.IsIso
  range : Panel.Range e.l e.z.R (e.p e.x)
  scale : Ev (e.u = Panel.scale e.l (e.p e.x))
  far : e.z.R ≲ e.u
  quiet : e.m.quiet = true
  arc : e.z.R ≲ rad (sp (e.p e.x)) → Close e.arcs (e.l.view (e.p e.x))

theorem Light.up (l : Light e) (h : e.Extra) : Light (e.up h) := { l with }
theorem Conic.up (c : Conic e) (h : e.Extra) : Conic (e.up h) :=
  ⟨c.toLight.up h, c.panel, c.fast⟩
theorem Body.up (b : Body e) (h : e.Extra) : Body (e.up h) := { b with }

private theorem normal_congr {x y : Hy (V 4)} (h : Panel.Normal x) (eq : Ev (y = x)) :
    Panel.Normal y := by
  obtain ⟨q, ht, hx, hx'⟩ := h
  exact ⟨q, ht, hx, Tendsto.congr' (eq.mono fun h => h.symm) hx'⟩

theorem Env.IsPanel.guide_id (hp : e.IsPanel) : Ev (e.guide = id) := by
  filter_upwards [hp, e.z.positive, e.pos] with i h hr hu
  rw [guide, h]
  exact funext (Panel.out_into e.l hr.ne' hu.ne')

theorem conic (hp : e.IsPanel) (hn : Panel.Normal e.x) (hf : e.u ≺ e.z.R)
    (ha : Close e.arcs (e.l.view (e.p e.x))) (hq : 1 ≺ e.u → e.m.quiet = true) :
    Conic e := by
  refine ⟨⟨normal_congr hn (hp.guide_id.mono fun h => congrFun h _), ?_, ha, hq⟩, hp, hf⟩
  intro y hy
  exact ((hn.move hy).jet fun _ _ _ => contDiffAt_id).congr
    (hp.guide_id.mono fun h => Eventually.of_forall (congrFun h))

private theorem Body.base (b : Body e) : Ev (e.x = e.z.R⁻¹ • e.p e.x) := by
  filter_upwards [b.iso, e.z.positive] with i hi hr
  rw [hi, inv_smul_smul₀ hr.ne']

theorem Body.overlap (b : Body e) (far : e.z.R ≲ rad (sp (e.p e.x))) : Light e := by
  have hl : Panel.Light e.l e.z.R (e.p e.x) := ⟨b.range, far⟩
  refine ⟨normal_congr hl.normal ?_, ?_, b.arc far, fun _ => b.quiet⟩
  · filter_upwards [b.scale, b.range.scale_pos] with i h hs
    rw [Env.guide, h, Function.comp_apply, Panel.out_eq_center _ _ hs.ne']
  · intro y hy
    have w : Panel.Window e.l e.z.R e.u y :=
      ⟨(normal_congr hl.normal_body b.base).move hy, e.z.positive, e.pos, e.lower, e.upper⟩
    exact (w.jet_out_body b.far).congr
      (b.iso.mono fun h => Eventually.of_forall fun z => by rw [Env.guide, h]; rfl)

/-! ### Light sections -/

theorem Env.into_guide (e : Env) :
    Ev (∀ t, Panel.into e.l e.z.R e.u (e.guide t) = e.p t) := by
  filter_upwards [e.z.positive, e.pos] with i hr hu
  exact fun t => Panel.into_out _ hr.ne' hu.ne' _

namespace Light

section

variable (l : Light e)
include l

theorem window (hy : e.Nbh y) :
    Panel.Window e.l e.z.R e.u (e.guide y) :=
  ⟨l.normal.move (l.guide.micro hy), e.z.positive, e.pos, e.lower, e.upper⟩

theorem space (hy : e.Nbh y) : Ev (sp (e.p y) ≠ 0) := by
  filter_upwards [(l.window hy).clear, e.into_guide] with i w h
  rw [← h]
  exact w.space_into _

theorem time (hy : e.Nbh y) : Ev (0 < Panel.scale e.l (e.p y)) := by
  filter_upwards [(l.window hy).clear, e.into_guide] with i w h
  rw [← h]
  exact w.pos_into _

private theorem plain {A : Hy ℝ} (f : V 4 → E)
    (j : ∀ t : Hy (V 4), Panel.Window e.l e.z.R e.u t →
      AllJetAt .base A (f ∘ Panel.into e.l e.z.R e.u) t) :
    Plain e (f ∘ e.p) A := by
  intro y hy
  exact ((l.guide y hy).comp_left (j _ (l.window hy))).congr
    (e.into_guide.mono fun h => Eventually.of_forall fun t => congrArg f (h t).symm)

theorem plain_v : Plain e (Panel.scale e.l ∘ e.p) e.u :=
  l.plain _ fun _ w => w.jet_scale

theorem plain_r : Plain e (fun y => rad (sp (e.p y))) e.z.R :=
  l.plain (fun p => rad (sp p)) fun _ w => w.jet_rad

theorem plain_ω : Plain e (angle ∘ e.p) 1 :=
  l.plain _ fun _ w => w.jet_angle

theorem plain_view : Plain e (e.l.view ∘ e.p) 1 :=
  l.plain _ fun _ w => w.jet_view

private theorem v_lo : e.amount U ≲ Panel.scale e.l (e.p e.x) := by
  have b := (l.plain (fun p => (Panel.scale e.l p)⁻¹) fun _ w => w.jet_scale_inv).val e.here
  simp only [Function.comp_apply] at b
  simp only [Env.amount_u]
  ugrow [b, l.time e.here, e.pos]

private theorem r_pos : Ev (0 < rad (sp (e.p e.x))) :=
  (l.space e.here).mono fun h => rad_pos_iff.mpr h

private theorem r_lo : e.amount R ≲ rad (sp (e.p e.x)) := by
  have b := (l.plain (fun p => (rad (sp p))⁻¹) fun _ w => w.jet_rad_inv).val e.here
  simp only [Function.comp_apply] at b
  ugrow [b, e.amount_r, e.z.positive, l.r_pos]

end

variable (l : Light e)

def r := l.plain_r.at_R.toSec
def v := l.plain_v.at_U.toSec
def «ω» := l.plain_ω.unit.toSec

theorem scale_r : Scale l.r R := l.plain_r.at_R.scale l.r_pos l.r_lo
theorem scale_v : Scale l.v U := l.plain_v.at_U.scale (l.time e.here) l.v_lo
theorem cost_r : l.r ◁ R := l.scale_r.costs
theorem cost_v : l.v ◁ U := l.scale_v.costs
theorem cost_ω : l.ω ◁ 1 := l.plain_ω.unit.cost

def z := l.scale_r.inv
def s := l.scale_v.inv

theorem scale_z : Scale l.z Z := l.scale_r.scale_inv
theorem scale_s : Scale l.s S := l.scale_v.scale_inv
theorem cost_z : l.z ◁ Z := l.scale_z.costs
theorem cost_s : l.s ◁ S := l.scale_s.costs

theorem r_z : l.r * l.z ≗ 1 := l.scale_r.mul_inv
theorem z_r : l.z * l.r ≗ 1 := l.scale_r.inv_mul
theorem v_s : l.v * l.s ≗ 1 := l.scale_v.mul_inv
theorem s_v : l.s * l.v ≗ 1 := l.scale_v.inv_mul

/-- Direction components. -/
def w (i : Fin 3) := fixed (ix i) ◆ l.ω
theorem cost_w (i : Fin 3) : l.w i ◁ 1 := l.cost_ω.map _

def c : Station e e.arcs where
  pos := box l.s l.ω
  costs := l.plain_view.unit.cost
  close hy := l.arc.move (l.plain_view.micro hy)

theorem c_time : fixed (ix 0) ◆ l.c.pos = l.s := rfl
theorem c_space : fixed (spCLM 3) ◆ l.c.pos = l.ω := rfl

theorem unit (hy : e.Nbh y) : Ev (rad (l.ω.run y) = 1) :=
  (l.space hy).mono fun h => rad_dir h

section
variable [UIdx] (t : V 4)
theorem r_run : l.r.run t = rad (sp (e.p t)) := rfl
theorem z_run : l.z.run t = (l.r.run t)⁻¹ := rfl
theorem v_run : l.v.run t = Panel.scale e.l (e.p t) := rfl
theorem s_run : l.s.run t = (l.v.run t)⁻¹ := rfl
theorem ω_run : l.ω.run t = angle (e.p t) := rfl
theorem c_run : l.c.pos.run t = e.l.view (e.p t) := rfl
end

theorem arc_near :
    ∃ q ∈ e.arcs, ∀ y : Hy (V 4), e.Nbh y → Near (𝓝 q) (l.c.pos.run y) := by
  obtain ⟨q, hq, h⟩ := close_iff_near.mp l.arc
  exact ⟨q, hq, fun _ hy => near_move h (l.plain_view.micro hy)⟩

theorem plain_s : Plain e l.s.run 1 :=
  fun y hy => (l.plain_view y hy).apply 0

theorem plain_cut : Plain e (cut e.a ∘ l.s.run) 1 := by
  obtain ⟨q, _, h⟩ := l.arc_near
  intro y hy
  have hs : Near (𝓝 (q 0)) (l.s.run y) := (h y hy).map (continuous_apply 0).continuousAt
  exact (l.plain_s y hy).comp_left (.of_near (cut_cd _ le_rfl).contDiffAt hs)

def gate := l.plain_cut.unit.toSec

theorem cost_gate : l.gate ◁ 1 := l.plain_cut.unit.cost

structure NearStart : Prop where
  near : ∃ q ∈ e.arcs, |q 0 - 1| ≤ 4*e.a ∧
    ∀ y : Hy (V 4), e.Nbh y → Near (𝓝 q) (l.c.pos.run y)

structure Away : Prop where
  sep {y : Hy (V 4)} : e.Nbh y → Ev (3*e.a < |l.s.run y - 1|)

theorem dichotomy : l.NearStart ∨ l.Away := by
  obtain ⟨q, hq, h⟩ := l.arc_near
  rcases le_or_gt |q 0 - 1| (4*e.a) with hs | hs
  · exact .inl ⟨q, hq, hs, h⟩

  · have g : ∀ᶠ t : V 4 in 𝓝 q, 3*e.a < |t 0 - 1| :=
      (((continuous_apply 0).sub continuous_const).abs).continuousAt.eventually
        (lt_mem_nhds <| by dsimp; linarith [e.a_pos])
    exact .inr ⟨fun hy => (h _ hy).ev g⟩

variable {l}

theorem Away.closed (ha : l.Away) (hy : e.Nbh y) :
    Ev (l.gate.run y = 0) :=
  (ha.sep hy).mono fun h => cut_zero e.a_pos h.le

theorem Away.patch (ha : l.Away) (hy : e.Nbh y) :
    Ev (Place.patch e.l e.a e.f (e.p y) = Place.step e.l e.f (e.p y)) := by
  filter_upwards [ha.closed hy] with i hi
  change cut e.a (e.l.view (e.p y) 0) = 0 at hi
  rw [Place.patch, hi, zero_smul, add_zero]

variable (l)

theorem small_s (long : 1 ≺ e.u) (hy : e.Nbh y) : l.s.run y ≺ 1 := by
  simp only [s_run]
  have b := l.scale_v.size hy
  simp only [Env.amount_u] at b
  ugrow [b, long]

theorem away_long (long : 1 ≺ e.u) : l.Away := by
  refine ⟨fun {y} hy => ?_⟩
  have h : Near (𝓝 0) (l.s.run y) := near_zero_iff.mpr (by ugrow [l.small_s long hy])
  exact h.ev ((continuous_id.sub continuous_const).abs.continuousAt.eventually
    (lt_mem_nhds (by dsimp; rw [zero_sub, abs_neg, abs_one]; linarith [e.a_small])))

end Light

/-! ### Scale factors -/

namespace Env
variable (e : Env)

theorem big_price : ‖e.z.R‖ ≲[e.z.cheap] e.amount Rate.R := by ugrow [e.amount_r]
theorem time_price : ‖e.u‖ ≲[e.z.cheap] e.amount Rate.U := by
  simp only [Env.amount_u]; ugrow []

def big := Sec.constant e.big_price
def time := Sec.constant e.time_price

theorem scale_big : Scale e.big R :=
  ⟨costs_constant _, fun _ => e.z.positive,
    fun _ => show e.z.R ≐ _ from by ugrow [e.amount_r]⟩

theorem scale_time : Scale e.time U :=
  ⟨costs_constant _, fun _ => e.pos, fun _ => by simp only [Env.amount_u]; exact .rfl⟩

def ds := e.scale_big.inv
def dt := e.scale_time.inv

theorem cost_ds : e.ds ◁ Z := e.scale_big.costs_inv
theorem cost_dt : e.dt ◁ S := e.scale_time.costs_inv

end Env

namespace Light

/-- Angular direction in lace coordinate space. -/
def radial (l : Light e) := box 0 l.ω

theorem radial_sum (l : Light e) : l.radial = ∑ i : Fin 3, l.w i • axis i.succ := by
  rw [← axis_sum l.radial, Fin.sum_univ_succ, radial, ix_box, zero_smul, zero_add]
  rfl

end Light

namespace Conic

variable (C : Conic e)
include C

theorem clear (hy : e.Nbh y) : Ev (Panel.Clear e.z.R e.u y) := by
  filter_upwards [C.panel.guide_id, (C.window hy).clear] with i h hc
  rwa [h] at hc

theorem ratio_big (hy : e.Nbh y) :
    Ev (0 < Place.T e.l (e.p y) ∧ 2/100 < Place.ratio e.l (e.p y)) := by
  let ρ : Hy ℝ := rad (sp (e.p y))
  let v := (Panel.scale e.l (e.p y) : Hy ℝ)
  have hp : Ev (0 < ρ) := C.scale_r.pos hy
  have hv : Ev (0 < v) := C.scale_v.pos hy
  have bv : v ≐ e.amount U := C.scale_v.size hy
  have br : ρ ≐ e.amount R := C.scale_r.size hy
  simp only [Env.amount_u] at bv
  have h : Ev (v < ρ) := by ugrow [bv, br, C.fast, e.amount_r, hp]
  filter_upwards [h, hp, hv] with i h hr hv
  have eq : Place.T e.l (e.p y) = v + ρ := by
    unfold Place.T v Panel.scale slip ρ
    ring
  rw [Place.ratio, Place.sq_eq, eq]
  refine ⟨by linarith, ?_⟩
  rw [← div_eq_mul_inv, lt_div_iff₀ (sq_pos_of_pos (add_pos hv hr))]
  change _ < ρ ^ 2
  nlinarith

theorem chart_eq (hy : e.Nbh y) :
    Ev (chart e.m e.a e.f (e.p y) = Place.cone e.l e.a e.f (e.p y)) :=
  (C.ratio_big hy).mono fun h => chart_cone h.2.le ..

/-! ### Column derivatives -/

variable (h : e.Extra)

theorem dt_c :
    e.dt • del 0 (C.up h).c.pos ≗ (-(C.s^2)) • axis 0 := by
  apply Matches.of_exact
  intro y hy
  filter_upwards [C.clear hy, C.panel] with i ha hp
  change e.u⁻¹ • pd 0 (e.l.view ∘ e.p) y =
    (-((e.l.view (e.p y) 0)^2)) • (Pi.single 0 1 : V 4)
  rw [hp, ha.pd_zero_view_into, inv_smul_smul₀ ha.U_pos.ne']

theorem ds_c (j : Fin 3) :
    e.ds • del j.succ (C.up h).c.pos ≗
      C.z • (axis j.succ - C.w j • C.radial) := by
  apply Matches.of_exact
  intro y hy
  filter_upwards [C.clear hy, C.panel] with i ha hp
  change e.z.R⁻¹ • pd j.succ (e.l.view ∘ e.p) y =
    (rad (sp (e.p y)))⁻¹ • (Pi.single j.succ 1 - angle (e.p y) j • tx 0 (angle (e.p y)))
  rw [hp, ha.pd_succ_view_into, Panel.rad_into _ ha.R_pos, Panel.angle_into _ ha.R_pos,
    smul_smul, mul_inv, ← tx_single_succ]
  congr 1
  rw [← tx_smul, ← tx_sub, mul_zero, sub_zero]

theorem dt_v :
    e.dt * del 0 (C.up h).v ≗ 1 := by
  apply Matches.of_exact
  intro y hy
  filter_upwards [C.clear hy, C.panel] with i ha hp
  change e.u⁻¹ * pd 0 (Panel.scale e.l ∘ e.p) y = 1
  rw [hp, ha.pd_zero_comp _ (Panel.diff_scale _ (ha.space_into _)),
    Panel.pd_zero_scale _ (ha.space_into _), smul_eq_mul, mul_one, inv_mul_cancel₀ ha.U_pos.ne']

theorem ds_v (j : Fin 3) :
    e.ds * del j.succ (C.up h).v ≗ 0 := by
  apply Matches.of_exact
  intro y hy
  filter_upwards [C.panel] with i hp
  change e.z.R⁻¹ * pd j.succ (Panel.scale e.l ∘ e.p) y = 0
  have eq : Panel.scale e.l ∘ e.p = fun t => e.u * t 0 := by
    rw [hp]
    exact funext fun _ => Panel.scale_into ..
  rw [eq, pd_const_mul, pd_proj, ite_eq_right (Ne.symm j.succ_ne_zero), mul_zero, mul_zero]

theorem dt_r :
    e.dt * del 0 (C.up h).r ≗ 0 := by
  apply Matches.of_exact
  intro y hy
  filter_upwards [C.clear hy, C.panel] with i ha hp
  change e.u⁻¹ * pd 0 ((fun p => rad (sp p)) ∘ e.p) y = 0
  rw [hp, ha.pd_zero_comp _ (Panel.diff_rad (ha.space_into _)),
    Panel.pd_zero_rad (ha.space_into _), smul_zero, mul_zero]

theorem ds_r (j : Fin 3) :
    e.ds * del j.succ (C.up h).r ≗ C.w j := by
  apply Matches.of_exact
  intro y hy
  filter_upwards [C.clear hy, C.panel] with i ha hp
  change e.z.R⁻¹ * pd j.succ (fun p => rad (sp (e.p p))) y = angle (e.p y) j
  have eq : (fun p => rad (sp (e.p p))) = fun p => e.z.R * rad (sp p) := by
    rw [hp]
    exact funext fun _ => Panel.rad_into _ ha.R_pos ..
  rw [eq, pd_const_mul, inv_mul_cancel_left₀ ha.R_pos.ne', Panel.pd_succ_rad ha.space,
    hp, Panel.angle_into _ ha.R_pos]

end Conic

/-! ### Inversion -/

def lor : V 4 →L[ℝ] V 4 →L[ℝ] ℝ :=
  CL₂ (LinearMap.mk₂ ℝ (bil (eta 4)) (bil_add_left _) (bil_smul_left _)
    (bil_add_right _) (fun _ _ _ => bil_smul_right ..))

def dotCL {n : ℕ} : V n →L[ℝ] V n →L[ℝ] ℝ :=
  CL₂ (LinearMap.mk₂ ℝ dotProduct add_dotProduct smul_dotProduct
    dotProduct_add (fun _ _ _ => dotProduct_smul ..))

namespace Place

variable {l : Sleeve} {p : V 4} {k : ℕ∞ω}

theorem cd_T : ContDiffAt ℝ k (T l) p :=
  ((contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const).add contDiffAt_const

theorem cd_sq : ContDiffAt ℝ k sq p :=
  contDiff_sp.contDiffAt.dotProduct contDiff_sp.contDiffAt

theorem cd_ratio (h : T l p ≠ 0) : ContDiffAt ℝ k (ratio l) p :=
  cd_sq.mul ((cd_T.pow 2).inv (pow_ne_zero _ h))

theorem cd_D : ContDiffAt ℝ k (D l) p :=
  (cd_T.pow 2).sub cd_sq

def num (l : Sleeve) (p : V 4) := tx (-(T l p)) (sp p)

theorem cd_num : ContDiffAt ℝ k (num l) p := cd_T.neg.tx contDiff_sp.contDiffAt

theorem cd_invert (h : D l p ≠ 0) : ContDiffAt ℝ k (invert l) p :=
  (contDiffAt_const.mul (cd_D.inv h)).smul cd_num

theorem num_bil : bil (eta 4) (num l p) (num l p) = - D l p := by
  rw [num, bil_eta_tx]
  unfold D sq
  ring

private theorem invert_eq : invert l = (fun q => (2 * (D l q)⁻¹) • num l q) := rfl

theorem invert_bil (h : D l p ≠ 0) :
    bil (eta 4) (invert l p) (invert l p) = -(4 * (D l p)⁻¹) := by
  rw [invert_eq, bil_smul_left, bil_smul_right, num_bil]
  field_simp
  ring

private theorem pd_num (i : Fin 4) :
    pd i (num l) p =
      tx (-((Pi.single i 1 : V 4) 0)) (sp (Pi.single i 1)) := by
  have h : DifferentiableAt ℝ (T l) p := cd_T.differentiableAt one_ne_zero
  rw [show num l = fun q => tx (-(T l q)) (sp q) from rfl,
    pd_tx h.fun_neg (differentiable_sp p), pd_fun_neg, pd_sp]
  unfold T
  rw [pd_add_const, pd_sub_const, pd_proj, Pi.single_apply]

private theorem pd_num_pair (i j : Fin 4) :
    bil (eta 4) (pd i (num l) p) (pd j (num l) p) = eta 4 i j := by
  rw [pd_num, pd_num, bil_eta_tx, neg_mul_neg, ← bil_eta, bil_single]

private theorem pd_D (i : Fin 4) :
    pd i (D l) p = -(2 * bil (eta 4) (num l p) (pd i (num l) p)) := by
  have he : D l = fun q => -(lor (num l q) (num l q)) :=
    funext fun _ => (neg_eq_iff_eq_neg.mp num_bil.symm)
  have h : DifferentiableAt ℝ (num l) p := cd_num.differentiableAt one_ne_zero
  rw [he, pd_fun_neg, pd_bilinear lor h h]
  rw [two_mul]
  exact congrArg _ (congrArg₂ _ (bil_comm (isSymm_eta _) ..) rfl)

private theorem pd_invert (h : D l p ≠ 0) (i : Fin 4) :
    (1/2 * D l p) • pd i (invert l) p =
      (2 * (D l p)⁻¹ * bil (eta 4) (num l p) (pd i (num l) p)) • num l p +
        pd i (num l) p := by
  have hd : DifferentiableAt ℝ (D l) p := cd_D.differentiableAt one_ne_zero
  have hs : DifferentiableAt ℝ (fun q => 2 * (D l q)⁻¹) p :=
    (differentiableAt_const _).mul (hd.inv h)
  have hn : DifferentiableAt ℝ (num l) p := cd_num.differentiableAt one_ne_zero
  rw [invert_eq, pd_fun_smul hs hn, pd_const_mul, Panel.pd_inv _ hd h, pd_D,
    smul_add, smul_smul, smul_smul]
  rw [show 1/2 * D l p * (2 * (D l p)⁻¹) = 1 by field_simp, one_smul]
  congr 2
  field_simp

theorem pd_invert_pair (h : D l p ≠ 0) (i j : Fin 4) :
    bil (eta 4) ((1/2 * D l p) • pd i (invert l) p)
      ((1/2 * D l p) • pd j (invert l) p) = eta 4 i j := by
  simp only [pd_invert h, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    num_bil]
  rw [pd_num_pair, bil_comm (isSymm_eta _) (pd i _ _)]
  field_simp
  ring

end Place

theorem pd_iso {R : ℝ} {f : V 4 → E} {x : V 4}
    (hr : R ≠ 0) (hf : DifferentiableAt ℝ f (R • x)) (i : Fin 4) :
    R⁻¹ • pd i (f ∘ (fun y => R • y)) x = pd i f (R • x) := by
  have hi : DifferentiableAt ℝ (fun y => R • y) x :=
    differentiableAt_id.const_smul R
  have pi : pd i (fun y => R • y) x = R • Pi.single i 1 := by
    rw [← pd_id (x := x)]
    exact pd_fun_const_smul (f := id) R
  rw [pd_comp hf hi, pi, map_smul, inv_smul_smul₀ hr]
  rfl

/-! ### Body sections -/

namespace Body

variable (b : Body e)

section
include b

theorem amount : e.amount S ≐ e.amount Z := by
  simp only [S, Z, Env.amount_inv, Env.amount_u]
  ugrow [e.upper, b.far, e.amount_r]

theorem cost_s {x : Sec e E} (hx : x ◁ S) : x ◁ Z :=
  hx.adapt (by ugrow [b.amount])

theorem long : 1 ≺ e.u := by ugrow [b.range.large, b.far]

theorem plain_p : Plain e e.p e.z.R := by
  intro y hy
  have hx : ‖e.x‖ ≲ 1 := by
    have h : Ev (‖e.x‖ = ‖e.z.R⁻¹ • e.p e.x‖) := b.base.mono fun h => congrArg _ h
    ugrow [h, b.range.normalized]

  have t : Ev (‖y‖ ≤ ‖y - e.x‖ + ‖e.x‖) :=
    Eventually.of_forall fun _ => by simpa only [sub_add_cancel] using norm_add_le (y - e.x) e.x
  unfold Env.Nbh at hy
  have i : AllJetAt .base 1 id y := AllJetAt.id (by ugrow [t, hy, hx])
  exact ((i.const_smul (c := e.z.R) .rfl).mono (by ugrow [])).congr
    (b.iso.mono fun h => Eventually.of_forall (congrFun h))

theorem plain_T : Plain e (Place.T e.l ∘ e.p) (e.amount R) := by
  intro y hy
  exact (((b.plain_p.at_R y hy).apply 0).sub (.const (by ugrow [e.amount_r, b.range.large]))).add
    (.const (by ugrow [e.amount_r, b.range.large]))

theorem plain_sp : Plain e (sp ∘ e.p) (e.amount R) :=
  fun y hy => (b.plain_p.at_R y hy).map (spCLM 3)

theorem plain_sq : Plain e (Place.sq ∘ e.p) (e.amount (R*R)) := by
  intro y hy
  exact (((b.plain_sp y hy).map dotCL).clm_apply (b.plain_sp y hy)).mono
    (by ugrow [e.amount_mul R R])

theorem plain_D : Plain e (Place.D e.l ∘ e.p) (e.amount (R*R)) := by
  intro y hy
  simp only [Function.comp_def, Place.D, sq]
  exact (((b.plain_T y hy).mul (b.plain_T y hy)).mono (by ugrow [e.amount_mul R R])).sub
    (b.plain_sq y hy)

private theorem lower_T : Ev (e.u ≤ Place.T e.l (e.p e.x)) := by
  filter_upwards [b.scale] with i hi
  rw [hi]
  unfold Place.T Panel.scale slip
  linarith [rad_nonneg (sp (e.p e.x))]

private theorem lower_D : Ev (e.u ^ 2 ≤ Place.D e.l (e.p e.x)) := by
  filter_upwards [b.scale, e.pos] with i hi hu
  have eq : Place.T e.l (e.p e.x) = e.u + rad (sp (e.p e.x)) := by
    rw [hi]
    unfold Place.T Panel.scale slip
    ring
  rw [Place.D, Place.sq_eq, eq]
  nlinarith [rad_nonneg (sp (e.p e.x))]

end

def T := b.plain_T.toSec
def D := b.plain_D.toSec
def num := box (-b.T) b.plain_sp.toSec

theorem scale_T : Scale b.T R :=
  b.plain_T.scale (by simp only [Function.comp_apply]; ugrow [b.lower_T, e.pos])
    (by simp only [Function.comp_apply]; ugrow [b.lower_T, e.pos, b.far, e.amount_r])

theorem scale_D : Scale b.D (R*R) :=
  b.plain_D.scale (by simp only [Function.comp_apply]; ugrow [b.lower_D, e.pos])
    (by simp only [Function.comp_apply]; ugrow [b.lower_D, e.pos, b.far, e.amount_r, e.amount_mul R R])

theorem cost_num : b.num ◁ R := b.plain_T.cost.neg.box b.plain_sp.cost

def invD := b.scale_D.inv

theorem cost_invD : b.invD ◁ Z*Z := b.scale_D.costs_inv

def image := (2 * b.invD) • b.num

theorem cost_image : b.image ◁ Z :=
  ((show (2 : Sec e ℝ) ◁ 1 from Costs.fixed _).mul b.cost_invD).smul b.cost_num

theorem T_run [UIdx] (t) : b.T.run t = Place.T e.l (e.p t) := rfl
theorem D_run [UIdx] (t) : b.D.run t = Place.D e.l (e.p t) := rfl
theorem invD_run [UIdx] (t) : b.invD.run t = (b.D.run t)⁻¹ := rfl
theorem image_run [UIdx] (t) : b.image.run t = Place.invert e.l (e.p t) := rfl

theorem image_pair : fixed lor ◆ b.image ◆ b.image ≗ -(4 * b.invD) :=
  .of_exact fun _ hy => (b.scale_D.nz hy).mono fun h => Place.invert_bil h

def column (h : e.Extra) (i : Fin 4) :=
  (e.half * b.D) • e.ds • del i (b.up h).image

theorem cost_column (h : e.Extra) (i : Fin 4) : b.column h i ◁ 1 :=
  (e.cost_half.mul b.plain_D.cost).smul (e.cost_ds.smul ((b.up h).cost_image.del i))

theorem column_pair (h : e.Extra) (i j : Fin 4) :
    fixed lor ◆ b.column h i ◆ b.column h j ≗ fixed (eta 4 i j) := by
  apply Matches.of_exact
  intro t ht
  filter_upwards [b.iso, e.z.positive, b.scale_D.nz ht] with u hi hr hd
  change Place.D e.l (e.p t) ≠ 0 at hd
  have eq (k) :
      (b.column h k).run t =
        (1/2 * Place.D e.l (e.p t)) • pd k (Place.invert e.l) (e.p t) := by
    change (1/2 * Place.D e.l (e.p t)) •
      e.z.R⁻¹ • pd k (Place.invert e.l ∘ e.p) t = _
    rw [hi] at hd ⊢
    rw [pd_iso hr.ne' ((Place.cd_invert hd).differentiableAt one_ne_zero)]
  rw [act_run, act_run, eq, eq]
  exact Place.pd_invert_pair hd i j

include b

theorem plain_ratio : Plain e (Place.ratio e.l ∘ e.p) 1 := by
  intro t ht
  simp only [Function.comp_def, Place.ratio, sq, mul_inv]
  intro n
  have size : ((Place.T e.l ∘ e.p) t) ≐ e.amount R := b.scale_T.size ht
  have v := jet_inv (b.plain_T t ht n) (e.amount_pos R) (by ugrow [size])
  exact ((b.plain_sq t ht n).mul (v.mul v (.const n)) (.const n)).mono
    (by ugrow [e.amount_mul R R])

theorem plain_cut : Plain e (centerCut ∘ Place.ratio e.l ∘ e.p) 1 := by
  intro t ht
  let x : Hy ℝ := Place.ratio e.l (e.p t)
  obtain ⟨B, hB⟩ := bound_one_iff.mp (show ‖x‖ ≲ 1 from b.plain_ratio.val ht)
  have mem : Ev (x ∈ Metric.closedBall 0 B) :=
    hB.mono fun hh => Metric.mem_closedBall.mpr (by simpa using hh)
  obtain ⟨x₀, _, hx⟩ := near_of_isCompact (isCompact_closedBall ..) mem
  exact (b.plain_ratio t ht).comp_left (.of_near centerCut_cd.contDiffAt hx)

def gate := b.plain_cut.unit.toSec

theorem cost_gate : b.gate ◁ 1 := b.plain_cut.unit.cost

def Center (e : Env) : Prop :=
  ∀ y : Hy (V 4), e.Nbh y → Ev (Place.ratio e.l (e.p y) < 1/100)

theorem dichotomy : Center e ∨ Light e := by
  by_cases h : e.z.R ≲ rad (sp (e.p e.x))
  · exact .inr (b.overlap h)
  left
  let f : Hy (V 4 → ℝ) := Place.ratio e.l ∘ e.p
  have ht : Place.T e.l (e.p e.x) ≐ e.amount R := b.scale_T.size e.here
  have small : f e.x ≺ 1 := by
    simp only [f, Function.comp_apply, Place.ratio, Place.sq_eq]
    ugrow [ht, h, e.amount_r]
  intro y hy
  have hn : Near (𝓝 0) (f y) :=
    near_move (near_zero_iff.mpr small) (b.plain_ratio.micro hy)
  exact hn.ev (gt_mem_nhds (by norm_num))

end Body

/-! ### Overlap formula -/

private theorem invert_light {l : Sleeve} {p : V 4} (hv : 0 < Panel.scale l p) :
    Place.invert l p =
      (Panel.scale l p)⁻¹ • tx (-1) (angle p) +
      (rad (sp p) + 1/2 * Panel.scale l p)⁻¹ • (1/2 : ℝ) • tx (-1) (-angle p) := by
  let v := Panel.scale l p
  let r := rad (sp p)
  change Place.invert l p = v⁻¹ • _ + (r + 1/2 * v)⁻¹ • _
  change 0 < v at hv
  have ht : Place.T l p = r + v := by unfold Place.T v Panel.scale slip r; ring
  have hd : Place.D l p = 2 * v * (r + 1/2 * v) := by
    rw [Place.D, ht, Place.sq_eq]
    unfold r
    ring
  have hx : sp p = r • angle p := (rad_smul_dir _).symm
  have hr : 0 ≤ r := rad_nonneg _
  rw [Place.invert, ht, hd, hx]
  simp only [← tx_smul, ← tx_add]
  congr 1
  · field_simp
    ring
  · simp only [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    field_simp
    ring

theorem Env.scale_half (e : Env) : Scale e.half 1 :=
  ⟨e.cost_half, fun _ => .of_forall (by simp), fun _ => by
    simp only [Env.half_run, Env.amount_one]; ugrow []⟩

namespace Light
variable (l : Light e)

/-- Radius plus half retarded scale. -/
def length := l.r + e.half * l.v

theorem scale_length : Scale l.length R :=
  l.scale_r.add_smaller (e.scale_half.mul l.scale_v)

def k₀ := l.scale_length.inv
theorem cost_k₀ : l.k₀ ◁ Z := l.scale_length.costs_inv

end Light

theorem Body.overlap_image (b : Body e) (l : Light e) :
    b.image ≗ l.s • box (-1) l.ω + l.k₀ • e.half • box (-1) (-l.ω) :=
  .of_exact fun _ hy => (l.time hy).mono fun hv => invert_light hv

/-! ### Near-start geometry -/

namespace Env

variable (e : Env)

def collar := e.l.Collar e.δ

private theorem open_collar : IsOpen e.collar := by
  have c : Continuous zed := (continuous_rad.comp continuous_sp).sub continuous_const
  exact (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
    (isOpen_lt c.abs continuous_const)

theorem actual_collar {x : Hy (V 4)} (hx : Close e.collar x) : Ev (x ∈ e.collar) := by
  obtain ⟨q, hq, h⟩ := close_iff_near.mp hx
  exact h.ev (e.open_collar.mem_nhds hq)

def map : Local e e.collar 4 (V 4) where
  run := e.l.map
  jet hx := by
    obtain ⟨q, hq, h⟩ := close_iff_near.mp hx
    exact .of_near ((e.pad.sleeve hq).2.2.1.cd_map.of_le e.low) h

def factor : Local e e.collar 4 ℝ where
  run := e.l.factor
  jet hx := by
    obtain ⟨q, hq, h⟩ := close_iff_near.mp hx
    exact .of_near ((e.pad.sleeve hq).2.2.1.cd_factor.of_le e.low) h

def place (q : Station e e.collar) : Seat e where
  pos := e.map.eval q
  costs := e.map.costs q
  close hy := by
    obtain ⟨t, ht, h⟩ := close_iff_near.mp (q.close hy)
    obtain ⟨hi, he, hg, -⟩ := e.pad.sleeve ht
    exact close_iff_near.mpr ⟨e.l.map t, ⟨hi, he⟩, h.map hg.cd_map.continuousAt⟩

theorem place_gauge (q : Station e e.collar) (hy : e.Nbh y) :
    Ev ((e.factor.eval q).run y * (e.place q).Ω.run y = zed (q.pos.run y)) := by
  filter_upwards [e.actual_collar (q.close hy), e.blend.sleeve] with i hc hs
  exact (hs (q.pos.run y) ⟨hc.1.trans e.pad.lt, hc.2.trans e.pad.lt⟩).1.scale

end Env

theorem Sec.Scale.of_near {u : Sec e ℝ} (hu : u ◁ 1)
    (near : ∀ y : Hy (V 4), e.Nbh y → ∃ t : ℝ, 0 < t ∧ Near (𝓝 t) (u.run y)) :
    Scale u 1 := by
  refine ⟨hu, ?_, ?_⟩
  · intro y hy
    obtain ⟨t, ht, h⟩ := near y hy
    exact h.ev (lt_mem_nhds ht)
  · intro y hy
    obtain ⟨t, ht, h⟩ := near y hy
    simp only [near_nhds_iff, Real.dist_eq] at h
    simp only [Env.amount_one]
    ugrow [h, ht]

theorem Env.scale_factor (e : Env) (q : Station e e.collar) :
    Scale (e.factor.eval q) 1 := by
  refine .of_near (e.factor.costs q) ?_
  intro y hy
  obtain ⟨t, ht, h⟩ := close_iff_near.mp (q.close hy)
  have g := (e.pad.sleeve ht).2.2.1
  exact ⟨_, g.pos, h.map g.cd_factor.continuousAt⟩

namespace Light

variable (l : Light e)

def q := box (fixed (e.l.early - 1) + l.v) l.ω

theorem cost_radial : l.radial ◁ 1 := Costs.zero.box l.cost_ω

theorem q_run [UIdx] (t : V 4) : l.q.run t = tx (slip (e.p t)) (l.ω.run t) := by
  have h : e.l.early - 1 + Panel.scale e.l (e.p t) = slip (e.p t) := by
    unfold Panel.scale; ring
  rw [← h]
  rfl

theorem q_ret [UIdx] (t : V 4) :
    l.q.run t = tx (e.l.ret (l.s.run t)) (l.ω.run t) := by
  rw [s_run, Sleeve.ret, inv_inv]
  rfl

private theorem ret_gap {s : ℝ} (h : |s-1| ≤ 4*e.a) :
    0 < s ∧ |e.l.ret s - e.l.early| < e.δ/2 := by
  have sp : 0 < s := by linarith [(abs_le.mp h).1, e.a_small]
  refine ⟨sp, ?_⟩
  have eq : e.l.ret s - e.l.early = -(s-1) / s := by
    unfold Sleeve.ret; field_simp; ring
  rw [eq, abs_div, abs_neg, abs_of_pos sp, div_lt_iff₀ sp, e.a_eq]
  have sh : 1/2 < s := by linarith [(abs_le.mp h).1, e.a_small]
  nlinarith [e.a_pos]

private theorem cont_ret (l : Sleeve) {s : ℝ} (h : 0 < s) :
    ContinuousAt l.ret s :=
  continuousAt_const.add (continuousAt_id.inv₀ h.ne')

namespace NearStart
variable {l} (h : l.NearStart)

section
include h

theorem scale_s : Scale l.s 1 := by
  obtain ⟨c, _, hgap, hc⟩ := h.near
  exact .of_near l.cost_s.weaken fun y hy =>
    ⟨_, (ret_gap hgap).1, (hc y hy).map (continuous_apply 0).continuousAt⟩

theorem limited : e.u ≲ 1 := by
  have a := l.scale_s.size e.here
  have b := h.scale_s.size e.here
  simp only [S, Env.amount_inv, Env.amount_u] at a
  simp only [Env.amount_one] at b
  ugrow [a,b]

theorem cost_v : l.v ◁ 1 :=
  l.cost_v.adapt (by simp only [Env.amount_u, Env.amount_one]; ugrow [h.limited])

theorem gap (hy : e.Nbh y) : Ev (|e.l.ret (l.s.run y) - e.l.early| < e.δ/2) := by
  obtain ⟨c, _, hgap, hc⟩ := h.near
  obtain ⟨pos, g⟩ := ret_gap hgap
  have hs : Near (𝓝 (c 0)) (l.s.run y) := (hc y hy).map (continuous_apply 0).continuousAt
  exact hs.ev (((cont_ret e.l pos).sub continuousAt_const).abs.eventually (gt_mem_nhds g))

theorem close (hy : e.Nbh y) : Close e.collar (l.q.run y) := by
  obtain ⟨c, _, hgap, hc⟩ := h.near
  obtain ⟨pos, g⟩ := ret_gap hgap
  refine close_iff_near.mpr ⟨tx (e.l.ret (c 0)) (sp c), ?_, ?_⟩
  · have hs : Near (𝓝 (rad (sp c))) (rad (l.ω.run y)) :=
      (hc y hy).map (continuous_rad.comp continuous_sp).continuousAt
    have h1 : rad (sp c) = 1 :=
      tendsto_nhds_unique hs (tendsto_const_nhds.congr' ((l.unit hy).mono fun h => h.symm))
    refine ⟨g.trans (by linarith [e.pad.pos]), ?_⟩
    rw [zed, sp_tx, h1, sub_self, abs_zero]
    exact e.pad.pos
  · simp only [q_ret]
    have ht : ContinuousAt (fun t => tx (e.l.ret (t 0)) (sp t)) c :=
      ((cont_ret _ pos).comp (f := fun t : V 4 => t 0) (continuous_apply 0).continuousAt).tx continuous_sp.continuousAt
    exact (hc y hy).map ht

end

/-- Plot point on scri. -/
def start : Station e e.collar :=
  ⟨l.q, ((Costs.fixed _).add h.cost_v).box l.cost_ω, h.close⟩

/-- Plot point used in sleeve entry. -/
def finish := h.start.shift (l.cost_z.smul l.cost_radial).step

theorem finish_eq [UIdx] (t : V 4) :
    h.finish.pos.run t =
    plot (slip (e.p t)) (rad (sp (e.p t)))⁻¹ (sp (e.p t)) := by
  change l.q.run t + l.z.run t • tx 0 (l.ω.run t) = _
  rw [q_run, z_run, r_run, ← tx_smul, ← tx_add, mul_zero, add_zero, plot, add_smul, one_smul]
  rfl

theorem finish_z (hy : e.Nbh y) :
    Ev (zed (h.finish.pos.run y) = l.z.run y) := by
  filter_upwards [l.scale_z.pos hy, l.unit hy] with i hp hu
  rw [h.finish_eq, plot, zed, sp_tx, rad_smul]
  change |1 + l.z.run y| * rad (l.ω.run y) - 1 = _
  rw [abs_of_pos (by linarith), hu, mul_one, add_sub_cancel_left]

theorem finish_place [UIdx] (t : V 4) :
    (e.place h.finish).pos.run t = e.l.entry (e.p t) :=
  congrArg e.l.map (h.finish_eq t)

include h in
theorem finish_collar (hy : e.Nbh y) :
    Ev (plot (slip (e.p y)) (rad (sp (e.p y)))⁻¹ (sp (e.p y)) ∈ e.collar) := by
  simpa only [finish_eq] using e.actual_collar (h.finish.close hy)

end NearStart

end Light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot
