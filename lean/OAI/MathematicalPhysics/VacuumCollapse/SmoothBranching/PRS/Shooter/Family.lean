module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksShooterSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Aim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Across
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The matched radial family

PRS I.B and I.C, SB Ra.

We prove analyticity on amplitude arcs, set up and check the
family for the staircase construction, and conclude `shooting`.
For analyticity near the horizon we use the nonlinear phase chart
to give exact analytic expressions, jointly in amplitude and powers
of the potential (`extension`). See `Pair.Arc` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Sphere.Shooting.Normed Spec.Tempo

section

open Sphere Sphere.Shooting

open Sphere.Radial Pair.Arc Probe

namespace Expansion
open scoped DecArith RealArith

/-! ## Tools for holomorphic extension -/

abbrev ball (a r : ℝ) := Metric.ball (a:ℂ) r

theorem center {r : ℝ} (hr : 0 < r) (a : ℝ) : (a:ℂ) ∈ ball a r := Metric.mem_ball_self hr

section

variable {U V W X Y : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [TopologicalSpace Y]

theorem identity [CompleteSpace U] {a r : ℝ} (hr : 0 < r) {f g : ℂ → U}
    (df : ∀ b ∈ ball a r, DifferentiableAt ℂ f b)
    (dg : ∀ b ∈ ball a r, DifferentiableAt ℂ g b)
    (eq : ∀ b : ℝ, (b:ℂ) ∈ ball a r → f b = g b) : EqOn f g (ball a r) := by
  refine (DifferentiableOn.analyticOnNhd
    (fun b h => (df b h).differentiableWithinAt) Metric.isOpen_ball
    ).eqOn_of_preconnected_of_frequently_eq (DifferentiableOn.analyticOnNhd
      (fun b h => (dg b h).differentiableWithinAt) Metric.isOpen_ball)
      (convex_ball ..).isPreconnected (center hr a) ?_
  have c := Complex.continuous_ofReal.continuousAt (x := a)
  have t : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] ↑a) :=
    c.continuousWithinAt.tendsto_nhdsWithin fun _ h => fun e => h (Complex.ofReal_injective e)
  exact t.frequently (Eventually.frequently
    (eventually_of_mem (mem_nhdsWithin_of_mem_nhds (c (Metric.ball_mem_nhds _ hr))) eq))

/-- Complex differentiable in first variable, jointly continuous. -/
structure Mixed (f : U → X → V) (a : U) (x : X) : Prop where
  diff : DifferentiableAt ℂ (fun b => f b x) a
  cont : ContinuousAt (Function.uncurry f) (a,x)

namespace Mixed

variable {a : U} {x : X} {f : U → X → V}

theorem hol {g : U → V} (d : DifferentiableAt ℂ g a) : Mixed (fun b _ => g b) a x :=
  ⟨d,d.continuousAt.comp continuousAt_fst⟩

theorem pure {g : X → V} (c : ContinuousAt g x) : Mixed (fun _ => g) a x :=
  ⟨differentiableAt_const _, c.comp continuousAt_snd⟩

theorem const (v : V) : Mixed (fun _ _ => v) a x := pure continuousAt_const

theorem bind {g : X → Y} {F : V → Y → W} (m : Mixed f a x)
    (c : ContinuousAt g x) (h : Mixed F (f a x) (g x)) :
    Mixed (fun u t => F (f u t) (g t)) a x :=
  ⟨h.diff.comp (f := fun u => f u x) _ m.diff,
   h.cont.comp_of_eq (m.cont.prodMk (c.comp continuousAt_snd)) rfl⟩

theorem map {F : V → W} (m : Mixed f a x) (d : DifferentiableAt ℂ F (f a x)) :
    Mixed (fun u t => F (f u t)) a x :=
  m.bind continuousAt_id (hol d)

theorem pair {g : U → X → W} (m : Mixed f a x) (n : Mixed g a x) :
    Mixed (fun u t => (f u t, g u t)) a x :=
  ⟨m.diff.prodMk n.diff,m.cont.prodMk n.cont⟩

variable {g : U → X → V × W}

theorem fst (m : Mixed g a x) : Mixed (fun u t => (g u t).1) a x := ⟨m.diff.fst,m.cont.fst⟩

theorem snd (m : Mixed g a x) : Mixed (fun u t => (g u t).2) a x := ⟨m.diff.snd,m.cont.snd⟩

variable {r s : U → X → ℂ}

theorem add (m : Mixed r a x) (n : Mixed s a x) :
    Mixed (fun u t => r u t + s u t) a x :=
  ⟨m.diff.add n.diff, m.cont.add n.cont⟩

theorem mul (m : Mixed r a x) (n : Mixed s a x) :
    Mixed (fun u t => r u t * s u t) a x :=
  ⟨m.diff.mul n.diff, m.cont.mul n.cont⟩

theorem smul (m : Mixed r a x) (n : Mixed f a x) :
    Mixed (fun u t => r u t • f u t) a x :=
  ⟨m.diff.smul n.diff, m.cont.smul n.cont⟩

theorem inv (m : Mixed r a x) (h : r a x ≠ 0) :
    Mixed (fun u t => (r u t)⁻¹) a x :=
  ⟨m.diff.inv h, m.cont.inv₀ h⟩

theorem neg (m : Mixed r a x) :
    Mixed (fun u t => -r u t) a x :=
  ⟨m.diff.neg, m.cont.neg⟩

theorem cpow (m : Mixed r a x) (n : Mixed s a x) (h : r a x ∈ Complex.slitPlane) :
    Mixed (fun u t => r u t ^ s u t) a x :=
  ⟨m.diff.cpow n.diff h, m.cont.cpow n.cont h⟩

theorem div (m : Mixed r a x) (n : Mixed s a x) (h : s a x ≠ 0) :
    Mixed (fun u t => r u t / s u t) a x :=
  by simp only [div_eq_mul_inv]; exact m.mul (n.inv h)

end Mixed
end

/-! ## Primary data at positive depth -/

def metric (p : Plane) (x : ℝ) := Seed.column (base.yin p x) (base.incoming p (base.yin p x))

def gas (p : Plane) (x : ℝ) := Seed.gas (base.incoming p) (base.yin p x)

/-- Collar point at depth `x`, with anchor depth `d`. -/
structure Slice (p : Plane) (d x : ℝ) : Prop where
  anchor : Anchor p d
  pos : 0 < x
  bound : x ≤ d

variable {p : Plane} {d x e : ℝ}

namespace Slice

variable (h : Slice p d x)
include h

theorem within : base.yin p x ∈ Icc (base.yin p d) (base.c p) :=
  h.anchor.fromDepth ⟨h.pos.le,h.bound⟩

theorem profile : Profile (launch x p) (base.yin p x) (hit p) (dark d p) :=
  h.anchor.profile h.within

theorem pt : base.incoming p (base.yin p x) = (launch x p).o :=
  (h.anchor.lip _ h.within).point

theorem q : (launch x p).o.q = -x :=
  h.pt ▸ (h.anchor.clear.success.yin_spec h.pos.le).2

theorem ne : (launch x p).o.q ≠ 0 :=
  h.q.symm ▸ neg_ne_zero.mpr h.pos.ne'

theorem line : Line (base.incoming p) (base.yin p x) (launch x p) :=
  ⟨(h.anchor.clear.success.run h.within.2).ray,h.pt,h.profile.good⟩

theorem col : metric p x = Seed.column (base.yin p x) (launch x p).o := by rw [metric,h.pt]

theorem Y : ((hit p).1:ℂ) - (project (launch x p)).Y = base.yin p x := by
  have e := h.profile.stable.Y_bar
  rw [projected_bar] at e
  rw [h.profile.y_eq,Complex.ofReal_sub,ofReal_full e.symm]

end Slice

/-! ## Phase at a small positive depth

We will obtain its holomorphic extension by writing it as an
integral of an expression in the metric and gas.
-/

open MeasureTheory

/-- Packet moment at a fixed depth. -/
def moment (r : ℂ) (f : ℝ → ℂ) : Mass :=
  ∫ t in band.lo..band.hi,
    (Complex.exp r ^ 2 * (((band.proj t:ℝ):ℂ) * f (band.proj t)^2)) • dirac (band.proj t)

theorem moment_eq (r : ℝ) {f : ℝ → ℂ} {a : Packet} (eq : ∀ t : band.S, f t = a t) :
    moment r f = pour (dens r a) := by
  rw [moment,pour_eq]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [eq]
  change _ = (↑(Real.exp r ^ 2 * ((band.proj t:ℝ) * (a (band.proj t))^2)) : ℂ) • _
  push_cast
  rfl

theorem moment_diff {r : ℂ → ℂ} {f : ℂ → ℝ → ℂ} {a : ℂ}
    (h : ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ r b ∧ ∀ t, Mixed f b t) :
    DifferentiableAt ℂ (fun b => moment (r b) (f b)) a := by
  obtain ⟨s,hs,o,m⟩ := mem_nhds_iff.mp h
  unfold moment
  let q (t : ℝ) : ℝ := band.proj t
  let integrand (b : ℂ) (t : ℝ) :=
    (Complex.exp (r b) ^ 2 * ((q t : ℂ) * f b (q t)^2)) • dirac (q t)
  have cq : Continuous q := continuous_subtype_val.comp band.cp
  have mix (b) (hb : b ∈ s) (t : ℝ) : Mixed integrand b t := by
    have mf := (Mixed.hol differentiableAt_id).bind (cq.continuousAt (x := t)) ((hs hb).2 (q t))
    refine ((Mixed.hol ((hs hb).1.cexp.pow 2)).mul
      ((Mixed.pure (Complex.continuous_ofReal.comp cq).continuousAt).mul ?_)).smul
      (Mixed.pure (dirac_cd.continuous.comp cq).continuousAt)
    exact mf.map (F := fun z => z^2) (differentiableAt_id.pow 2)
  exact (Holo.interval (g := integrand) o
    (fun x hx => (mix _ hx.1 _).cont.continuousWithinAt)
    (fun t _ b hb => (mix _ hb _).diff.differentiableWithinAt)).differentiableAt (o.mem_nhds m)

/-- Anchor data as functions of complex amplitude. The two packets
are evaluated at velocity variable determined by energy and branch; we store three
components for value and gas derivatives. -/
structure Port where
  d : ℝ
  col : ℂ → Seed.M
  tr : ℂ → ℝ → Seed.G
  tl : ℂ → ℝ → Seed.G

variable {a : ℝ}

namespace Port

variable (P : Port)

structure Good (z : ℂ) : Prop where
  col : DifferentiableAt ℂ P.col z
  tr : ∀ e, Mixed P.tr z e
  tl : ∀ e, Mixed P.tl z e

structure Reads (a : ℝ) (p : Plane) : Prop where
  anchor : Anchor p P.d
  col : P.col a = metric p P.d
  tr : ∀ e, P.tr a e = gas p P.d (plus (-P.d) e)
  tl : ∀ e, P.tl a e = gas p P.d |minus (-P.d) e|

def phase (z : ℂ) : Phase :=
  ((-P.d,moment (P.col z).2.1.1 (fun e => (P.tl z e).1)),
    1 + 2*P.d*(P.col z).2.1.2,moment (P.col z).2.1.1 (fun e => (P.tr z e).1))

variable {P}

theorem diff {z : ℂ} (h : ∀ᶠ b in 𝓝 z, P.Good b) :
    DifferentiableAt ℂ P.phase z :=
  ((differentiableAt_const _).prodMk (moment_diff (h.mono fun _ m =>
    ⟨m.col.snd.fst.fst, fun e => (m.tl e).fst⟩))).prodMk
    (((differentiableAt_const _).add
      ((differentiableAt_const _).mul h.self_of_nhds.col.snd.fst.snd)).prodMk
      (moment_diff (h.mono fun _ m => ⟨m.col.snd.fst.fst,fun e => (m.tr e).fst⟩)))

/-- Discriminant root (positive on the energy strip in our use). -/
def root (P : Port) (e : ℝ) : ℂ := disc (-P.d) e

/-- Jet of the transverse packet at the anchor. -/
def wake (P : Port) (z : ℂ) (e : ℝ) : Jet :=
  ((P.tr z e).1,(P.tr z e).2.2 / P.root e)

/-- Jet of the tail packet at the anchor. -/
def dusk (P : Port) (z : ℂ) (e : ℝ) : Jet :=
  ((P.tl z e).1,(P.tl z e).2.2 / -P.root e)

namespace Reads

variable (h : P.Reads a p)
include h

theorem slice : Slice p P.d P.d := ⟨h.anchor,h.anchor.pos,le_rfl⟩

theorem met : P.col a = Seed.column (base.yin p P.d) (launch P.d p).o :=
  h.col.trans h.slice.col

theorem phase : P.phase a = project (launch P.d p) := by
  rw [Port.phase,h.met,project,Point.x,Point.p,h.slice.q,Seed.column]
  unfold State.ρ State.τ
  refine Prod.ext (Prod.ext (Complex.ofReal_neg _).symm ?_) (Prod.ext ?_ ?_)
  · dsimp only
    refine moment_eq _ fun e => ?_
    rw [h.tl,gas,Seed.gas,h.slice.pt]
    dsimp only
    rw [← h.slice.q,h.slice.profile.ok.minus_val]
  · dsimp only
    push_cast
    ring
  · dsimp only
    refine moment_eq _ fun e => ?_
    rw [h.tr,gas,Seed.gas,h.slice.pt]
    dsimp only
    rw [← h.slice.q,h.slice.profile.ok.plus_val]

theorem stable : (P.phase a).Stable := h.phase.symm ▸ h.slice.profile.stable

theorem root_ne (he : e ∈ strip) : P.root e ≠ 0 := by
  rw [Port.root,← h.slice.q]
  exact_mod_cast (disc_pos (strip_sq he h.slice.profile.good)).ne'

theorem wake (he : e ∈ strip) : P.wake a e = jet (launch P.d p).a e := by
  rw [Port.wake,h.tr,gas,← h.slice.q]
  refine Prod.ext (congrArg Complex.ofReal (h.slice.line.valA he)) ?_
  dsimp only
  rw [h.slice.line.zA he,h.slice.q]
  exact mul_div_cancel_left₀ _ (h.root_ne he)

theorem dusk (he : e ∈ strip) : P.dusk a e = jet (launch P.d p).b e := by
  rw [Port.dusk,h.tl,gas,← h.slice.q]
  refine Prod.ext (congrArg Complex.ofReal (h.slice.line.valB h.slice.ne he)) ?_
  dsimp only
  rw [h.slice.line.zB h.slice.ne he,h.slice.q]
  exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr (h.root_ne he))

end Reads

theorem Good.jets {z : ℂ} (h : P.Good z) (n : P.root e ≠ 0) :
    Mixed P.wake z e ∧ Mixed P.dusk z e := by
  have r : ContinuousAt P.root e := Complex.continuous_ofReal.continuousAt.comp
    (((continuousAt_id.pow 2).add continuousAt_const).sqrt)
  exact ⟨(h.tr e).fst.pair ((h.tr e).snd.snd.div (Mixed.pure r) n),
    (h.tl e).fst.pair ((h.tl e).snd.snd.div (Mixed.pure r.neg) (neg_ne_zero.mpr n))⟩

end Port

/-! ## Analytic phase invariants -/

/-- Invariants at complex amplitude: endpoint and tail measure,
horizon position and log-radius, and the energy jets of the
invariant packets. `Reads` means they're the actual data at a
real parameter; `Good` over an open set gives analytic dependence on amplitude,
with joint continuity where energy also varies; `Cut` means the
jets are zero on the unoccupied margins of the energy strip. -/
structure Cache where
  d : ℝ
  ν : ℂ → Mass
  η : ℂ → Mass
  y : ℂ → ℂ
  r : ℂ → ℂ
  front : ℂ → ℝ → Jet
  back : ℂ → ℝ → Jet

namespace Cache

variable (C : Cache)

def speed (z : ℂ) : ℂ := (1 - C.ν z 1)⁻¹

structure Good (z : ℂ) : Prop where
  fair : Phase.Fair (C.ν z)
  ν : DifferentiableAt ℂ C.ν z
  η : DifferentiableAt ℂ C.η z
  y : DifferentiableAt ℂ C.y z
  r : DifferentiableAt ℂ C.r z
  front : ∀ e ∈ strip, Mixed C.front z e
  back : ∀ e ∈ strip, Mixed C.back z e

def Cut (z : ℂ) := ∀ e ∈ strip, e ∉ shell → C.front z e = 0 ∧ C.back z e = 0

structure Reads (a : ℝ) (p : Plane) : Prop where
  anchor : Anchor p C.d
  ν : C.ν a = goal p
  η : C.η a = mol (dark C.d p)
  y : C.y a = (hit p).1
  r : C.r a = (hit p).2.1
  front : ∀ e ∈ strip, C.front a e = jet (hit p).2.2 e
  back : ∀ e ∈ strip, C.back a e = jet (dark C.d p) e

variable {C}

theorem Good.speed {z} (h : C.Good z) : DifferentiableAt ℂ C.speed z :=
  ((differentiableAt_const _).sub (h.ν.clm_apply (differentiableAt_const _))).inv h.fair.right_ne

theorem Reads.speed (h : C.Reads a p) : C.speed a = (hit p).p := by
  rw [Cache.speed,h.ν,goal,(hit p).vol,Head.p,Complex.ofReal_inv]

theorem cut_zero {w : Packet} (hs : Soft w) (hn : Nice w)
    (h : occ w ⊆ shell) (he : e ∉ shell) : jet w e = 0 := by
  have z : band.lift w e = 0 := not_ne_iff.mp (fun b => he (h b))
  have m : IsLocalMin (band.lift w) e := Eventually.of_forall fun t =>
    show band.lift w e ≤ band.lift w t by rw [z]; exact hn.lift t
  rw [jet,(hs.diff e).hasDerivAt.ofReal_comp.deriv,m.deriv_eq_zero,z,Complex.ofReal_zero]
  rfl

theorem Reads.cut [Primaries] (h : C.Reads a p) : C.Cut a := by
  intro e he n
  rw [h.front e he,h.back e he]
  have k := h.anchor.clear
  exact ⟨cut_zero k.soft k.hit_nice (k.hit_occ.symm ▸ prim_shell p) n,
    cut_zero h.anchor.soft h.anchor.dark_nice (h.anchor.dark_occ.symm ▸ prim_shell p) n⟩

theorem cut_near (g : ∀ᶠ z in 𝓝 (a:ℂ), C.Good z)
    (c : ∀ᶠ b in 𝓝 a, C.Cut (b:ℝ)) : ∀ᶠ z in 𝓝 (a:ℂ), C.Cut z := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (g.and (Complex.continuous_re.continuousAt.eventually c))
  filter_upwards [Metric.ball_mem_nhds (a:ℂ) hr] with z hz e he n
  exact ⟨identity hr (fun _ w => ((h w).1.front e he).diff) (fun _ _ => differentiableAt_const 0)
    (fun _ w => ((h w).2 e he n).1) hz,
    identity hr (fun _ w => ((h w).1.back e he).diff) (fun _ _ => differentiableAt_const 0)
      (fun _ w => ((h w).2 e he n).2) hz⟩

end Cache

namespace Port

def cache (P : Port) : Cache where
  d := P.d
  ν z := (P.phase z).ν
  η z := (P.d:ℂ) ^ (-(2 * (P.phase z).p)) • (P.phase z).tailMass
  y z := (P.col z).1.1 + (P.phase z).Y
  r z := (P.col z).2.1.1 + (P.phase z).R
  front z e := twist (P.col z).2.1.1 (P.phase z).M (point e) (P.wake z e)
  back z e := (P.d:ℂ) ^ (-(P.phase z).p) •
    twist (P.col z).2.1.1 (P.phase z).L (point e) (P.dusk z e)

variable {P : Port}

theorem mixed_twist {r : ℂ → ℂ} {f : ℂ → Disk} {j : ℂ → ℝ → Jet} {z : ℂ}
    (dr : DifferentiableAt ℂ r z) (df : DifferentiableAt ℂ f z) (m : Mixed j z e) :
    Mixed (fun b t => twist (r b) (f b) (point t) (j b t)) z e :=
  ((Mixed.hol (dr.prodMk df)).pair
    ((Mixed.pure point_cd.continuous.continuousAt).pair m)).map
    (F := fun w => twist w.1.1 w.1.2 w.2.1 w.2.2)
    (by
      have h := differentiableAt_id (𝕜 := ℂ) (x := ((r z,f z),point e,j z e))
      exact diff_twist h.fst.fst h.fst.snd h.snd.fst h.snd.snd)

theorem cache_good (h : P.Reads a p) (g : ∀ᶠ z in 𝓝 (a:ℂ), P.Good z) :
    ∀ᶠ z in 𝓝 (a:ℂ), P.cache.Good z := by
  have slit := Complex.ofReal_mem_slitPlane.mpr h.anchor.pos
  filter_upwards [g.eventually_nhds,
    (diff g).continuousAt (Phase.sink.isOpen.mem_nhds h.stable)] with z gz sz
  change (P.phase z).Stable at sz
  have good := gz.self_of_nhds
  have r := good.col.snd.fst.fst
  have d := diff gz
  have sp := sz.diffp.comp z d
  exact
    ⟨sz.fair,sz.diffν.comp z d,
     ((differentiableAt_const _).cpow (((differentiableAt_const 2).mul sp).neg) slit).smul
       (sz.difftailMass.comp z d),
     good.col.fst.fst.add (sz.diffY.comp z d),
     r.add (sz.diffR.comp z d),
     fun _ he => mixed_twist r (sz.diffM.comp z d) (good.jets (h.root_ne he)).1,
     fun _ he => (Mixed.hol ((differentiableAt_const _).cpow sp.neg slit)).smul
       (mixed_twist r (sz.diffL.comp z d) (good.jets (h.root_ne he)).2)⟩

theorem Reads.cached [Primaries] (h : P.Reads a p) : P.cache.Reads a p := by
  have t := h.slice.profile
  have ha : Soft (launch P.d p).a :=
    soft_here (a := fun y => (launch P.d y).a) (fun n => (h.anchor.launch_high n).a) t.ok.a.supp
  have hb : Soft (launch P.d p).b :=
    soft_here (a := fun y => (launch P.d y).b) (fun n => (h.anchor.launch_high n).b) t.ok.b.supp
  have q : |(launch P.d p).o.q| = P.d := by rw [h.slice.q,abs_neg,abs_of_pos h.anchor.pos]
  have pos := h.anchor.pos
  refine ⟨h.anchor,?_,?_,?_,?_,fun e he => ?_,fun e he => ?_⟩ <;>
    simp only [cache,h.phase,h.met,Seed.column]
  · exact t.ν
  · rw [t.tailMass,t.p,q,Complex.cpow_neg]
    have m := Complex.ofReal_cpow pos.le (2*(hit p).p)
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat] at m
    rw [← m,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos pos _).ne')]
  · exact (sub_eq_iff_eq_add.mp h.slice.Y).symm
  · exact (sub_eq_iff_eq_add.mp t.R_real).symm
  · rw [h.wake he,← jet_act _ t.real_M ha.1 (ha.diff e),t.act_a]
  · rw [h.dusk he,← jet_act _ t.real_L hb.1 (hb.diff e),t.act_b,q,jet_smul,t.p,Complex.cpow_neg,
      ← Complex.ofReal_cpow pos.le,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos pos _).ne')]

end Port

variable {v : Plane}

theorem ramp_cont (v : Plane) : Continuous (ramp v) :=
  continuous_const.prodMk (continuous_const.mul continuous_id)

theorem cache [Primaries] (h : Clear (ramp v a)) :
    ∃ C : Cache, (∀ᶠ z in 𝓝 (a:ℂ), C.Good z ∧ C.Cut z) ∧
      ∀ᶠ b in 𝓝 a, C.Reads b (ramp v b) := by
  obtain ⟨d,hd⟩ := h.anchor
  have pos := hd.self_of_nhds.pos
  obtain ⟨r,hr,S,g,l⟩ := Primaries.analytic h.success _ (half_pos pos)
  let tr := plus (-d)
  let tl := fun e => |minus (-d) e|
  let P : Port := ⟨d,(S.met · d),fun z e => S.packet z d (tr e),
    fun z e => S.packet z d (tl e)⟩
  have m : d ∈ Ioi (d/2) := half_lt_self pos
  have reads : ∀ᶠ b in 𝓝 a, P.Reads b (ramp v b) := by
    filter_upwards [(ramp_cont v).continuousAt.eventually hd,
      Complex.continuous_ofReal.continuousAt (Metric.ball_mem_nhds _ hr)] with b hb br
    have q := l b br d m
    exact ⟨hb,q.1,fun _ => q.2 _,fun _ => q.2 _⟩
  have good : ∀ᶠ z in 𝓝 (a:ℂ), P.Good z := by
    filter_upwards [Metric.ball_mem_nhds (a:ℂ) hr] with z hz
    have src {w : ℝ → ℝ} (c : Continuous w) (e : ℝ) :
        Mixed (fun z t => S.packet z d (w t)) z e := by
      have b := g.packet z hz d m (w e)
      exact ⟨b.1,b.2.comp_of_eq (continuousAt_fst.prodMk
        (continuousAt_const.prodMk (c.comp continuous_snd).continuousAt)) rfl⟩
    have cd : Continuous (disc (-d)) := ((continuous_id.pow 2).add continuous_const).sqrt
    exact ⟨(g.met z hz d m).1,src (continuous_id.add cd),src ((continuous_id.sub cd).abs)⟩
  have g := Port.cache_good reads.self_of_nhds good
  exact ⟨P.cache,g.and (Cache.cut_near g (reads.mono fun _ q => q.cached.cut)),
    reads.mono fun _ q => q.cached⟩

/-! ## Divided differences and phase reconstruction -/

namespace Diff

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {f : U → ℂ} {x : U}

def step (w : U × ℂ × U) (z : ℂ) := w.1 + z • (w.2.1 • w.2.2)

/-- A holomorphic divided difference, on point × step size × direction. -/
def slope (f : U → ℂ) (w : U × ℂ × U) :=
  ∫ t : ℝ in 0..1, fderiv ℂ f (step w t) w.2.2

theorem slope_spec (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (v : U) :
    ∀ᶠ w in 𝓝 (x,(0:ℂ),v), DifferentiableAt ℂ (slope f) w ∧
      f (w.1 + w.2.1 • w.2.2) = f w.1 + w.2.1 * slope f w := by
  obtain ⟨s,hs,o,m⟩ := mem_nhds_iff.mp h
  have d := Holo.diff_fderiv o (f := f) (fun _ h => (hs h).differentiableWithinAt)
  have cs : Continuous (fun r : (U × ℂ × U) × ℝ => step r.1 r.2) :=
    continuous_fst.fst.add ((Complex.continuous_ofReal.comp continuous_snd).smul
      (continuous_fst.snd.fst.smul continuous_fst.snd.snd))
  have ev : ∀ᶠ w in 𝓝 (x,(0:ℂ),v), ∀ t : ℝ, t ∈ uIcc 0 1 → step w t ∈ s :=
    ev_compact isCompact_uIcc fun _ _ => cs.continuousAt (o.mem_nhds (by simpa [step]))
  obtain ⟨W,g,op,j⟩ := mem_nhds_iff.mp ev
  let rhs := fun w (t : ℝ) => fderiv ℂ f (step w t) w.2.2
  have c (w) (hw : w ∈ W) (t) (ht : t ∈ uIcc 0 1) :
      ContinuousAt (Function.uncurry rhs) (w,t) :=
    ((d.differentiableAt (o.mem_nhds (g hw t ht))).continuousAt.comp_of_eq
      cs.continuousAt rfl).clm_apply continuousAt_fst.snd.snd
  filter_upwards [op.mem_nhds j] with w hw
  constructor
  · unfold slope
    refine (Holo.interval (g := rhs) op
      (fun z hz => (c _ hz.1 _ hz.2).continuousWithinAt) ?_).differentiableAt (op.mem_nhds hw)
    intro t ht w hw
    have b : DifferentiableAt ℂ (fun u => step u t) w :=
      differentiableAt_fst.add ((differentiableAt_const _).smul
        (differentiableAt_snd.fst.smul differentiableAt_snd.snd))
    have i := (d.differentiableAt (o.mem_nhds (g hw t ht))).comp (f := fun u => step u t) w b
    exact (i.clm_apply differentiableAt_snd.snd).differentiableWithinAt
  have b (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun r : ℝ => f (step w r)) (w.2.1 * rhs w t) t := by
    have j : HasDerivAt (step w) (w.2.1 • w.2.2) (t:ℂ) := by
      have k := ((hasDerivAt_id' (t:ℂ)).smul_const (w.2.1 • w.2.2)).const_add w.1
      rw [one_smul] at k
      exact k
    have k := (hs (g hw t ht)).hasFDerivAt.comp_hasDerivAt _ j
    rw [map_smul] at k
    exact k.comp_ofReal
  have cr : ContinuousOn (rhs w) (uIcc 0 1) := fun t ht =>
    ((c w hw t ht).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt b
    (continuousOn_const.mul cr).intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at k
  simp only [step,Complex.ofReal_zero,Complex.ofReal_one,zero_smul,one_smul,add_zero] at k
  exact sub_eq_iff_eq_add'.mp k.symm

end Diff

/-- Holomorphic depth monomial (the actual `x` at positive depth). -/
def depth (w : Coord) := w.2.1 ^ 100
/-- Holomorphic monomial to produce `x^(2b-1)`. -/
def plume (w : Coord) := w.2.1 ^ 98 * w.2.2 ^ 2

theorem diff_depth (w : Coord) : DifferentiableAt ℂ depth w :=
  differentiableAt_snd.fst.pow _

theorem diff_plume (w : Coord) : DifferentiableAt ℂ plume w :=
  (differentiableAt_snd.fst.pow _).mul (differentiableAt_snd.snd.pow _)

theorem depth_coord (b : ℂ → ℂ) (z : ℂ) (x : ℝ) : depth (coord b z x) = x := by
  simp only [depth,coord,← Complex.cpow_mul_nat]
  rw [show (0.01:ℂ)*↑(100:ℕ) = 1 by norm_num,Complex.cpow_one]

theorem plume_coord (b : ℂ → ℂ) (z : ℂ) (hx : 0 < x) :
    depth (coord b z x) * plume (coord b z x) = (x:ℂ) ^ (2*b z) := by
  have ne := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [depth,plume,coord,← Complex.cpow_mul_nat,← Complex.cpow_add _ _ ne]
  congr 1
  push_cast
  ring

/-- Include a phase decoder (local holomorphic inverse of the phase chart). -/
structure Chart extends Cache where
  F : Phase → Phase

namespace Chart

variable (C : Chart)

def origin (z : ℂ) : Phase := (0,0,C.ν z)

def ray (w : Coord) : Phase := ((-1,plume w • C.η w.1),0)

def delta (w : Coord) := (C.origin w.1,depth w,C.ray w)

/-- Phase code on the polydisk: depth times ray away from an origin on
the equilibrium manifold. Its `1.2` component (the encoded tail
mass) is depth × plume × invariant tail measure. -/
def word (w : Coord) := C.origin w.1 + depth w • C.ray w

def Z (w : Coord) := C.F (C.word w)

def kReg (w : Coord) := Diff.slope (Phase.k ∘ C.F) (C.delta w)

def l (w : Coord) := Diff.slope (Phase.b ∘ C.F) (C.delta w) / 2

/-- Properties of reconstruction. Mind `b`: in phase space that's a
component of the state (unrelated to notation `b` for reciprocal
rate elsewhere). `kReg` and `l` analytically supply (up to a constant) divided
depth differences for `k` and `b`. -/
structure Fine (w : Coord) : Prop where
  good : C.toCache.Good w.1
  cut : C.toCache.Cut w.1
  stable : (C.Z w).Stable
  ne : (C.Z w).k ≠ 0
  diff : DifferentiableAt ℂ C.Z w
  kReg : DifferentiableAt ℂ C.kReg w
  l : DifferentiableAt ℂ C.l w
  k : (C.Z w).k = -(C.speed w.1)⁻¹ + depth w * C.kReg w
  b : (C.Z w).b = 1 + 2 * depth w * C.l w

variable {w : Coord}

theorem diff_delta (g : C.toCache.Good w.1) : DifferentiableAt ℂ C.delta w := by
  have n := g.ν.comp _ differentiableAt_fst
  have m := g.η.comp _ differentiableAt_fst
  have o := (differentiableAt_const (0 : ℂ × Mass)).prodMk
    ((differentiableAt_const (0:ℂ)).prodMk n)
  exact o.prodMk ((diff_depth w).prodMk
    (((differentiableAt_const _).prodMk ((diff_plume w).smul m)).prodMk
      (differentiableAt_const _)))

theorem diff_word (g : C.toCache.Good w.1) : DifferentiableAt ℂ C.word w := by
  have d := C.diff_delta g
  exact d.fst.add (d.snd.fst.smul d.snd.snd)

def basePt (z : ℂ) : Coord := (z,0,0)

theorem depth_basePt (z : ℂ) : depth (basePt z) = 0 := zero_pow (by decide)

theorem word_basePt (z : ℂ) : C.word (basePt z) = C.origin z := by
  rw [word,depth_basePt,zero_smul,add_zero]; rfl

theorem fine (u : ℂ)
    (g : ∀ᶠ z in 𝓝 u, C.toCache.Good z ∧ C.toCache.Cut z)
    (left : ∀ᶠ z in 𝓝 (Phase.X (C.ν u)), C.F z.chart = z)
    (right : ∀ᶠ y in 𝓝 (C.origin u), DifferentiableAt ℂ C.F y ∧ (C.F y).Stable) :
    ∀ᶠ w in 𝓝 (basePt u), C.Fine w := by
  have G := g.self_of_nhds.1
  have o : ∀ᶠ z in 𝓝 u, C.F (C.origin z) = Phase.X (C.ν z) := by
    filter_upwards [g, ((Phase.diffX _).comp u G.ν).continuousAt.eventually left]
      with z gz e
    change C.F (Phase.X _).chart = Phase.X (C.ν z) at e
    rw [Phase.chartX gz.1.fair] at e
    exact e
  have k : ∀ᶠ y in 𝓝 (C.origin u), DifferentiableAt ℂ (Phase.k ∘ C.F) y :=
    right.mono fun _ h => (Phase.diff_k _).comp _ h.1
  have ne : (C.F (C.origin u)).k ≠ 0 := by
    rw [o.self_of_nhds,Phase.kX,Ne,sub_eq_zero]
    exact (sub_ne_zero.mp G.fair.right_ne).symm
  have b : ∀ᶠ y in 𝓝 (C.origin u), DifferentiableAt ℂ (Phase.b ∘ C.F) y :=
    right.mono fun _ h => (Phase.diff_b _).comp _ h.1
  have t : Tendsto C.word (𝓝 (basePt u)) (𝓝 (C.origin u)) := by
    rw [← C.word_basePt]
    exact (C.diff_word G).continuousAt
  have tc := (C.diff_delta (w := basePt u) G).continuousAt.tendsto
  rw [delta,depth_basePt] at tc
  filter_upwards [continuousAt_fst.eventually (g.and o),
    t.eventually right,t.eventually (k.self_of_nhds.continuousAt.eventually_ne ne),
    tc.eventually (Diff.slope_spec k _),tc.eventually (Diff.slope_spec b _)]
    with w h dw nw ks bs
  have g : C.toCache.Good w.1 := h.1.1
  have d := C.diff_delta g
  refine ⟨g,h.1.2,dw.2,nw,dw.1.comp w (C.diff_word g),
    ks.1.comp w d,by
      unfold l; simp only [div_eq_mul_inv]; exact (bs.1.comp w d).mul (differentiableAt_const _),?_,?_⟩
  · have kk : (C.Z w).k = (C.F (C.origin w.1)).k + depth w * C.kReg w := ks.2
    rw [kk,h.2,Phase.kX,Cache.speed,inv_inv,neg_sub]
  · let s := Diff.slope (Phase.b ∘ C.F) (C.delta w)
    have bb : (C.Z w).b = (C.F (C.origin w.1)).b + depth w * s := bs.2
    rw [bb,h.2,Phase.bX]
    change _ = _ + _ * (s/2)
    ring

variable {C}

theorem code (h : C.toCache.Reads a p) (s : Slice p C.d x) :
    C.word (coord C.speed a x) = (project (launch x p)).chart := by
  rw [s.profile.chart,s.q,abs_neg,abs_of_pos s.pos]
  let w := coord C.speed a x
  change C.word w = _
  rw [word,ray,origin]
  have fst : w.1 = a := rfl
  rw [fst,h.η,h.ν]
  simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,zero_add,add_zero]
  rw [smul_eq_mul,mul_neg_one,← mul_smul,plume_coord _ _ s.pos,depth_coord,h.speed,
    Complex.ofReal_neg,Complex.ofReal_cpow s.pos.le,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rfl

structure Actual (C : Chart) (a x : ℝ) (p : Plane) : Prop where
  reads : C.toCache.Reads a p
  slice : Slice p C.d x
  Z : C.Z (coord C.speed a x) = project (launch x p)

end Chart

theorem chart [Primaries] (h : Clear (ramp v a)) :
    ∃ C : Chart,
      (∀ᶠ w in 𝓝 (Chart.basePt a), C.Fine w) ∧
      (∀ᶠ b in 𝓝 a, C.toCache.Reads b (ramp v b)) ∧
      ∀ᶠ z in 𝓝 a ×ˢ 𝓝[>] (0:ℝ), C.Actual z.1 z.2 (ramp v z.1) := by
  obtain ⟨B,g,r⟩ := cache h
  obtain ⟨F,l,f⟩ := Phase.inverse_chart g.self_of_nhds.1.fair
  let C : Chart := ⟨B,F⟩
  refine ⟨C,C.fine _ g l (f.mono fun _ t => ⟨t.1,t.2.1⟩),r,?_⟩
  let L := 𝓝 a ×ˢ 𝓝[>] (0:ℝ)
  have t : Tendsto (fun z => ramp v z.1) L (𝓝 (ramp v a)) :=
    (ramp_cont v).continuousAt.tendsto.comp tendsto_fst
  have d : Tendsto Prod.snd L (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have pos : ∀ᶠ z in L, 0 < z.2 := tendsto_snd self_mem_nhdsWithin
  have y := h.success.yin_tendsto le_rfl t d (pos.mono fun _ h => h.le)
  rw [h.success.yin_zero] at y
  have e : Tendsto (fun z => project (launch z.2 (ramp v z.1))) L (𝓝 (Phase.X (B.ν a))) := by
    rw [r.self_of_nhds.ν,h.goal_eq,← h.peak_X]
    have c : ContinuousAt (project ∘ Function.uncurry left) (ramp v a,base.c (ramp v a)) :=
      project_cd.continuous.continuousAt.comp h.success.hit.here.cont
    have k := c.tendsto.comp (t.prodMk_nhds y)
    exact k
  filter_upwards [tendsto_fst.eventually r,pos,d (ge_mem_nhds r.self_of_nhds.anchor.pos),e.eventually l]
    with z rz lo hi atZ
  have s : Slice (ramp v z.1) C.d z.2 := ⟨rz.anchor,lo,hi⟩
  refine ⟨rz,s,?_⟩
  rw [Chart.Z,Chart.code (C := C) rz s]
  exact atZ

/-! ## Collar coefficients -/

/-- Analytic collar terms. `reg` is arranged like `Seed.M`, except
use `kReg` for `k` and split off the tail term of `dl`. `tl` omits
the singular-power prefactors for the tail gas components.
`speed` is the reciprocal rate. -/
structure Cap where
  speed : ℂ → ℂ
  reg : Coord → Seed.M
  dlTail : Coord → ℂ
  tr : Coord → ℝ → Seed.G
  tl : Coord → ℝ → Seed.G

namespace Cap

variable (K : Cap)

structure Speed (z : ℂ) : Prop where
  diff : DifferentiableAt ℂ K.speed z
  lo : 0.995 < (K.speed z).re

theorem Speed.ne {z} (h : K.Speed z) : K.speed z ≠ 0 := by
  intro e
  have k := h.lo
  rw [e,Complex.zero_re] at k
  norm_num at k

structure Good (w : Coord) : Prop where
  reg : DifferentiableAt ℂ K.reg w
  dlTail : DifferentiableAt ℂ K.dlTail w
  tr : ∀ e ∈ strip, Mixed K.tr w e
  tl : ∀ e ∈ strip, Mixed K.tl w e
  cut : ∀ e ∈ strip, e ∉ shell → K.tr w e = 0 ∧ K.tl w e = 0

def met (z : ℂ) (x : ℝ) : Seed.M :=
  let w := coord K.speed z x
  let m := K.reg w
  ((m.1.1,-(K.speed z)⁻¹ + x * m.1.2), m.2.1,
    (m.2.2.1,m.2.2.2 + (x:ℂ) ^ (2*K.speed z-2) * K.dlTail w))

def ahead (z : ℂ) (x : ℝ) := K.tr (coord K.speed z x)

def behind (z : ℂ) (x e : ℝ) : Seed.G :=
  let g := K.tl (coord K.speed z x) e
  ((x:ℂ) ^ K.speed z * g.1, (x:ℂ) ^ (K.speed z - 1) * g.2.1,
    (x:ℂ) ^ K.speed z * g.2.2)

structure Reads (a x : ℝ) (p : Plane) : Prop where
  met : K.met a x = metric p x
  ahead : ∀ e ∈ strip, K.ahead a x e = gas p x (plus (-x) e)
  behind : ∀ e ∈ strip, K.behind a x e = gas p x |minus (-x) e|
  good : Kernel.Good ((-x:ℝ):ℂ)

end Cap

def dk (z : Phase) (l : ℂ) :=
  -2 + 3*(2*l*(1-z.q*l)) + 3*z.H (Kernel.cc z.q)

def dl (z : Phase) (l : ℂ) :=
  l^2 - z.H (Kernel.dd z.q)

/-- Tail coefficient of `dl`. -/
def beam (z : Phase) (η : Mass) :=
  -(weight (-z.L).exp η) 1

namespace Slice

variable (h : Slice p d x)
include h

theorem dk_eq : dk (project (launch x p)) (launch x p).o.l = (launch x p).o.dk := by
  rw [dk,h.profile.C,Point.dk,Point.G,Point.p,projected_q]
  push_cast
  rfl

theorem B_eq :
    ((launch x p).B : ℂ) = (x:ℂ) ^ (2 * (↑(hit p).p : ℂ)) *
      -beam (project (launch x p)) (mol (dark d p)) := by
  rw [State.B,← pour_one,← projected_m,Phase.m_eq,h.profile.tailMass,
    h.q,abs_neg,abs_of_pos h.pos,map_smul,beam,neg_neg,Complex.ofReal_cpow h.pos.le,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  rfl

theorem dl_eq :
    dl (project (launch x p)) (launch x p).o.l +
      (x:ℂ) ^ (2 * (↑(hit p).p : ℂ) - 2) * beam (project (launch x p)) (mol (dark d p))
      = (launch x p).o.dl := by
  rw [dl,h.profile.D0,h.profile.ok.dl,State.dl0,h.q,neg_sq,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr h.pos.ne'),Complex.cpow_ofNat]
  push_cast
  rw [h.B_eq]
  ring

end Slice

namespace Chart

def cap (C : Chart) : Cap where
  speed := C.speed
  reg w :=
    let z := C.Z w
    ((C.y w.1 - z.Y,C.kReg w),(C.r w.1 - z.R,C.l w),(dk z (C.l w),dl z (C.l w)))
  dlTail w := beam (C.Z w) (C.η w.1)
  tr w e := ahead (C.Z w,C.r w.1,point e,C.front w.1 e)
  tl w e := behind (C.Z w,C.r w.1,point e,C.back w.1 e)

variable {C : Chart}

theorem zero (z : Phase) (r : ℂ) (e : ℝ) :
    ahead (z,r,point e,0) = 0 ∧ behind (z,r,point e,0) = 0 := by
  simp [ahead,behind,twist,tri,trailing]

theorem Fine.cap {w} (h : C.Fine w) : C.cap.Good w := by
  have z := h.diff
  have g := h.good
  have st := h.stable
  have r := g.r.comp w differentiableAt_fst
  constructor
  · refine (((g.y.comp w differentiableAt_fst).sub (st.diffY.comp _ z)).prodMk h.kReg).prodMk
      (((r.sub (st.diffR.comp _ z)).prodMk h.l).prodMk ?_)
    have q := (Phase.diff_q _).comp w z
    have H := (Phase.diff_H _).comp w z
    have c := H.clm_apply ((Kernel.diff_cc st.ok).comp w q)
    have d := H.clm_apply ((Kernel.diff_dd st.ok).comp w q)
    have mass := ((differentiableAt_const 2).mul h.l).mul
      ((differentiableAt_const 1).sub (q.mul h.l))
    exact (((differentiableAt_const _).add ((differentiableAt_const _).mul mass)).add
      ((differentiableAt_const _).mul c)).prodMk ((h.l.pow 2).sub d)
  · have b := weight.differentiableAt.comp w
      ((Disk.diff_exp _).comp w (st.diffL.comp w z).neg)
    have m := b.clm_apply (g.η.comp w differentiableAt_fst)
    exact (m.clm_apply (differentiableAt_const 1)).neg
  · intro e he
    have j := (Mixed.hol differentiableAt_fst).bind continuousAt_id (g.front e he)
    have m := (Mixed.hol z).pair ((Mixed.hol r).pair
      ((Mixed.pure point_cd.continuous.continuousAt).pair j))
    exact m.map (F := ahead) (Probe.Zone.diff ⟨st,plate_real he⟩).1
  · intro e he
    have j := (Mixed.hol differentiableAt_fst).bind continuousAt_id (g.back e he)
    have m := (Mixed.hol z).pair ((Mixed.hol r).pair
      ((Mixed.pure point_cd.continuous.continuousAt).pair j))
    exact m.map (F := behind) (Probe.Zone.diff ⟨st,plate_real he⟩).2
  · intro e he n
    obtain ⟨b,d⟩ := h.cut e he n
    simp only [Chart.cap,b,d]
    exact zero ..

theorem Fine.k_eq {z : ℂ} (h : C.Fine (coord C.speed z x)) :
    (C.cap.met z x).1.2 = (C.Z (coord C.speed z x)).k := by
  rw [h.k,depth_coord]; rfl

namespace Actual

variable (h : C.Actual a x p)
include h

theorem l (f : C.Fine (coord C.speed a x)) : C.l (coord C.speed a x) = (launch x p).o.l := by
  have b := f.b
  rw [h.Z,projected_b,Point.x,Point.p,h.slice.q,depth_coord] at b
  push_cast at b
  refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr h.slice.pos.ne')) ?_
  rw [← add_right_inj 1,← b]; ring

theorem met (f : C.Fine (coord C.speed a x)) : C.cap.met a x = metric p x := by
  rw [h.slice.col,Seed.column]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change C.y a - (C.Z (coord C.speed a x)).Y = _
    rw [h.Z,h.reads.y]
    exact h.slice.Y
  · rw [f.k_eq,h.Z,h.slice.profile.k h.slice.profile.lock]
  · simp only [Cap.met,cap,h.Z,h.l f]
    rw [show (coord C.speed a x).1 = a from rfl,h.reads.r,h.slice.profile.R_real,h.reads.speed,
      h.reads.η,h.slice.dk_eq,h.slice.dl_eq]

omit h in
theorem decode {g b : Seed.G} {z : ℂ} (hx : 0 < x) (eq : weighted (-x) g = (x:ℂ)^z • b) :
    ((x:ℂ)^z * b.1,(x:ℂ)^(z-1) * b.2.1,(x:ℂ)^z * b.2.2) = g := by
  have n := Complex.ofReal_ne_zero.mpr hx.ne'
  have fst := congrArg Prod.fst eq.symm
  have snd := congrArg (fun t => t.2.2) eq.symm
  refine Prod.ext fst (Prod.ext ?_ snd)
  dsimp only
  have y : -((-x:ℝ):ℂ)*g.2.1 = (x:ℂ)^z * b.2.1 := congrArg (fun t => t.2.1) eq
  rw [Complex.ofReal_neg,neg_neg] at y
  rw [Complex.cpow_sub _ _ n, Complex.cpow_one, div_mul_eq_mul_div, ← y, mul_div_cancel_left₀ _ n]

theorem cap_reads [Primaries] (f : C.Fine (coord C.speed a x)) : C.cap.Reads a x p := by
  have s := h.slice
  have w : (coord C.speed a x).1 = a := rfl
  refine ⟨h.met f, fun e he => ?_,fun e he => ?_, s.q ▸ s.profile.good⟩
  · simp only [Cap.ahead,cap,w,h.reads.r,h.Z,h.reads.front e he]
    rw [← s.q]
    exact (s.profile.ahead_eq s.line s.anchor.clear.soft he).symm
  · simp only [Cap.behind,cap,w,h.reads.r,h.Z,h.reads.back e he,h.reads.speed]
    have t := s.profile.behind_eq s.line s.anchor.soft s.ne he
    rw [s.q,abs_neg,abs_of_pos s.pos,Complex.ofReal_cpow s.pos.le] at t
    exact decode s.pos t

end Actual

end Chart

theorem powers {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ (b : ℂ), 0.995 < b.re →
      ((x:ℂ) ^ (0.01:ℂ)) ∈ Metric.ball 0 ρ ∧ ((x:ℂ) ^ (b-0.99)) ∈ Metric.ball 0 ρ := by
  have c : ContinuousAt (fun x : ℝ => x ^ (0.005:ℝ)) 0 :=
    continuousAt_id.rpow_const (Or.inr (by norm_num))
  have t : ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ (0.005:ℝ) < ρ :=
    c.continuousWithinAt (gt_mem_nhds (show (0:ℝ)^(0.005:ℝ) < ρ by
      rw [Real.zero_rpow (by norm_num)]; exact hρ))
  filter_upwards [t,Ioc_mem_nhdsGT zero_lt_one] with x low hx b hb
  have s (z : ℂ) (h : 0.005 ≤ z.re) : (x:ℂ) ^ z ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 h) low
  exact ⟨s _ (by norm_num),s _ (by rw [Complex.sub_re]; norm_num; darith [hb])⟩

structure Cap.Sound (K : Cap) (ρ ε : ℝ) (z : ℂ) : Prop where
  speed : K.Speed z
  good : ∀ t ∈ Metric.ball 0 ρ, ∀ u ∈ Metric.ball 0 ρ, K.Good (z,t,u)
  mem : ∀ x ∈ Ioo 0 ε,
    (coord K.speed z x).2 ∈ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ
  ne : ∀ x ∈ Ioo 0 ε, (K.met z x).1.2 ≠ 0

structure Cap.Shows (K : Cap) (ε : ℝ) (b : ℝ) (p : Plane) : Prop where
  speed : K.speed b = (hit p).p
  reads : ∀ x ∈ Ioo 0 ε, K.Reads b x p

/-- Uniform collar, in a complex amplitude neighborhood. For gas we only
require agreement on the two branches
on an energy strip containing all occupied energies. -/
theorem collar [Primaries] (h : Clear (ramp v a)) :
    ∃ K : Cap, ∃ ρ > 0, ∃ ε > 0, (∀ᶠ z in 𝓝 (a:ℂ), K.Sound ρ ε z) ∧
      ∀ᶠ b in 𝓝 a, K.Shows ε b (ramp v b) := by
  obtain ⟨C,f,r,m⟩ := chart h
  obtain ⟨ρ,hρ,g⟩ := Metric.eventually_nhds_iff.mp f
  obtain ⟨U,hU,X,hX,i⟩ := mem_prod_iff.mp m
  obtain ⟨ε,hε,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (inter_mem hX (powers hρ))
  refine ⟨C.cap,ρ,hρ,ε,hε,?_⟩
  have lo : 0.995 < (C.speed a).re := by
    rw [r.self_of_nhds.speed,Complex.ofReal_re,h.hit_p]
    exact lt_of_lt_of_le (by darith) ((one_le_inv₀ h.success.κ_pos).mpr h.success.κ_le)
  have c : ContinuousAt C.toCache.speed (a:ℂ) :=
    f.self_of_nhds.good.speed.continuousAt
  have ev : ∀ᶠ z in 𝓝 (a:ℂ), C.cap.Sound ρ ε z ∧
      ∀ x ∈ Ioo 0 ε, C.Fine (coord C.speed z x) := by
    filter_upwards [Metric.ball_mem_nhds (a:ℂ) hρ,(Complex.continuous_re.continuousAt.comp c) (lt_mem_nhds lo)] with z hz lz
    have j (t : ℂ × ℂ) (ht : t ∈ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) : C.Fine (z,t) := by
      apply g
      rw [Prod.dist_eq,Prod.dist_eq]
      exact max_lt hz (max_lt ht.1 ht.2)
    have mem (x : ℝ) (hx : x ∈ Ioo 0 ε) :
        (coord C.speed z x).2 ∈ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ :=
      (s hx).2 _ lz
    have d (x) (hx : x ∈ Ioo 0 ε) : C.Fine (coord C.speed z x) := j _ (mem x hx)
    have k := Metric.mem_ball_self (x := (0:ℂ)) hρ
    refine ⟨⟨⟨(j (0,0) ⟨k,k⟩).good.speed,lz⟩,
      fun t ht u hu => (j (t,u) ⟨ht,hu⟩).cap,mem,?_⟩,d⟩
    intro x hx
    rw [(d x hx).k_eq]; exact (d x hx).ne
  refine ⟨ev.mono fun _ => And.left,?_⟩
  filter_upwards [r,hU,Complex.continuous_ofReal.continuousAt.eventually ev] with b rb hb e
  exact ⟨rb.speed,fun x hx => (i (a := (b,x)) ⟨hb,(s hx).1⟩).cap_reads (e.2 x hx)⟩

/-! ## Collar evaluation -/

namespace Cap.Sound

variable {K : Cap} {ρ ε : ℝ} {z : ℂ} (h : K.Sound ρ ε z)
include h

theorem valid (hx : x ∈ Ioo 0 ε) : K.Good (coord K.speed z x) :=
  h.good _ (h.mem x hx).1 _ (h.mem x hx).2

theorem arg (hx : 0 < x) : Mixed (coord K.speed) z x := by
  have w : Mixed (fun _ => Complex.ofReal) z x := Mixed.pure Complex.continuous_ofReal.continuousAt
  have d := Complex.ofReal_mem_slitPlane.mpr hx
  exact (Mixed.hol differentiableAt_id).pair ((w.cpow (Mixed.const _) d).pair
    (w.cpow (Mixed.hol (h.speed.diff.sub (differentiableAt_const _))) d))

theorem met (hx : x ∈ Ioo 0 ε) : Mixed K.met z x := by
  have m := (h.arg hx.1).map (h.valid hx).reg
  have t := (h.arg hx.1).map (h.valid hx).dlTail
  have w : Mixed (fun _ => Complex.ofReal) z x := Mixed.pure Complex.continuous_ofReal.continuousAt
  have p := w.cpow (Mixed.hol (((differentiableAt_const 2).mul h.speed.diff).sub
    (differentiableAt_const 2))) (Complex.ofReal_mem_slitPlane.mpr hx.1)
  have k := ((Mixed.hol h.speed.diff).inv (Speed.ne _ h.speed)).neg.add (w.mul m.fst.snd)
  exact (m.fst.fst.pair k).pair
    (m.snd.fst.pair (m.snd.snd.fst.pair (m.snd.snd.snd.add (p.mul t))))

theorem gas (hx : x ∈ Ioo 0 ε) (he : e ∈ strip) :
    Mixed (fun b (t : ℝ × ℝ) => K.ahead b t.1 t.2) z (x,e) ∧
    Mixed (fun b (t : ℝ × ℝ) => K.behind b t.1 t.2) z (x,e) := by
  have c := (Mixed.hol (x := (x,e)) differentiableAt_id).bind continuousAt_fst (h.arg hx.1)
  have g := c.bind continuousAt_snd ((h.valid hx).tl e he)
  have w : Mixed (fun _ (t : ℝ × ℝ) => (t.1:ℂ)) z (x,e) :=
    Mixed.pure (Complex.continuous_ofReal.comp continuous_fst).continuousAt
  have d := Complex.ofReal_mem_slitPlane.mpr hx.1
  have p := w.cpow (Mixed.hol h.speed.diff) d
  have q := w.cpow (Mixed.hol (h.speed.diff.sub (differentiableAt_const 1))) d
  exact ⟨c.bind continuousAt_snd ((h.valid hx).tr e he),
    (p.mul g.fst).pair ((q.mul g.snd.fst).pair (p.mul g.snd.snd))⟩

end Cap.Sound

/-! ## Continuation by amplitude -/

section

variable {X U : Type} [TopologicalSpace X]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  (a r : ℝ)

structure Interpolates (f : ℝ → U) (g : ℂ → U) : Prop where
  diff : ∀ z ∈ ball a r, DifferentiableAt ℂ g z
  real : ∀ b : ℝ, (b:ℂ) ∈ ball a r → g b = f b

open Classical in
def extend (f : ℝ → U) : ℂ → U :=
  if h : ∃ g, Interpolates a r f g then h.choose else 0

/-- Canonical extension at a fixed `x` by real interpolation.
Thus to extend some real data holomorphically in amplitude,
with continuous dependence on additional variables `x`, it is
enough to do so locally in `x` (`patch` below). -/
def lift (F : ℝ → X → U) (z : ℂ) (x : X) :=
  extend a r (F · x) z

structure Patch (F : ℝ → X → U) (G : ℂ → X → U) (x : X) : Prop where
  hol : ∀ z ∈ ball a r, Mixed G z x
  real : ∀ b : ℝ, (b:ℂ) ∈ ball a r → G b x = F b x

variable {a r} [CompleteSpace U]

theorem Interpolates.eq {f : ℝ → U} {g : ℂ → U} (h : Interpolates a r f g)
    (hr : 0 < r) : EqOn (extend a r f) g (ball a r) := by
  have k : ∃ g, Interpolates a r f g := ⟨_,h⟩
  rw [extend,dite_eq_left k]
  exact identity hr k.choose_spec.diff h.diff fun _ w =>
    (k.choose_spec.real _ w).trans (h.real _ w).symm

variable {F : ℝ → X → U} {G : ℂ → X → U} {x : X}

theorem Patch.eq (h : Patch a r F G x) (hr : 0 < r) {z : ℂ} (hz : z ∈ ball a r) :
    lift a r F z x = G z x := by
  have i : Interpolates a r (F · x) (G · x) := ⟨fun _ hz => (h.hol _ hz).diff,h.real⟩
  exact i.eq hr hz

theorem patch (hr : 0 < r) (h : ∀ᶠ t in 𝓝 x, Patch a r F G t) :
    Patch a r F (lift a r F) x := by
  have k := h.self_of_nhds
  refine ⟨fun z hz => ⟨(k.hol _ hz).diff.congr_of_eventuallyEq ?_,
    (k.hol _ hz).cont.congr_of_eventuallyEq ?_⟩,fun _ w => (k.eq hr w).trans (k.real _ w)⟩
  · exact eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun _ => k.eq hr
  · filter_upwards [continuousAt_fst (Metric.isOpen_ball.mem_nhds hz),
      continuousAt_snd.eventually h] with _ w ht using ht.eq hr w

end

abbrev XZ := ℝ × ℝ

def E (t : XZ) := energy (-t.1) t.2
def lit (t : XZ) := 0 < t.2 ∧ E t ∈ shell

variable {t : XZ}

theorem gas_zero (h : Clear p) (hx : 0 < t.1) (hz : ¬lit t) :
    gas p t.1 t.2 = 0 := by
  have y := h.success.yin_lt hx
  have g := h.success.point y.le
  have z : (base.incoming p (base.yin p t.1)).f t.2 = 0 := by
    refine not_ne_iff.mp fun n => hz ⟨(g.good.support _ n).1,prim_shell p ?_⟩
    rw [E,← (h.success.yin_spec hx.le).2]
    exact g.prim _ n
  have m : IsLocalMin (Function.uncurry (Point.radial (base.incoming p)).f)
      (base.yin p t.1,t.2) := by
    refine eventually_of_mem (continuousAt_fst (ge_mem_nhds y)) fun w hw => ?_
    exact z.le.trans ((h.success.point hw).good.nonneg w.2)
  rw [gas,Seed.gas,z,Pair.fy,Pair.fz,m.fderiv_eq_zero]
  simp

theorem cont_E (h : 0 < t.2) : ContinuousAt E t :=
  (((continuousAt_snd.pow 2).div_const 2).sub continuousAt_fst.neg).div continuousAt_snd h.ne'

/-- On the energy strip in velocity variables (two branches for small depth). Off this we can extend gas by zero
according to support; here we use the branch collars on the
strip for small depth. -/
def branch (t : XZ) := 0 < t.2 ∧ E t ∈ strip

theorem dark_near (hx : 0 < t.1) (n : ¬branch t) : ∀ᶠ w in 𝓝 t, ¬lit w := by
  rcases lt_or_ge 0 t.2 with h|h
  · have m : E t ∈ (Icc 1.7 1.8)ᶜ := fun e =>
      n ⟨h,Icc_subset_Ioo (by darith) (by darith) e⟩
    exact eventually_of_mem ((cont_E h) (isClosed_Icc.isOpen_compl.mem_nhds m)) fun _ g l =>
      g (Ioo_subset_Icc_self l.2)
  have o : 1.8*t.2 < t.1 := by darith [h,hx]
  filter_upwards [(continuousAt_const.mul continuousAt_snd).eventually_lt continuousAt_fst o]
    with w i l
  have j := (div_lt_iff₀ l.1).mp l.2.2
  change 1.8*w.2 < _ at i
  darith [i,j,sq_nonneg w.2]

theorem branch_near (h : branch t) : ∀ᶠ w in 𝓝 t, branch w :=
  (continuousAt_snd.eventually (eventually_gt_nhds h.1)).and
    (cont_E h.1 (isOpen_Ioo.mem_nhds h.2))

theorem branch_ne (h : branch t) (g : Kernel.Good ((-t.1:ℝ):ℂ)) : E t ≠ t.2 := by
  intro e
  have d := strip_sq h.2 g
  have p : plus (-t.1) (E t) = t.2 := plus_energy h.1.ne' e.le
  rw [plus] at p
  rarith [p,e,disc_pos d]

/-- Matching interior and collar patches. -/
structure Book (a : ℝ) (v : Plane) extends Cap where
  r : ℝ
  ρ : ℝ
  ε : ℝ
  rp : 0 < r
  wide : 0 < ρ
  pos : 0 < ε
  sound : ∀ z ∈ ball a r, toCap.Sound ρ ε z
  shows : ∀ b : ℝ, (b:ℂ) ∈ ball a r → toCap.Shows ε b (ramp v b)
  clear : ∀ b : ℝ, (b:ℂ) ∈ ball a r → Clear (ramp v b)
  sheet : Seed.Sheet
  interior : sheet.Good (ball a r) (Ioi (ε/2))
  reads : ∀ b : ℝ, (b:ℂ) ∈ ball a r → sheet.Realizes (Ioi (ε/2)) base (ramp v b) b

theorem book [Primaries] (h : Clear (ramp v a)) (near : ℝ → Prop) (n : ∀ᶠ b in 𝓝 a, near b) :
    ∃ B : Book a v, ∀ b : ℝ, (b:ℂ) ∈ ball a B.r → near b := by
  obtain ⟨K,ρ,w,ε,p,s,l⟩ := collar h
  obtain ⟨r,rp,S,g,u⟩ := Primaries.analytic h.success _ (half_pos p)
  obtain ⟨d,dp,i⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (a:ℂ), z ∈ ball a r from Metric.ball_mem_nhds _ rp).and
      (s.and (Complex.continuous_re.continuousAt.eventually
        (l.and (((ramp_cont v).continuousAt.eventually h.ev).and n)))))
  exact ⟨⟨K,d,ρ,ε,dp,w,p,fun _ e => (i e).2.1,fun _ e => (i e).2.2.1,
    fun _ e => (i e).2.2.2.1,S,
    ⟨fun _ e => g.met _ (i e).1, fun _ e => g.packet _ (i e).1⟩,
    fun b e => u b (i e).1⟩,fun _ e => (i e).2.2.2.2⟩

namespace Book

variable (B : Book a v)

abbrev D := ball a B.r

def columns := lift a B.r (fun b => metric (ramp v b))

def packets := lift a B.r (fun b (t : XZ) => gas (ramp v b) t.1 t.2)

abbrev MPatch := Patch a B.r (fun b => metric (ramp v b))
abbrev GPatch := Patch a B.r (fun b (t : XZ) => gas (ramp v b) t.1 t.2)

theorem cap_met (hx : x ∈ Ioo 0 B.ε) : B.MPatch B.met x :=
  ⟨fun _ w => (B.sound _ w).met hx,fun _ w => ((B.shows _ w).reads x hx).met⟩

theorem far_met (hx : B.ε/2 < x) : B.MPatch B.sheet.met x :=
  ⟨fun _ w =>
    let g := B.interior.met _ w x hx
    ⟨g.1,g.2.1⟩,
    fun _ w => (B.reads _ w x hx).1⟩

theorem either (hx : 0 < x) : x ∈ Ioo 0 B.ε ∨ B.ε/2 < x := by
  rcases lt_or_ge x B.ε with g|g
  · exact .inl ⟨hx,g⟩
  · exact .inr ((half_lt_self B.pos).trans_le g)

theorem metric_patch (hx : 0 < x) : B.MPatch B.columns x := by
  rcases B.either hx with g|g
  · exact patch B.rp (eventually_of_mem (isOpen_Ioo.mem_nhds g) fun _ => B.cap_met)
  · exact patch B.rp ((eventually_gt_nhds g).mono fun _ => B.far_met)

theorem k_ne {z} (hz : z ∈ B.D) (hx : 0 < x) : (B.columns z x).1.2 ≠ 0 := by
  unfold columns
  rcases B.either hx with g|g
  · rw [(B.cap_met g).eq B.rp hz]
    exact (B.sound z hz).ne x g
  · rw [(B.far_met g).eq B.rp hz]
    exact (B.interior.met z hz x g).2.2

theorem dark (hx : 0 < t.1) (n : ¬lit t) : B.GPatch (fun _ _ => 0) t :=
  ⟨fun _ _ => Mixed.const _,fun _ w => (gas_zero (B.clear _ w) hx n).symm⟩

theorem plus_patch (hx : t.1 ∈ Ioo 0 B.ε) (h : branch t) (lt : E t < t.2) :
    B.GPatch (fun z w => B.ahead z w.1 (E w)) t := by
  refine ⟨fun _ w => (Mixed.hol differentiableAt_id).bind
    (continuousAt_fst.prodMk (cont_E h.1)) ((B.sound _ w).gas hx h.2).1, fun b w => ?_⟩
  rw [((B.shows b w).reads _ hx).ahead _ h.2, E, plus_energy h.1.ne' lt.le]

theorem minus_patch (hx : t.1 ∈ Ioo 0 B.ε) (h : branch t) (lt : t.2 < E t) :
    B.GPatch (fun z w => B.behind z w.1 (E w)) t := by
  refine ⟨fun _ w => (Mixed.hol differentiableAt_id).bind
    (continuousAt_fst.prodMk (cont_E h.1)) ((B.sound _ w).gas hx h.2).2, fun b w => ?_⟩
  rw [((B.shows b w).reads _ hx).behind _ h.2, E, minus_energy h.1.ne' lt.le, abs_of_pos h.1]

theorem far_packet (hx : B.ε/2 < t.1) :
    B.GPatch (fun z w => B.sheet.packet z w.1 w.2) t :=
  ⟨fun _ w =>
    let g := B.interior.packet _ w t.1 hx t.2
    ⟨g.1,g.2⟩,
    fun _ w => (B.reads _ w _ hx).2 _⟩

theorem packet_patch (hx : 0 < t.1) : B.GPatch B.packets t := by
  rcases B.either hx with g|g
  · have ev : ∀ᶠ w in 𝓝 t, w.1 ∈ Ioo 0 B.ε := continuousAt_fst (isOpen_Ioo.mem_nhds g)
    by_cases h : branch t
    · have m := ev.and (branch_near h)
      have s := ((B.shows a (center B.rp _)).reads _ g).good
      rcases (branch_ne h s).lt_or_gt with l|l
      · exact patch B.rp ((m.and ((cont_E h.1).eventually_lt continuousAt_snd l)).mono
          fun _ e => B.plus_patch e.1.1 e.1.2 e.2)
      · exact patch B.rp ((m.and (continuousAt_snd.eventually_lt (cont_E h.1) l)).mono
          fun _ e => B.minus_patch e.1.1 e.1.2 e.2)
    · exact patch B.rp ((ev.and (dark_near hx h)).mono fun _ e => B.dark e.1.1 e.2)
  · exact patch B.rp ((continuousAt_fst.eventually (eventually_gt_nhds g)).mono
      fun _ => B.far_packet)

theorem chart_agreement {z} (hz : z ∈ B.D) (hx : x ∈ Ioo 0 B.ε) (he : e ∈ strip) :
    B.packets z (x,plus (-x) e) = B.ahead z x e ∧
    B.packets z (x,|minus (-x) e|) = B.behind z x e := by
  have g : Interpolates a B.r (fun b => gas (ramp v b) x (plus (-x) e))
      (fun z => B.ahead z x e) :=
    ⟨fun _ w => ((B.sound _ w).gas hx he).1.diff,fun _ w => ((B.shows _ w).reads _ hx).ahead e he⟩
  have h : Interpolates a B.r (fun b => gas (ramp v b) x |minus (-x) e|)
      (fun z => B.behind z x e) :=
    ⟨fun _ w => ((B.sound _ w).gas hx he).2.diff,fun _ w => ((B.shows _ w).reads _ hx).behind e he⟩
  exact ⟨g.eq B.rp hz,h.eq B.rp hz⟩

/-! ## Projection to the spectral interface -/

def collar : Collar where
  y w := (B.reg w).1.1
  kReg w := (B.reg w).1.2
  R w := Complex.exp (B.reg w).2.1.1
  l w := (B.reg w).2.1.2
  dk w := (B.reg w).2.2.1
  dl w := (B.reg w).2.2.2
  dlTail := B.dlTail
  tr w e := (B.tr w e).1
  trY w e := (B.tr w e).2.1
  trZ w e := (B.tr w e).2.2
  tail w e := (B.tl w e).1
  tailY w e := (B.tl w e).2.1
  tailZ w e := (B.tl w e).2.2

def extension : Ext where
  b := B.speed
  y z x := (B.columns z x).1.1
  k z x := (B.columns z x).1.2
  R z x := Complex.exp (B.columns z x).2.1.1
  l z x := (B.columns z x).2.1.2
  dk z x := (B.columns z x).2.2.1
  dl z x := (B.columns z x).2.2.2
  f z x t := (B.packets z (x,t)).1
  fy z x t := (B.packets z (x,t)).2.1
  zfz z x t := (B.packets z (x,t)).2.2
  collar := B.collar

theorem cap_valid {w} (hw : w ∈ polydisk B.D B.ρ) : B.toCap.Good w :=
  (B.sound _ hw.1).good _ hw.2.1 _ hw.2.2

theorem proj {D : Set Coord} {f : Coord → ℝ → Seed.G}
    (h : ∀ w ∈ D, ∀ e ∈ strip, Mixed f w e)
    (s : ∀ w ∈ D, ∀ e ∈ strip, e ∉ shell → f w e = 0) :
    HolE D (fun w e => (f w e).1) ∧ HolE D (fun w e => (f w e).2.1) ∧
      HolE D (fun w e => (f w e).2.2) := by
  refine ⟨⟨fun e g w m => (h w m e g).fst.diff, fun e g w m => (h w m e g).fst.cont,?_⟩,
    ⟨fun e g w m => (h w m e g).snd.fst.diff, fun e g w m => (h w m e g).snd.fst.cont,?_⟩,
    ⟨fun e g w m => (h w m e g).snd.snd.diff, fun e g w m => (h w m e g).snd.snd.cont,?_⟩⟩
  all_goals intro e g n w m; rw [s w m e g n]; rfl

theorem collar_good : B.collar.Good (polydisk B.D B.ρ) := by
  have u := proj (fun _ h => (B.cap_valid h).tr)
    (fun _ h e m n => ((B.cap_valid h).cut e m n).1)
  have v := proj (fun _ h => (B.cap_valid h).tl)
    (fun _ h e m n => ((B.cap_valid h).cut e m n).2)
  exact
    ⟨fun _ h => (B.cap_valid h).reg.fst.fst,
     fun _ h => (B.cap_valid h).reg.fst.snd,
     fun _ h => (B.cap_valid h).reg.snd.fst.fst.cexp,
     fun _ _ => Complex.exp_ne_zero _,
     fun _ h => (B.cap_valid h).reg.snd.fst.snd,
     fun _ h => (B.cap_valid h).reg.snd.snd.fst,
     fun _ h => (B.cap_valid h).reg.snd.snd.snd,
     fun _ h => (B.cap_valid h).dlTail,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2⟩

theorem msplit {m n : Seed.M} (h : m = n) :
    m.1.1 = n.1.1 ∧ m.1.2 = n.1.2 ∧ Complex.exp m.2.1.1 = Complex.exp n.2.1.1 ∧
    m.2.1.2 = n.2.1.2 ∧ m.2.2.1 = n.2.2.1 ∧ m.2.2.2 = n.2.2.2 := by rw [h]; simp

theorem gsplit {m n : Seed.G} (h : m = n) :
    m.1 = n.1 ∧ m.2.1 = n.2.1 ∧ m.2.2 = n.2.2 := by rw [h]; simp

theorem expand {z} (hz : z ∈ B.D) (hx : x ∈ Ioo 0 B.ε) : B.extension.Expansion z x := by
  obtain ⟨u,v,w,l,i,j⟩ := msplit ((B.cap_met hx).eq B.rp hz)
  have f e he := gsplit (B.chart_agreement (e := e) hz hx he).1
  have g e he := gsplit (B.chart_agreement (e := e) hz hx he).2
  exact ⟨u,v,w,l,i,j,fun e h => (f e h).1, fun e h => (f e h).2.1, fun e h => (f e h).2.2,
    fun e h => (g e h).1, fun e h => (g e h).2.1, fun e h => (g e h).2.2⟩

theorem hol {f : ℂ → ℝ → ℂ}
    (h : ∀ {x}, 0 < x → ∀ {z}, z ∈ B.D → Mixed f z x) : Hol B.D f :=
  ⟨fun _ g _ w => (h g w).diff, fun _ g _ w => (h g w).cont⟩

theorem holZ {f : ℂ → ℝ → ℝ → ℂ}
    (h : ∀ {t : XZ}, 0 < t.1 → ∀ {z}, z ∈ B.D →
      Mixed (fun z (r : XZ) => f z r.1 r.2) z t) : HolZ B.D f :=
  ⟨fun x g y _ w => (h (t := (x,y)) g w).diff, fun x g y _ w => (h (t := (x,y)) g w).cont⟩

theorem good : B.extension.Good B.D B.ρ B.ε where
  b _ w := (B.sound _ w).speed.diff
  b_lo _ w := (B.sound _ w).speed.lo
  y := B.hol fun g _ w => ((B.metric_patch g).hol _ w).fst.fst
  k := B.hol fun g _ w => ((B.metric_patch g).hol _ w).fst.snd
  k_ne _ w _ g := B.k_ne w g
  R := B.hol fun g _ w =>
    ((B.metric_patch g).hol _ w).snd.fst.fst.map Complex.differentiableAt_exp
  R_ne _ _ _ _ := Complex.exp_ne_zero _
  l := B.hol fun g _ w => ((B.metric_patch g).hol _ w).snd.fst.snd
  dk := B.hol fun g _ w => ((B.metric_patch g).hol _ w).snd.snd.fst
  dl := B.hol fun g _ w => ((B.metric_patch g).hol _ w).snd.snd.snd
  f := B.holZ fun g _ w => ((B.packet_patch g).hol _ w).fst
  fy := B.holZ fun g _ w => ((B.packet_patch g).hol _ w).snd.fst
  zfz := B.holZ fun g _ w => ((B.packet_patch g).hol _ w).snd.snd
  support _ w x hx y n := by
    have g := gsplit ((B.dark (t := (x,y)) hx n).eq B.rp w)
    exact g
  collar := B.collar_good
  mem _ w x hx := ⟨w,(B.sound _ w).mem x hx⟩
  expand _ w _ hx := B.expand w hx

theorem gas_congr {P Q : ℝ → Point} {y : ℝ} (eq : P =ᶠ[𝓝 y] Q) (z : ℝ) :
    Seed.gas P y z = Seed.gas Q y z := by
  have u : Function.uncurry (Point.radial P).f =ᶠ[𝓝 (y,z)] Function.uncurry (Point.radial Q).f :=
    (eq.comp_tendsto (show ContinuousAt Prod.fst (y,z) from continuousAt_fst)).mono fun t e =>
      show (P _).f _ = (Q _).f _ by change P _ = Q _ at e; rw [e]
  rw [Seed.gas,Seed.gas,Pair.fy,Pair.fz,Pair.fy,Pair.fz,eq.self_of_nhds,u.fderiv_eq]

variable [Primaries] {b : ℝ} (w : (b:ℂ) ∈ B.D)
    {F : Frame} (h : F.Works) {i : Bool} (l : F.par i = ramp v b)

include h in
theorem yOf (hx : 0 < x) : base.yin (F.par i) x = F.pair.yOf i x := by
  have m := h.valid.q_yOf i hx.le
  have y := h.valid.yOf_le i hx.le
  change (F.pt i _).q = _ at m
  rw [Frame.pt_left y] at m
  have e := (h.success i).yin_q y
  rwa [m,neg_neg] at e

include w h l

theorem met (hx : 0 < x) : B.columns b x =
    Seed.column (F.pair.yOf i x) (F.pt i (F.pair.yOf i x)) := by
  rw [(B.metric_patch hx).real b w,← l,metric,yOf h hx,
    Frame.pt_left (h.valid.yOf_le i hx.le)]

theorem gas_real (hx : 0 < x) (z : ℝ) :
    B.packets b (x,z) = Seed.gas (F.pt i) (F.pair.yOf i x) z := by
  rw [(B.packet_patch (t := (x,z)) hx).real b w,← l,gas]
  dsimp only
  rw [yOf h hx]
  exact gas_congr (Frame.near_left (h.valid.yOf_lt i hx)).symm z

theorem realizes : B.extension.Realizes i F.pair b := by
  have r {x} (hx : 0 < x) := (h.valid.yOf_lt i hx).trans (h.lt i)
  have m {x} hx := msplit (B.met (x := x) w h l hx)
  have g {x} hx z := gsplit (B.gas_real (x := x) w h l hx z)
  refine ⟨?_,fun _ hx => (m hx).1,fun _ hx => (m hx).2.1,fun _ hx => ?_,
    fun _ hx => (m hx).2.2.2.1, fun _ hx => ?_, fun _ hx => ?_,
    fun _ hx z => (g hx z).1, fun _ hx z => (g hx z).2.1, fun _ hx z => (g hx z).2.2⟩
  · rw [h.b_eq,Frame.p,l]; exact (B.shows b w).speed
  · exact (m hx).2.2.1.trans (Complex.ofReal_exp _).symm
  · exact (m hx).2.2.2.2.1.trans (congrArg Complex.ofReal (h.pt_run (r hx)).dk.deriv.symm)
  · exact (m hx).2.2.2.2.2.trans (congrArg Complex.ofReal (h.focus (r hx)).deriv.symm)

end Book

end Expansion

/-- Analyticity on an arc, locally at any amplitude.
Only the parameters on the specified side need follow the ramp. -/
theorem extension [Primaries] {G : ℝ → Frame} {i : Bool} {a : ℝ} {v : Plane}
    (h : ∀ᶠ b in 𝓝 a, (G b).Works ∧ (G b).par i = ramp v b) :
    ∃ r > 0, ∃ ρ > 0, ∃ ε > 0, ∃ E : Ext,
      E.Good (Metric.ball (a:ℂ) r) ρ ε ∧
      ∀ b : ℝ, (b:ℂ) ∈ Metric.ball (a:ℂ) r → E.Realizes i (G b).pair b := by
  obtain ⟨w,e⟩ := h.self_of_nhds
  obtain ⟨B,g⟩ := Expansion.book (e ▸ w.clear i) _ h
  exact ⟨_,B.rp,_,B.wide,_,B.pos,B.extension,B.good,
    fun b m => B.realizes m (g b m).1 (g b m).2⟩

/-! ## The matching shot family -/

namespace Family

open Phase

/-- The two prescribed endpoint measures. -/
def send (s : Settle) :=
  target (goal (load (s true))) (goal (load (s false)))

/-- Given an aiming section, construct the matched frame. -/
def frame (f : Phase → Phase) (s : Settle) : Frame where
  par i := load (s i)
  seed
    | false => f (send s)
    | true => (f (send s)).rev

/-- Primary information depending only on that side's knob. -/
def half (x : Knob) : Pair.Half where
  c := base.c (load x)
  ehi := Primary.upper (load x)
  rad := {
    q y := if y ≤ base.c (load x) then (base.incoming (load x) y).q else 0
    k y := if y ≤ base.c (load x) then (base.incoming (load x) y).k else 0
    R y := if y ≤ base.c (load x) then (base.incoming (load x) y).R else 0
    l y := if y ≤ base.c (load x) then (base.incoming (load x) y).l else 0
    f y := if y ≤ base.c (load x) then (base.incoming (load x) y).f else 0
  }

/-- Use an open set of settings containing the zero-width subcritical
diagonal; we realize a pair at positive widths there, requiring
both sides vacuum or both live. -/
def deck (U : Set Phase) (f : Phase → Phase) : Deck where
  k := rate
  U := interior {s | (∀ i, 0 < (s i).1) →
    (∀ i, Clear (load (s i))) ∧ send s ∈ U}
  pair s := (frame f s).pair
  side _ := half

set_option backward.isDefEq.respectTransparency.types false in
theorem local_half (f : Phase → Phase) (s : Settle) (i : Bool) :
    (frame f s).pair.half i = half (s i) := by
  simp only [Pair.half,Frame.pair,Point.radial,half,Frame.pt,Frame.c,frame]
  congr 2 <;> funext y <;> split <;> rfl

variable {U : Set Phase} {f : Phase → Phase} {s : Settle}

theorem ready (h : (deck U f).Use s) :
    (∀ i, Clear (load (s i))) ∧ send s ∈ U :=
  (show s ∈ {s | (∀ i, 0 < (s i).1) → _} from interior_subset h.1) h.2.1

variable (m : Section U f)
include m

theorem works (h : (deck U f).Use s) : (frame f s).Works := by
  obtain ⟨l,r,e⟩ := m.seam _ (ready h).2
  have z : (f (send s)).E = 0 := congrArg Phase.q e
  have real := m.real _ (ready h).2
    (Phase.ext ((q_bar _).trans (map_zero _)) ((b_bar _).trans (map_zero _))
      ((n_bar _).trans (goal_real _)) ((m_bar _).trans (goal_real _)))
  refine ⟨(ready h).1,fun i j => ?_,?_,?_,?_,?_,?_⟩
  · simp only [frame,load_zero]
    cases i <;> cases j
    exacts [Iff.rfl,h.2.2,h.2.2.symm,Iff.rfl]
  · rintro (_|_); exact l; exact r
  · rintro (_|_); rfl; exact rev_rev _
  · rintro (_|_)
    · exact real
    · change bar (f _).rev = _
      rw [bar_rev,real]
      rfl
  · rintro (_|_); exact z; exact (E_rev _).trans z
  · rintro (_|_); exact congrArg Phase.n e; exact congrArg Phase.m e

theorem live (h : (deck U f).Use s) :
    ((deck U f).pair s).Live ↔ (s false).2 ≠ 0 :=
  ((works m h).live false).trans (not_congr (load_zero _))

variable [Primaries]

theorem smooth (g : ℝ → Settle) (x : ℝ) (c : ContDiffAt ℝ ∞ g x)
    (e : ∀ᶠ t in 𝓝 x, (deck U f).Use (g t)) :
    Pair.SmoothAt ((deck U f).pair ∘ g) x := by
  have h := e.self_of_nhds
  have l (i) := (load_cd (h.2.1 i)).comp (f := fun t => g t i) x (contDiffAt_pi.mp c i)
  have G (i) := ((ready h).1 i).goal_cd.comp (f := fun t => load (g t i)) x (l i)
  have y : ContDiffAt ℝ ∞ (send ∘ g) x :=
    (contDiffAt_const.prodMk (G true)).prodMk (contDiffAt_const.prodMk (G false))
  have z := (hol_real (eventually_of_mem (m.op.mem_nhds (ready h).2) m.diff)).comp
    (f := send ∘ g) x y
  refine Frame.Path.smooth (G := frame f ∘ g) ⟨e.mono fun _ => works m, l, ?_⟩
  rintro (_|_)
  · exact z
  · have d := (hol_real (.of_forall diff_rev)).comp x z
    exact d

/-- Analytic vacuum ramp at fixed width. -/
theorem arc (v : ℝ) (hv : 0 < v) (a : ℝ) (ha : 0 < a)
    (u : ∀ x ∈ Icc 0 a, Deck.diagonal v x ∈ (deck U f).U) (i : Bool) :
    Pair.Arc ((deck U f).scan v) i a := by
  have c : ContDiff ℝ ∞ (Deck.diagonal v) :=
    contDiff_pi.mpr fun _ => contDiff_const.prodMk contDiff_id
  have ev x hx : ∀ᶠ t in 𝓝 x, (deck U f).Use (Deck.diagonal v t) :=
    eventually_of_mem (c.continuous.continuousAt (isOpen_interior.mem_nhds (u x hx)))
      fun _ h => ⟨h,fun _ => hv,Iff.rfl⟩
  refine ⟨ha, fun x hx => (works m (ev x hx).self_of_nhds).valid,
    fun x hx => smooth m _ _ c.contDiffAt (ev x hx), fun x hx => ?_,
    fun _ _ => rfl, fun x hx => ?_, fun x hx => ?_⟩
  · exact (live m (ev x hx).self_of_nhds).trans ⟨fun n => hx.1.lt_of_ne n.symm, fun g => g.ne'⟩
  · exact (ev x hx).eventually_nhds.mono fun _ h =>
      ⟨(works m h.self_of_nhds).valid,smooth m _ _ c.contDiffAt h⟩
  · exact extension (G := frame f ∘ Deck.diagonal v) (v := (v⁻¹,normalize v))
      ((ev x hx).mono fun _ h => ⟨works m h,rfl⟩)

/-- Coverage all along the diagonal in the zero-width compactification. -/
theorem diagonal (a : ℝ) (ha : a ∈ (deck U f).range) : Deck.diagonal 0 a ∈ (deck U f).U := by
  let b := 1-rate (0,a)
  have hb : b ∈ Ico 0 1 :=
    ⟨sub_nonneg.mpr (rate_le a),sub_lt_self _ (ha.2 a (right_mem_Icc.mpr ha.1))⟩
  have g : ∀ᶠ x in Edge.atZero a, Clear (load x) :=
    eventually_nhdsWithin_iff.mpr (corridor ha.1 ha.2)
  rw [deck]
  dsimp only
  rw [mem_interior_iff_mem_nhds]
  let L := 𝓝[{s : Settle | ∀ i, 0 < (s i).1}] (Deck.diagonal 0 a)
  suffices e : ∀ᶠ s in L, (∀ i, Clear (load (s i))) ∧ send s ∈ U from
    eventually_nhdsWithin_iff.mp e
  have t (i : Bool) : Tendsto (fun s => s i) L (Edge.atZero a) :=
    (continuous_apply i).continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ h => h i
  have j i := (goal_thin a g).comp (t i)
  have y : Tendsto send L (𝓝 (target (dot b) (dot b))) :=
    (tendsto_const_nhds.prodMk_nhds (j true)).prodMk_nhds (tendsto_const_nhds.prodMk_nhds (j false))
  exact (eventually_all.mpr fun i => (t i).eventually g).and (y (m.op.mem_nhds (m.arc b hb)))

theorem good : (deck U f).Good where
  cont := rate_cont
  start := lt_of_lt_of_eq zero_lt_one start.symm
  decay := decay
  isOpen := isOpen_interior
  diag := diagonal m
  valid _ h := (works m h).valid
  live _ := live m
  rate _ h i := ((works m h).κ i).trans
    ((rate_pos_width (h.2.1 i)).trans (floor_eq ((ready h).1 i).gap)).symm
  half s _ := local_half f s
  long B := by
    obtain ⟨δ,pos,g⟩ := long B
    refine ⟨δ,pos,fun s h i r => g _ ((ready h).1 i) ?_⟩
    exact lt_of_eq_of_lt ((works m h).κ i).symm r
  smooth := smooth m
  arc := arc m

end Family

/-- Staircase construction on the shot family. -/
public theorem shooting [Primaries] [Matching] : Pair.Shooting :=
  let ⟨_,_,m⟩ := Matching.exists_section
  (Family.good m).shooting

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Shooter.shooting

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
