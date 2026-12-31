module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.HamiltonJacobi
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvRay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvSolve


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Filter HamiltonJacobi Packet
open scoped FastPack FastCache

variable [Scale]

/-!
## Basics of the fast iteration

The qualitative step used by both the pure and masked solves. For
convergence we only need a strict inclusion of an iteration box.
-/

section
open Topology
open scoped Pointwise

variable {w : Width} {u : Wind} {a : Seed} {h : V} {b : Qpkt}

/-! ### Uniform motion
Back-shift for the free sweep. -/

section
open PacketClock
variable (t : 𝓡)

def lag : Qpkt := t • 1 - Pack.single 0 (clock qSlab)
def Wind.glide (u : Wind) (t : 𝓡) := lag t * u.p

lemma lag_apply {x} (hx : x ∈ qSlab.dom) : lag t 0 x = (t - Frame.t x : 𝓡) := by
  simp [lag, clock_apply hx]
  simp [Pack.one_apply, Algebra.smul_def]

lemma sole_lag : Sole (lag t) := (Sole.one.smul _).sub (.single_zero _)

lemma pd_lag (v) (hv : Frame.t v = 0) : pd v (lag t) = 0 := by
  rw [lag, map_sub, LinearMapClass.map_smul_of_tower, pd_one, pd_single, pd_zero _ hv]
  simp

lemma dt_lag : dt (lag t) = -1 := by
  rw [lag, map_sub, LinearMapClass.map_smul_of_tower, pd_one, pd_single, pd_clock]
  simp [show (TrigonometricField.const 1 : TrigonometricField qSlab) =
    1 from rfl, Pack.single_zero_one]

lemma pale_lag {t} (ht : ‖t‖ ≤ ‖emissionTimescale‖) : Pale .narrow (lag t) ‖emissionTimescale‖ :=
  have h : Pale .narrow (Pack.single 0 (clock qSlab)) ‖emissionTimescale‖ :=
    ⟨(Sole.single_zero _).wOver ((Pack.norm_single ..).trans_le (norm_clock _)), clock_macro _ _,
      by rw [Pack.star_single, neg_zero, star_clock]⟩
  ((Pale.one.smul _).sub h).mono (max_le ((mul_one _).trans_le ht) le_rfl)

lemma glide_cost {t} (ht : ‖t‖ ≤ ‖emissionTimescale‖) {v} (hv : Frame.t v = 0) :
    max ‖pd v (u.glide t)‖ ‖pd v (0 : Qpkt)‖ ≤ ‖emissionTimescale‖ * ‖pd v u.p‖ := by
  rw [Wind.glide, pd_mul, pd_lag _ _ hv, zero_mul, zero_add, map_zero, norm_zero]
  exact max_le ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right (pale_lag ht).norm (norm_nonneg _))) (by positivity)

lemma Wind.sole_glide (u : Wind) : Sole (u.glide t) := (sole_lag t).mul (.single_zero _)

namespace Wind.Fair
variable (hu : u.Fair)
include hu

lemma dz_glide : dz (u.glide t) = 0 := by
  rw [glide, pd_mul, pd_lag _ _ Frame.t_ez, hu.dz_p, mul_zero, zero_mul, add_zero]

lemma dt_glide : dt (u.glide t) = -u.p := by
  rw [glide, pd_mul, dt_lag, hu.dt_p, mul_zero, add_zero, neg_one_mul]

variable {t} (ht : ‖t‖ ≤ ‖emissionTimescale‖)
include ht

lemma glide : Pale .narrow (u.glide t) (‖P‖ * ‖emissionTimescale‖) :=
  ((pale_lag ht).mul hu.p).mono (mul_comm ..).le

private lemma freeData : SweepData (axial u.p) (axial (u.glide t)) u.profile := by
  have z : grad (u.glide t) = 0 := Prod.ext (hu.dz_glide t) (u.sole_glide t).da_eq
  refine ⟨⟨rm hu.p, .zero⟩, ⟨rm (hu.glide ht), .zero⟩, ?_, ?_, ?_,
    fun _ _ _ => map_zero _, hu.speed, ⟨0, zero_lt_one, ?_⟩, ?_, fun _ _ _ => map_zero _⟩
  · exact Prod.ext (by simp [axial, along_apply, z, hu.dt_glide]) (by simp [axial])
  · have v : vgrad (axial (u.glide t)) = 0 := Prod.ext z (map_zero grad)
    rw [Jac_sub, v, norm_zero]
    exact zero_lt_one
  · intro v hv ht' _
    refine (glide_cost ht ht').trans ?_
    rw [Wind.p, pd_single, Pack.norm_single]
    trop [hu.speed.small v hv]
  · simp [axial, Wind.p]
  · intro x hx _
    simp only [axial, Wind.p, sub_self, map_zero, norm_zero]
    exact lt_max_of_lt_left (zero_lt_one.trans_le (hu.fast x hx))

end Wind.Fair
end

/-! ### Validity -/

namespace Seed.Sound
variable (ha : a.Sound u w) (hu : u.Fair)
include ha hu

lemma scaled_force : VGood w (u.s • a.force) :=
  (rm hu.s.widen).vmul_good ha.force.good

lemma response (hx : VGood w h) :
    Good w (a.energy u h) ∧ VGood w (a.v u h - a.root.v) := by
  have g : Good w (a.Y - a.root.Y) := by
    rw [Y, add_sub_cancel_left]
    exact (rm ha.Z).good ha.silent
  obtain ⟨e, v⟩ := ha.near.response ha.calm.near (rm (ha.calm.graph _).pale)
    (ha.calm.k hu).widen.rm g ((rm hu.p.widen).vmul_good hx)
  rw [Root.k, ha.calm.near.vel_mom] at v
  exact ⟨(((rm hu.s.widen).pow 2).mul_good e).sub hx.1, v⟩

lemma energy_good (hx : VGood w h) : Good w (a.energy u h) := (ha.response hu hx).1

lemma vel' (hx : VGood w h) : VGood w (a.v' u h - a.root.v' u) := by
  rw [v', Root.v', ← smul_sub]
  exact (rm hu.s.widen).vmul_good (ha.response hu hx).2

lemma macro_v (hx : VGood w h) : VMacro w (a.v' u h) :=
  sub_add_cancel (a.v' u h) _ ▸
    (ha.vel' hu hx).rm.add (ha.calm.v_bound hu).widen.rm

lemma flux_good (hx : VGood w h) (hb : Good w b) : VGood w (a.flux u h b) := by
  rw [flux_eq]
  have dv := ha.vel' hu hx
  have hv := ha.macro_v hu hx
  exact ((rm ha.calm.mass.widen).vmul_good dv).add (hb.vmul_rm (hv.sub ⟨.one, .zero⟩))

end Seed.Sound

def Vertex.Valid (x : Vertex) (w : Width) := VGood w x.1 ∧ Good w x.2
lemma Vertex.valid_zero : Vertex.Valid 0 w := ⟨.zero, .zero⟩

section

namespace Wind.Fair

lemma ret_good (hu : u.Fair) (hb : Good w b) : Good w (u.ret b) := by
  cases w
  · exact hu.speed.static.law.good hb
  have h := hu.freeData (t := 0) (by rw [norm_zero]; exact norm_nonneg _)
  obtain ⟨g, hg, rfl⟩ := h.onto _ hb
  simpa [ret, along_apply, axial, dot, Wind.p, hu.speed.toFlat.law.left hg.silent] using hg

lemma retV_good (hu : u.Fair) (hx : VGood w h) : VGood w (u.retV h) :=
  ⟨hu.ret_good hx.1, hu.ret_good hx.2⟩

lemma N_good (hu : u.Fair) (hb : Good w b) : VGood w (u.N b) :=
  (rm hu.p.widen).vmul_good (hu.ret_good hb).grad

lemma Ndiv_good (hu : u.Fair) (hx : VGood w h) : Good w (u.Ndiv h) :=
  (hu.N_good hx.1).1.add (hu.N_good hx.2).2

end Wind.Fair

lemma Seed.Sound.valid {cut : Qpkt} {x : Vertex} (ha : a.Sound u w) (hu : u.Fair)
    (hc : RMacro w cut) (hx : x.Valid w) : (a.step u cut x).Valid w :=
  ⟨hc.vmul_good ((hu.retV_good (ha.scaled_force hu)).sub
    (hu.N_good (ha.energy_good hu hx.1))),
   (hc.mul_good (hu.Ndiv_good (ha.flux_good hu hx.1 hx.2))).neg⟩

end

/-! ### Analyticity -/

-- Specialization for speed.
lemma scale_disc (s : Qpkt) {f : 𝓡 → V} (hd : Disc f) : Disc (fun x => s • f x) :=
  (Disc.const _).smul hd

structure Arc (u : Wind) (w : Width) (r : 𝓡 → Seed) : Prop where
  disc : Disc r
  sound (x) (hx : ‖x‖ < 1) : (r x).Sound u w

namespace Arc
variable {r : 𝓡 → Seed} (hr : Arc u w r)
include hr

lemma Y : Disc (fun x => (r x).Y) := hr.disc.fst.fst.add hr.disc.snd.fst

lemma shift : Disc (fun x => (r x).root.shift) := hr.disc.fst.snd.fst

lemma J : Disc (fun x => (r x).root.J) := (.add (.const _) (hr.shift.cmap dz))

lemma bed_v : Disc (fun x => (r x).root.v) :=
  ((hr.shift.cmap dt).neg.mul (hr.J.inverse fun x hx => (hr.sound x hx).calm.Jsmall)).prodMk
    (.const _)

lemma bed_k : Disc (fun x => (r x).root.k) :=
  disc_mom (fun x hx => (hr.sound x hx).calm.near) hr.disc.fst.fst hr.bed_v

variable {f : 𝓡 → V} {g : 𝓡 → Qpkt}

lemma k (hf : Disc f) : Disc (fun x => (r x).k u (f x)) :=
  hr.bed_k.add (scale_disc _ hf)

lemma v (hf : Disc f) : Disc (fun x => (r x).v u (f x)) :=
  disc_vel (fun x hx => (hr.sound x hx).near) hr.Y (hr.k hf)

lemma energy (hf : Disc f) : Disc (fun x => (r x).energy u (f x)) :=
  ((Disc.const _).mul ((disc_ham (fun x hx => (hr.sound x hx).near) hr.Y (hr.k hf)).sub
    (disc_ham (fun x hx => (hr.sound x hx).calm.near) hr.disc.fst.fst hr.bed_k))).sub hf.fst

lemma flux (hf : Disc f) (hg : Disc g) : Disc (fun x => (r x).flux u (f x) (g x)) :=
  have mv := hr.disc.fst.snd.snd
  ((mv.add hg).smul ((scale_disc _ (hr.v hf)).sub (.const _))).sub
    (mv.smul ((scale_disc _ hr.bed_v).sub (.const _)))

lemma step (cut) {z : 𝓡 → Vertex} (hz : Disc z) :
    Disc (fun x => (r x).step u cut (z x)) :=
  have d : Disc (fun x => (r x).drive u) :=
    (scale_disc _ hr.disc.snd.snd).cmap _
  have b := hr.flux hz.fst hz.snd
  (scale_disc _ (d.sub ((hr.energy hz.fst).cmap _))).prodMk
    ((Disc.const _).mul ((b.fst.cmap u.N).fst.add (b.snd.cmap u.N).snd)).neg

end Arc

/-! ### Convergence by strict inclusion -/

/-- Qualitative convergence of the iteration in an admissible width. -/
structure Settled (a : Seed) (u : Wind) (w : Width) (cut : Qpkt) : Prop where
  sound : a.Sound u w
  cut_rm : RMacro w cut
  fixed : a.step u cut (a.vertex u cut) = a.vertex u cut
  valid : (a.vertex u cut).Valid w
  tendsto : Tendsto (fun n => (a.step u cut)^[n] 0) atTop (𝓝 (a.vertex u cut))

lemma Arc.vertex {cut : Qpkt} {r : 𝓡 → Seed} (hr : Arc u w r)
    (h : ∀ x, ‖x‖ < 1 → Settled (r x) u w cut) :
    Disc (fun x => (r x).vertex u cut) := by
  exact disc_iter (fun x hx => (h x hx).tendsto) (fun _ => True) trivial fun _ d _ =>
    ⟨hr.step cut d, fun _ _ => trivial⟩

/-- Settlement within uniform costs. -/
structure Paid (a : Seed) (u : Wind) (w : Width) (cut : Qpkt) (t m : ℝ) : Prop
    extends Settled a u w cut where
  momentum : VPale w (a.vertex u cut).1 t
  mass : Pale w (a.vertex u cut).2 m
  drift : VPale w (a.v' u (a.vertex u cut).1 - u.aim) t

/-- How strictly to map the box. -/
abbrev shrink := cpowN (-0.0001)

variable {r : ℝ}

lemma VPale.on (hh : VPale w h r) (z) : VOn z h r :=
  ⟨SpinPadding.on hh.1 z, SpinPadding.on hh.2 z⟩

lemma pale_of (hb : RMacro w b) (g : ∀ z, On z b r) : Pale w b r :=
  ⟨fun x hx _ => g _ x hx (mem_zPatch_self x), hb.macro, hb.real⟩

private lemma stretch {z} (g : On z b (‖shrink‖ * r)) : On z (shrink⁻¹ • b) r := by
  have e : ‖shrink⁻¹‖ * (‖shrink‖ * r) = r := by
    rw [norm_inv, inv_mul_cancel_left₀ (show 0 < ‖shrink‖ by tfast).ne']
  exact (g.smul _).mono ⟨e.le, e.le, e.le⟩

/-- For convergence, choose local sizes that fit the input. It
suffices to verify that energy and flux estimates at these sizes
pay for one iteration step, with room to spare. -/
lemma Seed.Sound.settle (ha : a.Sound u w) (hu : u.Fair) {cut} (hc : RMacro w cut)
    {t m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) {d : 𝓡 → ℝ} {e : ℝ}
    (fit : ∀ z, Fit a u z (d z) e) (cap : ∀ z, d z * e ≤ t)
    (pay : ∀ x : Vertex, x.Valid w → VPale w x.1 t → Pale w x.2 m →
      (∀ z, Bill a u z (d z) e x) → ∀ z,
        VOn z (a.step u cut x).1 (‖shrink‖ * (d z * e)) ∧
        On z (a.step u cut x).2 (‖shrink‖ * m)) :
    Paid a u w cut t m ∧ ∀ z, Bill a u z (d z) e (a.vertex u cut) := by
  let box := {x : Vertex | x.Valid w ∧ ∀ z, VOn z x.1 (d z * e) ∧ On z x.2 m}
  have velBound {v} (g : VMacro w v) (h : ∀ z, VOn z v (d z * e)) : VPale w v t :=
    ⟨pale_of g.1 fun z => (h z).1.le (cap z), pale_of g.2 fun z => (h z).2.le (cap z)⟩
  have size {x} (hx : x ∈ box) : VPale w x.1 t ∧ Pale w x.2 m :=
    ⟨velBound hx.1.1.rm fun z => (hx.2 z).1,
     pale_of hx.1.2.rm fun z => (hx.2 z).2⟩
  have hb : IsBox box := by
    refine IsTest.box (.and (.prod (.prod (.good w) (.good w)) (.good w)) (.all fun z => ?_))
      (max t m) (fun _ hx => max_le_max (size hx).1.norm (size hx).2.norm)
    exact .prod (.prod (.wOver (Cost.const_nonneg (fit z).nonneg) ..)
      (.wOver (Cost.const_nonneg (fit z).nonneg) ..)) (.wOver (Cost.const_nonneg hm) ..)
  have bill {x} (hx : x ∈ box) (z) := (fit z).bill hu ha (hx.2 z).1 ((hx.2 z).2.le hm')
  have rig : RigOn (a.step u cut) box := fun _ hp _ =>
    Arc.step (r := fun _ => a) (w := w) ⟨.const _, fun _ _ => ha⟩ cut hp
  have step : MapsTo (a.step u cut) box (shrink • box) := by
    intro x hx
    have g := ha.valid hu hc hx.1
    refine ⟨_, ⟨⟨g.1.smul _, g.2.smul _⟩, ?_⟩, smul_inv_smul₀ (cpowN_pos _).ne' _⟩
    intro z
    obtain ⟨v, p⟩ := pay x hx.1 (size hx).1 (size hx).2 (bill hx) z
    exact ⟨⟨stretch v.1, stretch v.2⟩, stretch p⟩
  obtain ⟨x, hx, f, l⟩ := hb.fixed_strict rig (by tfast) step
  have eq : a.vertex u cut = x := (l 0 hb.zero).limUnder_eq
  subst x
  have aim : VMacro w u.aim := ⟨rm hu.target.widen, .zero⟩
  exact ⟨⟨⟨ha, hc, f, hx.1, l 0 hb.zero⟩, (size hx).1, (size hx).2,
    velBound ((ha.macro_v hu hx.1.1).sub aim) fun z => (bill hx z).drift⟩, bill hx⟩

end

/-!
## Equations of the fast iteration

For the fixed point, momentum is closed and evolves with the
prescribed force; the continuity residual is the same as at
the bed. When using a mask we work on any open set where it is
inactive.

We package Y, k, m as a slice (an output). Later we will compare
the outputs of different runs, even including the wet solver, on
such regions.
-/

abbrev Slice := Qpkt × V × Qpkt

namespace Slice
variable (z : Slice)

abbrev Y := z.1
abbrev k := z.2.1
abbrev m := z.2.2
def v := vel z.Y z.k
def res := resid z.Y z.k
def continuity := cont z.v z.m

end Slice

def Root.res (r : Root) := resid r.Y r.k
def Root.continuity (r : Root) := cont r.v r.m

namespace Seed
variable (a : Seed)

def target := a.root.res + a.force
def slice (u : Wind) (x : Vertex) : Slice :=
  (a.Y, a.k u x.1, a.m x.2)

def state (u : Wind) (cut : Qpkt) := a.slice u (a.vertex u cut)

end Seed

/-- Dynamics relative to seed, possibly on a restricted region,
with good increments globally. -/
structure Answers (a : Seed) (w : Width) (R : Set StripPoint) (z : Slice) : Prop where
  area : z.Y = a.Y
  near : Near z.Y
  k : VGood w (z.k - a.root.k)
  v : VGood w (z.v - a.root.v)
  m : Good w (z.m - a.root.m)
  res : VAgree R z.res a.target
  continuity : Agree R z.continuity a.root.continuity

variable {R : Set StripPoint}

variable {u : Wind}

namespace Wind.Fair

lemma free (u : Wind) (f) : along (axial u.p) f = dt f + u.p * dz f := by
  simp [along_apply, dot, axial]

lemma valong_closed {x} (hx : Closed x) :
    valong (axial u.p) x = vt x + u.p • grad x.1 :=
  Prod.ext (free ..) (by rw [valong_snd, free, hx]; rfl)

variable (hu : u.Fair)
include hu

lemma along_p (x) : along x u.p = 0 := by rw [along_apply, hu.dt_p, hu.grad_p, dot_zero, add_zero]

lemma grad_pmul (f) : grad (u.p * f) = u.p • grad f := by
  rw [grad_mul, hu.grad_p, smul_zero, zero_add]

lemma N_closed (f) : Closed (u.N f) := (Closed.grad _).smul hu.grad_p

lemma right {f} (hf : Silent f) : along (axial u.p) (u.ret f) = f := by
  rw [free]
  exact hu.speed.toFlat.law.right hf

lemma N_eq {f} (hf : Silent f) : u.N f = u.p • u.retV (grad f) :=
  congrArg (a₁ := grad (u.ret f)) (u.p • ·)
    (Prod.ext (hu.speed.toFlat.law.dz hf) (InverseSweeps.da_op ..))

lemma rightV {x} (hx : VSilent x) : valong (axial u.p) (u.retV x) = x :=
  Prod.ext (hu.right hx.1) (hu.right hx.2)

lemma rightN {f} (hf : Silent f) : valong (axial u.p) (u.N f) = u.p • grad f := by
  rw [hu.N_eq hf, valong_smul, hu.along_p, zero_smul, zero_add,
    hu.rightV (show VSilent (grad f) from ⟨hf.dz, hf.da⟩)]

end Wind.Fair

def div (x : V) := dz x.1 + da x.2
lemma div_sub (x y) : div (x - y) = div x - div y := by
  rw [div, Prod.fst_sub, Prod.snd_sub, map_sub, map_sub, sub_add_sub_comm]; rfl

lemma cont_div (v m) : cont v m = dt m + div (m • v) := by
  rw [cont, add_assoc]
  rfl

namespace Wind.Fair
variable (hu : u.Fair)
include hu

lemma rightDiv {x} (hx : VSilent x) :
    along (axial u.p) (u.Ndiv x) = div (u.p • x) := by
  rw [Wind.Ndiv, map_add, ← valong_fst, ← valong_snd, hu.rightN hx.1, hu.rightN hx.2,
    ← hu.grad_pmul, ← hu.grad_pmul]
  rfl

lemma ret_closed {x} (h : Closed x) (hx : VSilent x) : Closed (u.retV x) := by
  change dz (InverseSweeps.op u.profile x.2) = da (InverseSweeps.op u.profile x.1)
  rw [hu.speed.toFlat.law.dz hx.2, h, InverseSweeps.da_op]

end Wind.Fair

variable {w : Width} {a : Seed}

namespace Seed

lemma flux_scale (a : Seed) (hu : u.Fair) (x b) :
    u.p • a.flux u x b =
      a.m b • a.v u x - a.root.m • a.root.v - axial (u.p * b) := by
  rw [flux, smul_sub, smul_comm u.p, smul_comm u.p,
    smul_sub u.p, smul_sub u.p, v', Root.v', hu.cancelV, hu.cancelV,
    smul_sub, smul_sub, sub_sub_sub_comm, ← sub_smul, m, add_sub_cancel_left]
  rw [smul_smul, mul_comm b]
  congr 1
  exact Prod.ext (mul_one _) (mul_zero _)

lemma energy_scale (a : Seed) (hu : u.Fair) (x) :
    u.p • (u.p • grad (a.energy u x)) =
      grad (ham a.Y (a.k u x)) - grad (ham a.root.Y a.root.k)
        - u.p • (u.p • grad x.1) := by
  rw [energy, map_sub, smul_sub, smul_sub,
    ← hu.grad_pmul, ← hu.grad_pmul, sq, mul_assoc u.s, hu.cancel, hu.cancel, map_sub]

lemma step_one (a : Seed) (u) (x) :
    a.step u 1 x =
      (a.drive u - u.N (a.energy u x.1), -u.Ndiv (a.flux u x.1 x.2)) := by
  rw [step, one_smul, one_mul]

/-! Decomposition: constant transport plus lower-cost nonlinearities.
Momentum transport appears as such on closed forms. -/

lemma slice_cont (a : Seed) (hu : u.Fair) (x : Vertex) :
    (a.slice u x).continuity =
      a.root.continuity + (along (axial u.p) x.2 + div (u.p • a.flux u x.1 x.2)) := by
  have e : div (axial (u.p * x.2)) = u.p * dz x.2 := by simp [div, axial, pd_mul, hu.dz_p]
  change HamiltonJacobi.cont (a.v u x.1) (a.m x.2) = _
  rw [Root.continuity, cont_div, cont_div, Wind.Fair.free, flux_scale _ hu, div_sub, div_sub,
    e, m, map_add]
  abel

lemma slice_res (a : Seed) (h : Closed a.root.k) (hu : u.Fair) (x : Vertex) :
    (a.slice u x).res = a.root.res +
      u.p • (vt x.1 + u.p • grad x.1.1 + u.p • grad (a.energy u x.1))
      + curlAct (a.v u x.1) (a.k u x.1) := by
  change resid a.Y (a.k u x.1) = _
  rw [resid, v, add_left_inj, Root.res, resid, h.curlAct, smul_add, smul_add, energy_scale _ hu,
    k, map_add, vt_smul, hu.dt_p, zero_smul]
  abel

namespace Sound
variable (ha : a.Sound u w) (hu : u.Fair)
include ha hu

/-! ### Verifying the equations -/

lemma step_closed (x) : Closed (a.step u 1 x).1 := by
  rw [step_one]
  exact (hu.ret_closed (ha.force.closed.smul hu.grad_s)
    (ha.scaled_force hu).silent).sub (hu.N_closed _)

lemma k_closed (x) : Closed (a.k u (a.step u 1 x).1) :=
  ha.calm.closed.add ((ha.step_closed hu x).smul hu.grad_p)

variable {x : Vertex}

lemma answers (hx : x.Valid w) (ho : IsOpen R)
    (hg : VAgree R x.1 (a.step u 1 x).1) (hb : Agree R x.2 (a.step u 1 x).2) :
    Answers a w R (a.slice u x) := by
  refine ⟨rfl, ha.near, ?_, (ha.response hu hx.1).2, ?_, ?_, ?_⟩
  · change VGood _ (a.root.k + _ - _)
    rw [add_sub_cancel_left]
    exact (rm hu.p.widen).vmul_good hx.1
  · change Good _ (a.root.m + _ - _)
    rw [add_sub_cancel_left]
    exact hx.2
  · have hk : VAgree R (a.k u x.1) (a.k u (a.step u 1 x).1) :=
      VAgree.refl.add (hg.mul same)
    have c := VAgree.refl (x := a.v u x.1) |>.curlAct hk ho
    rw [(ha.k_closed hu x).curlAct] at c
    have d := (hg.vt ho).add ((VAgree.grad hg.1 ho).mul (same (f := u.p)))
    rw [← Wind.Fair.valong_closed (ha.step_closed hu x)] at d
    rw [slice_res a ha.calm.closed hu]
    refine ((VAgree.refl.add ((d.add .refl).mul same)).add c).trans (.of_eq ?_)
    simp only [step_one, drive, map_sub, hu.rightV (ha.scaled_force hu).silent,
      hu.rightN (ha.energy_good hu hx.1).silent, sub_add_cancel, hu.cancelV, target, add_zero]
  · rw [slice_cont a hu, Wind.Fair.free]
    refine (same.add (((hb.dt ho).add (same.mul (hb.dz ho))).add same)).trans (.of_eq ?_)
    rw [← Wind.Fair.free]
    simp only [step_one, map_neg, hu.rightDiv (ha.flux_good hu hx.1 hx.2).silent,
      neg_add_cancel, add_zero]

end Sound
end Seed

namespace Settled

variable {cut : Qpkt} (h : Settled a u w cut)
include h

lemma answers (hu : u.Fair) (ho : IsOpen R) (hc : Agree R cut 1) :
    Answers a w R (a.state u cut) := by
  apply h.sound.answers hu h.valid ho
  · conv => arg 2; rw [← h.fixed]
    exact VAgree.refl.mul hc
  · conv => arg 2; rw [← h.fixed]
    exact (hc.mul same).neg

end Settled

lemma Arc.slice {r : 𝓡 → Seed} (hr : Arc u w r)
    {x : 𝓡 → Vertex} (hx : Disc x) :
    Disc (fun t => (r t).slice u (x t)) :=
  hr.Y.prodMk ((hr.k hx.fst).prodMk (hr.disc.fst.snd.snd.add hx.snd))

lemma Arc.state {cut : Qpkt} {r : 𝓡 → Seed} (hr : Arc u w r)
    (h : ∀ x, ‖x‖ < 1 → Settled (r x) u w cut) :
    Disc (fun x => (r x).state u cut) := hr.slice (hr.vertex h)

lemma Arc.velocity {cut : Qpkt} {r : 𝓡 → Seed} (hr : Arc u w r)
    (h : ∀ x, ‖x‖ < 1 → Settled (r x) u w cut) :
    Disc (fun x => ((r x).state u cut).v) := hr.v (hr.vertex h).fst

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
