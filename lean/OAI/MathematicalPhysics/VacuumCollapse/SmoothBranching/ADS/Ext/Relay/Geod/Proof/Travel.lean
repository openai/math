module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Shaft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Sense

/-!
# Safe paths and assembling the geodesic toolkit

Last step of `Geod.Theory`: analytic travel on stable paths. First
we get a criterion for arc propagation (`Travel.corridor`). This allows
a varying family of metrics and varying units. Next, through a `Safe`
path we can perturb the data and metric (the latter with a joint
analytic price hypothesis). Use the ordinary stability theory with
a smaller tank, then the corridor criterion. We do this at every
slightly interior price, for full-width holomorphy.

See also the rendering proof in `Proof.Rays` (`sailRead`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]

namespace Travel
open scoped RealArith

-- Internal; allow using all relevant contracts throughout

set_option linter.unusedSectionVars false
variable [ArcTheory] [GenericTheory] [SolveTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [ElemTheory] [StabilityAPI]

/-! ## Safe paths inherit to prefixes -/

variable {h : ℝ} {t : K}

theorem subtime {w : Scale} {g : Background K} {z s} (S : Safe h w g z s)
    (ht : t ∈ Icc (0 : K) 1) : Safe h w g z (s*t) := by
  obtain ⟨B,r,L,a,b,c⟩ := S.tank
  have eq : track g z (s*t) = fun u => track g z s (t*u) := by
    funext u; rw [track, mul_assoc, track]
  refine ⟨S.nonneg, S.pays,
    S.reach.flow.mono (uIcc_subset_uIcc left_mem_uIcc (short_mul s ht)),
    ⟨B,r,fun u => L (t*u), ?_, ?_, c⟩, ?_⟩
  · have hl := (LiftsOn.const t).mul (LiftsOn.id (U := Icc (0 : K) 1))
    have m : MapsTo (fun u => t*u) (Icc 0 1) (Icc 0 1) := fun _ => shorter ht
    rw [eq]
    refine { a with
      major := fun hu => a.major (m hu)
      lifts_major := a.lifts_major.comp hl m
      budget := b t ht
      lifts := a.lifts.comp hl m
      time := ?_
      momentum := fun hu => a.momentum (m hu)
      breathes := a.breathes.mono ?_
      bounds := fun hu => a.bounds (m hu) }
    · rw [Scale.time, ← mul_assoc, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans a.time
    rintro _ ⟨_,hu,k⟩
    exact ⟨_,m hu,k⟩
  · intro u hu; simp_rw [← mul_assoc]
    exact b _ (shorter ht hu)
  · intro u hu; rw [eq]; exact S.hol _ (shorter ht hu)

/-! ## Arc travel

Follows from `arc_solution`, using centered normalized units.
-/

structure Lane (d : ℝ) where
  w : K → Scale
  g : K → Background K
  z : K → Phase K
  s : K → K
  c : K → K → Phase K
  pass : Corridor d w g z s c

namespace Lane
variable {d : ℝ} (j : Lane d) {p : K}

def o (p : K) : Phase K := ((j.z p).1,0)
def center (p) := readPath (j.w p) (j.c p) (j.o p)
def y (p) := readPath (j.w p) (track (j.g p) (j.z p) (j.s p)) (j.o p)
def f (p) := odeField (j.w p) (j.g p) (j.s p) (j.o p)
def put (p) (x) := (j.w p).re x + j.o p

theorem pos (hp : p ∈ delta) : (j.w p).Positive :=
  let ⟨_,_,_,a,_⟩ := j.pass.tank p hp
  a.positive

theorem centerArc (ht : t ∈ Icc (0 : K) 1) :
    Arc (fun p => j.center p t) :=
  let k := j.pass.center t ht
  let w := j.pass.scales
  (w.arc_x_inv.smul k.fst).pair (w.arc_p_inv.smul k.snd)

theorem close (hp : p ∈ delta) (ht : t ∈ Icc (0 : K) 1) :
    j.y p t ∈ disc d (j.center p t) := by
  rw [mem_disc, y, center, readPath, readPath, ← Scale.un_sub, sub_sub_sub_cancel_right]
  exact j.pass.close p hp t ht

theorem ball (hp : p ∈ delta) (ht : t ∈ Icc (0 : K) 1)
    {x} (hx : x ∈ disc d (j.center p t)) {r} (hr : Low d r) (hn : 0 < r) :
    size (x - j.y p t) ≤ r := by
  rw [← disc_eq (j.close hp ht)] at hx
  exact highSize (mem_disc.mp hx) hr hn.le

theorem soft (hp : p ∈ delta) (ht : t ∈ Icc (0 : K) 1) :
    ∃ L, FlowSoftZ (j.f p) (uIcc 0 t) (fun u => disc d (j.center p u)) L :=
  let ⟨_,_,_,a,l⟩ := j.pass.tank p hp
  let ⟨_,m⟩ := a.some_soft (j.o p)
  ⟨_,m.mono (Geod.segment ht)
    (fun _ hu _ hx => j.ball hp (Geod.segment ht hu) hx l a.pos_r)⟩

theorem inTube (hp : p ∈ delta) (ht : t ∈ Icc (0 : K) 1)
    {x} (hx : x ∈ disc d (j.center p t)) :
    Cheap (j.g p (j.put p x).1) ∧ HolAt (j.g p) (j.put p x).1 := by
  obtain ⟨_,_,_,a,l⟩ := j.pass.tank p hp
  have b := j.ball hp ht hx l a.pos_r
  rw [y, ← size_readPath a.positive] at b
  have k := (a.positive.un_sub_le.mp b).1
  exact ⟨cheap (a.bounds ht k), a.breathes.atZ ⟨t,ht,k⟩⟩

section
variable (ht : t ∈ Icc (0 : K) 1) {x : K → Phase K} (a : Arc x)
  (m : ∀ p ∈ delta, x p ∈ disc d (j.center p t))
include a m ht

theorem metric {v : K4} (hv : High d v) :
    Arc (fun p => j.g p ((j.put p (x p)).1 + (j.w p).x • v)) := by
  refine (j.pass.metric t ht _ ((a.sub (j.centerArc ht)).fst.add (.const v))
    (fun p hp => (mem_disc.mp (m p hp)).fst.add hv)).congr ?_
  intro p hp
  apply congrArg (j.g p)
  simp only [Prod.fst_sub, center, readPath, Scale.un, smul_add, smul_sub,
    smul_inv_smul₀ (j.pos hp).hx.ne', put, Scale.re, Prod.fst_add]
  abel

theorem grad :
    Arc (fun p => gradG (j.w p) (j.g p) (j.put p (x p)).1) := by
  refine arc_pi_iff.mpr fun i => ?_
  refine arc_of_hasDifZ (f := j.g) (x := fun p => (j.put p (x p)).1)
    (v := fun p => (j.w p).x • Pi.single i 1)
    (fun p hp => ((j.inTube hp ht (m p hp)).2.hasDifZ _).dir_smul _) ?_
  filter_upwards [eventually_high_nhdsZ d] with s hs
  rw [sub_zero] at hs
  simpa only [smul_comm _ s] using
    j.metric ht a m ((hs.smul_price (price_single i)).mono (add_zero _).ge)

theorem field : Arc (fun p => j.f p t (x p)) := by
  let J (p) := spot (j.w p) (j.g p) (j.s p) (j.put p (x p))
  have g : Arc (fun p => (J p).g) := by
    simpa only [J, spot, smul_zero, add_zero] using j.metric ht a m High.zero
  have inv := arcCheap g (fun p hp => (j.inTube hp ht (m p hp)).1)
  have w := j.pass.scales
  have v : Arc (fun p => (J p).v) :=
    (inv.mulVecZ (w.arc_p_inv.smul ((w.arc_p.smul a.snd).add (.const 0)))).neg
  have time : Arc (fun p => (J p).τ) := by
    simp only [J, spot, Scale.time, div_eq_mul_inv]
    exact (w.arc_p.mul w.arc_x_inv).mul j.pass.time
  have speed : Arc (fun p => (J p).speed) := by
    refine v.pair (arc_pi_iff.mpr fun i => ?_)
    simp only [div_eq_mul_inv]
    exact (v.dotZ (((j.grad ht a m).apply i).mulVecZ v)).neg.mul (.const _)
  exact (time.smul speed).congr (fun _ hp => spot_rhs (j.pos hp) ..)

end

theorem start : Arc (fun p => j.y p 0) := by
  simp only [y, readPath, o, Scale.un, track_zero, Prod.fst_sub, Prod.snd_sub, sub_zero,
    sub_self, smul_zero]
  exact (Arc.const _).pair (j.pass.scales.arc_p_inv.smul j.pass.momentum)

theorem arc (ht : t ∈ Icc (0 : K) 1) :
    Arc (fun p => track (j.g p) (j.z p) (j.s p) t - j.o p) := by
  have sub := Geod.segment ht
  have y := arc_solution (F := j.f) (y := j.y) (c := j.center)
    (fun p hp => (solves_rescaled (j.pos hp) (j.pass.reach p hp) _).mono sub)
    (fun _ hp => j.soft hp ht)
    (fun p hp => (((j.pass.lifts p hp).mono sub).sub (.const _)).linear (j.w p).unL)
    (fun _ hp _ hu => j.close hp (sub hu)) (fun _ hu => j.centerArc (sub hu))
    (fun _ hu _ => j.field (sub hu)) j.start
  have w := j.pass.scales
  exact ((w.arc_x.smul y.fst).pair (w.arc_p.smul y.snd)).congr
    (fun _ hp => (j.pos hp).re_un _)

end Lane

theorem corridor {d : ℝ} {w : K → Scale} {g z s c}
    (h : Corridor d w g z s c) (t) (ht : t ∈ Icc (0 : K) 1) :
    Arc (fun p => track (g p) (z p) (s p) t - ((z p).1,0)) :=
  Lane.arc ⟨w,g,z,s,c,h⟩ ht

/-! ## Travel on a joint disc, estimates

To vary in `disc (100*h)`, work first on each `disc (100*q)`
for q > h. Thus q is positive. We are given joint metric estimates
on `disc h` through the reference path.

* The metric jet there costs 8h. Thus with dimensionless radius
  `mon (20*q)` around the reference path for space, and in
  `disc (100*q)` in the parameter, jet bounds change by ≤1.
  So we have a tank for the new metric (increase the budget
  additively).
* At the centers, jet perturbation (also change in time-units,
  phase-units) is ≤ `mon (60*q)`. So `peer` applies and the
  trajectory moves by very little within the tank. Get a tank along
  the new trajectory. Now apply the arc result.
-/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x y : A} {b : K}

theorem plusOne (hx : size x ≤ b) (hy : y ∈ disc 0 x) :
    size y ≤ b+1 := by
  refine (size_le_plus y x).trans (add_le_add hx ?_)
  rw [size_sub_comm]
  exact highSize (mem_disc.mp hy) ExactPrice.one.low zero_le_one

theorem monBound (hx : High h x) : size x ≤ mon h :=
  highSize hx (ExactPrice.mon h).low (mon_pos h).le

end

theorem lowHalf {x : K} (l : Low h x) : Low h (x/2) := by
  have p : Price 0 (2 : K) := by simpa only [map_ofNat] using Price.real 2
  simpa only [sub_zero] using l.div p two_ne_zero

theorem clockShift {q : ℝ} {w : Scale} (pay : w.Pays h) {s s'}
    (hs : s' ∈ disc q s) : High (q-2*h) (w.time (s' - s)) :=
  ((pay.price_p.div pay.low_x).mul_high (mem_disc.mp hs)).mono (by rarith)

theorem clockBound {w : Scale} {s s'} {b : K}
    (ht : |w.time s| ≤ b) (hs : High 0 (w.time (s'-s))) :
    |w.time s'| ≤ b+1 := by
  rw [w.time_sub] at hs
  rw [← Cart.size_k] at ht ⊢
  exact plusOne ht (mem_disc.mpr hs)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

structure Cabin (A : Type) [AddCommGroup A] [Prices A] [Arcs A]
    (h : ℝ) where
  w : Scale
  g : A → Background K
  v : A
  z : Phase K
  s : K
  safe : Safe h w (g v) z s
  joint : JointMetric h g v (fun t => (track (g v) z s t).1)

namespace Cabin

variable (j : Cabin A h) {q : ℝ} {p : A × Data}

def o := (j.v, j.z, j.s)
def path (p : A × Data) := track (j.g p.1) p.2.1 p.2.2
def site (t : K) := (j.v,(j.path j.o t).1)
def jet (x : A × K4) :=
  (j.g x.1 x.2, (j.g x.1 x.2)⁻¹, gradG j.w (j.g x.1) x.2, hessG j.w (j.g x.1) x.2)

include j

theorem nn : 0 ≤ h := j.safe.nonneg

theorem pos : j.w.Positive :=
  let ⟨_,_,_,a,_⟩ := j.safe.tank
  a.positive

section
variable (ht : t ∈ Icc (0 : K) 1)
include ht

theorem metric : FairZ h (j.site t) (fun x => j.g x.1 x.2) :=
  j.joint.fair t ht

theorem low : Low 0 (j.g j.v (j.path j.o t).1).det :=
  (cheapTrack j.safe ht mem_disc_self).det

theorem fair : FairZ (8*h) (j.site t) j.jet := by
  have x := FairZ.const (x := j.site t) j.nn j.safe.pays.price_x
  have g := j.metric ht
  have grad : FairZ (3*h) (j.site t) (fun u => gradG j.w (j.g u.1) u.2) :=
    FairZ.pi' fun i => (x.smul (partialRel j.g 0
      (g.congr fun _ _ => (sub_zero _).symm) (price_single i))).mono (by rarith)
  have inv := (g.matrix_inv (j.low ht))
  refine (g.mono (by rarith [j.nn])).pair ((inv.mono (by norm_num; rarith)).pair
    ((grad.mono (by rarith [j.nn])).pair (FairZ.pi' fun i => ?_)))
  exact (x.smul (partialRel (fun a => gradG j.w (j.g a)) 0
    (grad.congr fun _ _ => (sub_zero _).symm) (price_single i))).mono (by rarith [j.nn])

end

structure Hop (q : ℝ) (p : A × Data) : Prop where
  above : h < q
  mem : p ∈ disc (100*q) j.o

namespace Hop
variable {j} (H : j.Hop q p)
include H

theorem abs_pos : 0 < q := j.nn.trans_lt H.above

theorem param : p.1 ∈ disc h j.v :=
  disc_anti (by rarith [H.above,H.abs_pos]) (d1 H.mem)

theorem clock : High (60*q) (j.w.time (p.2.2 - j.s)) :=
  (clockShift j.safe.pays (d2 (d2 H.mem))).mono (by rarith [H.above,H.abs_pos])

theorem space {x}
    (hx : size (x - (j.path j.o t).1) ≤ mon (20*q) * j.w.x) :
    x ∈ disc (16*h) (j.path j.o t).1 :=
  mem_disc.mpr ((priceSize hx ((Price.mon _).mul j.safe.pays.price_x)).high
    (by rarith [H.above,H.abs_pos]))

theorem breathes : Breathes (j.g p.1) (tube j.w (mon (20*q)) (j.path j.o)) := by
  have sh :  h ≤ 16*h := by rarith [j.nn]
  refine ⟨h,(j.joint.lifts _ H.param).mono ?_, ?_⟩
  · rintro _ ⟨_,⟨t,ht,hx⟩,hy⟩
    exact ⟨t,ht,disc_subset (disc_anti sh (H.space hx)) hy⟩
  · rintro x ⟨t,ht,hx⟩
    exact (j.metric ht).hol.comp ((Hol.const p.1).pair Hol.id)
      (fun _ hy => d12 H.param (disc_subset (disc_anti sh (H.space hx)) hy))

theorem bounds {x} {b l : K} (ht : t ∈ Icc (0 : K) 1)
    (hx : size (x - (j.path j.o t).1) ≤ mon (20*q) * j.w.x)
    (a : Bounds j.w b l (j.g j.v) (j.path j.o t).1) :
    Bounds j.w (b+1) (l+1) (j.g p.1) x := by
  have n := j.nn
  have m : (p.1,x) ∈ disc (16*h) (j.site t) :=
    d12 (disc_anti (by rarith [n,H.above]) (d1 H.mem)) (H.space hx)
  have u := (Step.ofFair (j.fair ht)).send (le_refl 0) (by rarith) m
  exact ⟨((j.metric ht).det.low (j.low ht) (disc_anti (by norm_num; rarith [n]) m)).ne_zero,
    plusOne a.val (d1 u), plusOne a.inv (d1 (d2 u)),
    plusOne a.grad (d1 (d2 (d2 u))), plusOne a.hess (d2 (d2 (d2 u)))⟩

theorem tank : ∃ (B : ℝ) (L : K → K),
    Tank j.w (K.real B) (mon (20*q)) L (j.g p.1) (j.path j.o) p.2.2 := by
  obtain ⟨B,_,L,a,_⟩ := j.safe.tank
  refine ⟨B+1,fun u => L u+1,?_⟩
  rw [map_add, map_one]
  have c := clockBound a.time (H.clock.mono (by rarith [H.abs_pos]))
  have a' := a.retime (le_add_of_nonneg_right zero_le_one) c
  refine { a' with
    pos_r := mon_pos _
    le_one := ?_
    major := fun ht => (a.major ht).trans (le_add_of_nonneg_right zero_le_one)
    lifts_major := a.lifts_major.add (.const _)
    budget := ?_
    breathes := H.breathes
    bounds := fun ht hx => H.bounds ht hx (a.core ht) }
  · have k := ((Price.mon (20*q)).high (show 0 < 20*q by rarith [H.abs_pos])).abs_lt
      ExactPrice.one.low
    rw [abs_one] at k
    exact (le_abs_self _).trans k.le
  · rw [integralZ_add, integralZ_const, boxZ_mass_k, sub_zero, one_smul]
    exact add_le_add a.budget le_rfl

theorem center (ht : t ∈ Icc (0 : K) 1) :
    j.jet (j.site t) ∈ disc (60*q) (j.jet (p.1,(j.path j.o t).1)) := by
  have k := (Step.ofFair (j.fair ht)).send (show 0 ≤ 60*q by rarith [H.abs_pos])
    (by rarith [j.nn,H.above]) (d12 (d1 H.mem) mem_disc_self)
  rw [disc_eq k]
  exact mem_disc_self

theorem peer : Peer j.w (j.g p.1) (j.path j.o) p.2.1 p.2.2 (j.g j.v) j.s (mon (60*q)) where
  solves := j.safe.reach.trackFlow.toSolvesZ
  dt := by
    rw [j.w.time_sub, abs_sub_comm, ← j.w.time_sub, ← Cart.size_k]
    exact monBound H.clock
  init := by
    rw [path, track_zero]
    exact monBound ((unHigh j.safe.pays (mem_disc.mp (d1 (d2 H.mem)))).mono
      (by rarith [H.above,H.abs_pos]))
  metric _ ht := monBound (mem_disc.mp (d1 (H.center ht)))
  grad _ ht := monBound (mem_disc.mp (d1 (d2 (d2 (H.center ht)))))

theorem shift :
    Reaches (j.g p.1) p.2.1 p.2.2 ∧
    (∃ (B : ℝ) (r : K) (L : K → K),
      Tank j.w (K.real B) r L (j.g p.1) (j.path p) p.2.2 ∧ Low (20*q) r) ∧
    ∀ t ∈ Icc (0 : K) 1, High (20*q) (j.w.un (j.path p t - j.path j.o t)) := by
  obtain ⟨B,L,a⟩ := H.tank
  obtain ⟨C,g⟩ := stability B
  have pc := (Price.real C).mul (Price.mon (60*q))
  have hi := pc.high (show 20*q < _ by rarith [H.abs_pos])
  have low := (ExactPrice.mon (20*q)).low
  have small := hi.abs_lt low
  rw [abs_of_pos (mon_pos (20*q))] at small
  have s := (le_abs_self _).trans small.le
  have k := g.peer a H.peer s
  refine ⟨k.reach, ⟨B+1,_,L,?_,lowHalf low⟩, fun t ht => ?_⟩
  · rw [map_add,map_one]
    exact a.recenter k (div_le_div_of_nonneg_right s (by norm_num))
  · exact (priceSize ((k.close t ht).trans
      (half_le_self (mul_nonneg (zero_le_one.trans (one_real g.one_le)) (mon_pos _).le))) pc).high
        (by rarith [H.abs_pos])

end Hop

theorem innerHol (hq : h < q) (ht : t ∈ Icc (0 : K) 1) :
    Hol (fun p => j.path p t) (disc (100*q) j.o) := by
  intro f a m
  have H (p) (hp : p ∈ delta) : j.Hop q (f p) := ⟨hq,m hp⟩
  obtain ⟨_,_,_,b,_⟩ := j.safe.tank
  have c : Corridor (20*q) (fun _ => j.w) (fun p => j.g (f p).1)
      (fun p => (f p).2.1) (fun p => (f p).2.2) (fun _ => j.path j.o) := by
    refine ⟨fun p hp => (H p hp).shift.1, fun p hp => (H p hp).shift.2.1,
      fun p hp => (H p hp).shift.2.2,
      ⟨.const _,.const _,.const _,.const _⟩, a.snd.snd, a.snd.fst.snd,
      fun _ _ => b.lifts, fun _ _ => (Arc.const _).sub (a.snd.fst.fst.pair (.const _)), ?_⟩
    intro u hu e ae he
    refine (j.metric hu).hol (a.fst.pair ((Arc.const _).add ((Arc.const _).smul ae)))
      (fun p hp => d12 (H p hp).param (mem_disc.mpr ?_))
    rw [add_sub_cancel_left]
    exact (j.safe.pays.price_x.smul_high (he p hp)).mono (by rarith [j.nn,hq])
  exact ((corridor c _ ht).add (a.snd.fst.fst.pair (.const _))).congr
    (fun _ _ => sub_add_cancel _ _)

end Cabin
end

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem innerMem {x y : A} (hy : y ∈ disc (100*h) x) :
    ∃ q, h < q ∧ y ∈ disc (100*q) x := by
  rw [mem_disc, High] at hy
  obtain ⟨u,l,p⟩ := hy
  exact ⟨(h+u/100)/2,by rarith [l],mem_disc.mpr (p.high (by rarith [l]))⟩

/-- Recover holomorphy on a disc from its smaller concentric discs.
Test on lines and rescale before polynomial approximation. -/
theorem holOfInner {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {x : A} {f : A → B}
    (hf : ∀ q, h < q → Hol f (disc (100*q) x)) : Hol f (disc (100*h) x) := by
  refine hol_of_line (fun y hy v hv => Cart.arc_iff.mpr fun i r hr p => ?_)
  obtain ⟨q,l,m⟩ := innerMem hy
  obtain ⟨a,b,c⟩ := exists_between (lt_min hr (sub_pos.mpr l))
  let s := mon a
  have cost : Price (100*(h+a/100)) (s • v) :=
    ((Price.mon a).smul hv).mono (by rarith)
  have hm := disc_anti (show 100*(h+a/100) ≤ 100*q by rarith [b,c.trans_le (min_le_right ..)]) m
  have k := hf (h+a/100) (by rarith [b]) (Arc.line y (s • v))
    (fun _ ht => disc_subset hm (mapsTo_line_disc _ cost ht))
  obtain ⟨P,e⟩ := Cart.arc_iff.mp k i (-a+r) (by rarith [c.trans_le (min_le_left ..)]) p
  refine ⟨P.comp (Polynomial.C s⁻¹ * Polynomial.X), fun t ht => ?_⟩
  have he := e (s⁻¹*t) ((ExactPrice.mon a).low.inv.mul ht)
  dsimp only at he
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ (mon_pos _).ne', one_mul] at he
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact he

/-! ## Joint travel, now also at the limiting width -/

namespace Cabin
variable (j : Cabin A h) {p : A × Data} (m : p ∈ disc (100*h) j.o)

def dest (p : A × Data) := endpoint (j.g p.1) p.2

theorem destEq (p : A × Data) : j.dest p = j.path p 1 := (track_one ..).symm

section
include m

theorem hop : ∃ q, j.Hop q p :=
  let ⟨_,l,k⟩ := innerMem m
  ⟨_,l,k⟩

theorem reaches : Reaches (j.g p.1) p.2.1 p.2.2 :=
  let ⟨_,k⟩ := j.hop m
  k.shift.1

theorem close (ht : t ∈ Icc (0 : K) 1) :
    High (2*h) (j.w.un (j.path p t - j.path j.o t)) :=
  let ⟨_,k⟩ := j.hop m
  (k.shift.2.2 t ht).mono (by rarith [j.nn,k.above])

theorem near (ht : t ∈ Icc (0 : K) 1) : High h (j.path p t - j.path j.o t) := by
  have k := j.close m ht
  have b := j.safe.pays
  rw [← j.pos.re_un (j.path p t - _)]
  exact ((b.price_x.smul_high k.fst).pair (b.price_p.smul_high k.snd)).mono (by rarith)

theorem there : High h (j.dest p - j.dest j.o) := by
  rw [j.destEq,j.destEq]
  exact j.near m (right_mem_Icc.mpr zero_le_one)

end

theorem bill : FairZ (100*h) j.o (fun p => j.dest p - ((j.dest j.o).1,0)) := by
  have t := right_mem_Icc.mpr (zero_le_one' K)
  have hol : Hol j.dest (disc (100*h) j.o) :=
    (holOfInner (fun _ l => j.innerHol l t)).congr (fun p _ => (j.destEq p).symm)
  refine ⟨by rarith [j.nn],hol.sub (.const _),fun p hp => ?_⟩
  rw [← sub_add_sub_cancel (j.dest p) (j.dest j.o) _]
  refine ((j.there hp).price.mono (by rarith [j.nn])).add ?_
  rw [j.destEq]
  change Price _ ((j.path j.o 1).1 - (j.path j.o 1).1, (j.path j.o 1).2 - 0)
  rw [sub_self, sub_zero]
  obtain ⟨B,_,_,a,_⟩ := j.safe.tank
  exact Price.zero.pair (priceSize (a.momentum t)
    (((Price.real B).mul j.safe.pays.price_p).mono (by rarith [j.nn])))

/-- For shifts keeping the background we can keep the reference fees,
not just reach. Reuse the original tank. -/
theorem fixed (m : p ∈ disc (100*h) j.o) (eq : j.g p.1 = j.g j.v) :
    Safe h j.w (j.g p.1) p.2.1 p.2.2 := by
  obtain ⟨B,r,L,a,b,l⟩ := j.safe.tank
  have c : High 0 (j.w.time (p.2.2 - j.s)) :=
    (clockShift j.safe.pays (d2 (d2 m))).mono (by rarith [j.nn])
  have u : K.real B ≤ K.real B + 1 := le_add_of_nonneg_right zero_le_one
  have T : Tank j.w (K.real B+1) r L (j.g p.1) (j.path j.o) p.2.2 := by
    rw [eq]
    exact a.retime u (clockBound a.time c)
  have reach := j.reaches m
  refine ⟨j.nn, j.safe.pays, reach, ⟨B+1+1,r/2,L,?_,?_,?_⟩, ?_⟩
  · rw [map_add,map_add,map_one]
    exact T.shift reach.trackFlow.lifts (fun _ ht =>
      highSize (j.close m ht) (lowHalf (lowR j.safe.pays l)) (half_pos a.pos_r).le)
  · rw [map_add,map_add,map_one]
    exact fun t ht => ((b t ht).trans u).trans (le_add_of_nonneg_right zero_le_one)
  · rw [div_mul_eq_mul_div]
    exact lowHalf l
  · intro t ht
    change Hol (j.g p.1) (disc h (j.path p t).1)
    rw [eq]
    exact (j.safe.hol t ht).mono (disc_subset (mem_disc.mpr (j.near m ht).fst))

end Cabin

section
open scoped KArith
variable {w : Scale} {g : Background K} {z : Phase K} {s}
  (S : Safe h w g z s)
include S

theorem perturb :
    FairZ (100*h) (z,s) (fun p => endpoint g p - ((sail g z s).1,0)) ∧
    ∀ p ∈ disc (100*h) (z,s),
      Safe h w g p.1 p.2 ∧ High h (endpoint g p - sail g z s) := by
  let j : Cabin K h := ⟨w,fun _ => g,0,z,s,S,jointConst S⟩
  refine ⟨((Step.const (0:K)).pair (Step.id (x := (z,s)))).use j.bill, fun p hp => ?_⟩
  have k : (0,p) ∈ disc (100*h) j.o := d12 mem_disc_self hp
  exact ⟨j.fixed k rfl, j.there k⟩

theorem ode : HolAt (endpoint g) (z,s) ∧ difZ (sail g z) s 1 = ham g (sail g z s) := by
  obtain ⟨holo,u⟩ := perturb S
  have hh := holo.holAt.add (HolAt.const ((sail g z s).1,(0:K4)))
  simp only [sub_add_cancel] at hh
  refine ⟨hh,?_⟩
  let q := 100*h + 1
  let e : K := mon q
  let I := insert 0 (disc q s)
  have near : NearZ s I := ⟨_,subset_insert ..⟩
  suffices k : SolvesZ (fun _ => ham g) (sail g z) I from (k.hasDifZ near).difZ
  have high : High (100*h) e := (Price.mon q).high (lt_add_one _)
  have bound {x} (hx : x ∈ disc q s) : |x-s| < e := by
    simpa only [abs_of_pos (mon_pos q)] using (mem_disc.mp hx).abs_lt (ExactPrice.mon q).low
  refine SolvesZ.of_split (c := 0) ?_ ?_ (mem_insert _ _)
  · have m : s-e ∈ disc (100*h) s := by
      rw [mem_disc, sub_right_comm, sub_self, zero_sub]; exact high.neg
    refine (u _ (d12 mem_disc_self m)).1.reach.flow.toSolvesZ.mono ?_
    rintro x ⟨rfl | hx,l⟩
    · exact left_mem_uIcc
    · exact mem_uIcc.mpr (.inr ⟨by dsimp only; karith [(abs_lt.mp (bound hx)).1],l⟩)
  · have m : s+e ∈ disc (100*h) s := by rw [mem_disc, add_sub_cancel_left]; exact high
    refine (u _ (d12 mem_disc_self m)).1.reach.flow.toSolvesZ.mono ?_
    rintro x ⟨rfl | hx,l⟩
    · exact left_mem_uIcc
    · exact mem_uIcc.mpr (.inl ⟨l,by dsimp only; karith [(abs_lt.mp (bound hx)).2]⟩)

end

omit [Zoom] in
theorem travelAPI : TravelAPI where
  reads := sailRead
  subtime S _ ht := subtime S ht
  arc := corridor
  joint := by
    intro _ A _ _ _ _ _ h w g v z s S M
    let j : Cabin A h := ⟨w,g,v,z,s,S,M⟩
    exact ⟨j.bill,fun _ m => ⟨j.reaches m,j.there m⟩⟩
  perturb := perturb
  ode := ode

end Travel

/-! ## Assembling the geodesic toolkit -/

omit [Zoom] in
theorem makeTheory [ArcTheory] [GenericTheory] [SolveTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory] [ElemTheory] : Theory :=
  let sta := makeStability
  let tra := Travel.travelAPI
  let act := actionAPI
  ⟨sta,tra,Sense.sensitivityAPI,act,shootAPI,patchAPI,matchAPI,shaftAPI⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Geod.Proof.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
