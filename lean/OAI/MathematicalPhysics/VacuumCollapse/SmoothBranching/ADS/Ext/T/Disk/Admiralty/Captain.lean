module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower.Tack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split.Crew
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Stage the camera crew

* Install posts at cells and wings; obtain deck, seat and lamp
  identifications.
* Relate lamp probes to the wires; pick up and broadcast fields.
* Pass all isotropic probes. In particular move preserves basic
  width. Then pass the dry and interpolated settings completely
  (stage watches and moves). At taper reduce the full splicing
  problem to coastal probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KBnd

/-!
## Install a private-birth fleet of towers

Obtain stage geometry at each cell, wing and setting of the brigade.
Prepare here the coordinate changes to actual weather.

-/

section

open ZoomCalc Silo Silo.Tabs

open Luma Split Bow Duhamel Glide Stage Stage.Scenario Fill Fill.Birth
open scoped Matrix

theorem arc_temper [Zoom] [ArcTheory] {f : K → K} (a : Arc f) (p : ∀ i ∈ delta, Price 0 (f i)) :
    Temper arc f :=
  ⟨p 0 zero_mem_delta,a,fair_arc.little fun _ hi => a.high_sub p hi zero_mem_delta⟩

section Install

variable [Request] [Design] [Block]

private theorem size {c : Duhamel.Chart} {U U'}
    (e : c.mer U = c.mer U') : mer U = mer U' := by
  have x : U 2 = U' 2 :=
    (div_left_inj' c.ringSize.ne_zero).mp (show c.x _ = c.x _ by rw [← c.a_mer, ← c.a_mer, e])
  have y : U 3 = U' 3 :=
    (div_left_inj' c.ringSize.ne_zero).mp (show c.y _ = c.y _ by rw [← c.b_mer, ← c.b_mer, e])
  rw [mer,mer,x,y]

theorem clip {c : Duhamel.Chart} {γ γ' : Param → Metric K} {m}
    (r : Reel m c γ) (e : ∀ {U}, mer U ≤ 4 → ∀ v, γ' v U = γ v U) : Clip c γ' where
  soft h k v v' := by rw [e (by kbnd [h]),e (by kbnd [h])]; exact r.soft h k v v'
  rigid h k v v' a := by
    rw [e (by kbnd [h]),e (by rw [← size k]; kbnd [h])]
    exact r.rigid h k v v' a
  deriv v _ h i := by
    unfold Bow.pd
    rw [difZ_congr (g := γ v)]
    · exact (r.kino v).deriv h i
    · exact Filter.mem_of_superset (disc_mem_nhdsZ 0) fun y hy => e ((Boat.mer_near (by kbnd [h]) hy).trans (by kbnd [h])) v
  metric := by
    have q (t : Point) (h : t ∈ c.D false) : couple γ' t = couple γ t := by
      refine e ?_ _
      apply le_of_sq_le_sq _ (by kbnd [])
      rw [Boat.mer_sq]
      kbnd [Boat.dust ((Chart.price₂ h).high (by zprice [])), Boat.dust ((Chart.price₃ h).high (by zprice []))]
    refine {
      symm t h := by rw [q _ h]; exact r.metric.symm t h
      rich i j := (r.metric.rich i j).congr fun t h => by rw [q _ h]
      rigid i j t h t' m a b := by
        have h' : t' ∈ c.D false := c.D_free.mpr (m ▸ h.1)
        dsimp only; rw [q _ h, q _ h']; exact r.metric.rigid i j _ h _ m a b
      pure := by intros; intro t _ _; rfl
      small t h d i j := ?_ }
    have h' : Chart.shift t d ∈ c.D false := by
      rw [Chart.D_free]; simp [Chart.shift]; exact h.1
    rw [q _ h, q _ h']; exact r.metric.small t h d i j

end Install

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop] [Net] [Relay.Press] [Engine]
  [Desk] [Desk.Compact] [Scenario]

/-- The camera crew in the birth year. -/
structure Captain where
  j : Center
  l : Lamp
  R : KMat 2 2
  d : Camera
  f : Flotilla
  home : Home j
  cup : Chalice j l R
  plays : Plays l (Belt.base (.disk j)) (nom R)
  ready : Brigade j R d f

namespace Captain

variable (k : Captain)

def crew : Crew := ⟨k.f,k.ready.sails⟩

include k

theorem met {a} (h : a ∈ C) : a ∈ Net.cells := k.ready.cells ▸ h
theorem pen (p) : Net.cell p ∈ C := by rw [k.ready.cells]; exact Net.mem_cells.mpr ⟨_,rfl⟩

abbrev wx (p : Fill.Birth.Pass) := p.wx k.j k.l

end Captain

structure Post extends Captain where
  a : Year.Cell
  member : a ∈ C
  e : Bool

def Captain.post (k : Captain) (p : Net.Pen) : Post :=
  ⟨k,Net.cell p,k.pen p,false⟩

namespace Post

variable (k : Post)

abbrev cfg := k.f.cfg k.a k.e
abbrev seat := k.f.seat k.a
abbrev pick := k.d k.a

theorem rig : k.f.Rigged k.a k.e := k.ready.sails.ships _ (k.met k.member) k.e
theorem belt : k.seat.belt = Belt.base (.disk k.j) := k.ready.belt
theorem reg : k.seat.belt.Regular k.crew.d := k.crew.belt
theorem lines (p) : Lines (k.f.cfg k.a) k.f.g k.f.w k.a k.pick p := k.ready.lines k.member p

def chart := (k.plays k.seat k.belt k.f.odd).choose

variable {U : K4}
section
variable [GenericTheory] [ArcTheory]

theorem frame (h : mer U ≤ 4) : k.cfg.J U = k.seat.frame U := by
  have e : Bow.jac k.cfg.port U = Bow.jac k.seat.map U := by
    ext i j
    simp only [Bow.jac,Matrix.of_apply,Bow.pd]
    rw [difZ_congr (g := k.seat.map)]
    exact Filter.mem_of_superset (disc_mem_nhdsZ 0) fun _ a =>
      k.rig.map ((Boat.mer_near (by kbnd [h]) a).trans (by kbnd [h]))
  rw [Bow.Setup.J,e,k.rig.len,Seat.jac_map k.reg (by kbnd [h])]
  exact inv_smul_smul₀ k.reg.len_price.ne_zero _

variable [Keel]

/-- Tower at the post. -/
def b : Tower where
  w := k.f.w
  ε := k.f.ε
  d := k.crew.d
  cfg := k.cfg
  load := k.f.load k.a k.e
  D := k.rig.port.choose
  d_nonneg := k.reg.w_nonneg
  le := k.ready.sails.belt.choose_spec.1
  len := by rw [k.rig.len]; exact k.reg.len_price
  warm := k.rig.warm
  port := k.rig.port.choose_spec
  tiny := k.ready.sails.tiny
  cut := k.ready.sails.small.trans (K.real_strictMono.monotone cutoff_good.2.1)
  law := cutoff_good.2.2 k.rig.warm k.ready.sails.small
  c := k.chart
  radius := (k.plays _ k.belt _).choose_spec.1.ℓ.trans (congrArg Mount.ℓ k.rig.mount.symm)
  pitch := (k.plays _ k.belt _).choose_spec.1.j.trans (congrArg Mount.b k.rig.mount.symm)
  reel := clip (k.plays _ k.belt _).choose_spec.2 (by
    intro U h v
    show (k.cfg.J U)ᵀ * (k.f.load k.a k.e v).g (k.cfg.port U) * k.cfg.J U = _
    rw [k.frame h,k.rig.field,k.rig.map (by kbnd [h]),k.ready.nom]; rfl)

theorem casting : Casting k.l k.seat k.f.odd k.b.c :=
  (k.plays _ k.belt _).choose_spec.1

end

/-! ## Settings -/

-- Physical wall factors

def light (p : Pass) : Fn := Function.uncurry (shutter 0.5 0.7 0.2 0.3 p)
def fabric (p : Pass) : Fn := Function.uncurry (shutter 0.2 0.4 0.4 0.5 p)

abbrev gear (p) := cameraGear k.pick k.a p

variable [Keel] [GenericTheory] [ArcTheory]

theorem frame_eq (h : mer U ≤ 4) : k.b.cfg.J U = k.seat.frame U := k.frame h

theorem wet (p) : k.b.wet (light p) (fabric p) = glazed k.cfg k.f.g p := by
  funext v
  unfold Tower.wet
  have q : (k.b.load v).g = k.f.g v := k.rig.field v
  rw [q]
  rfl

theorem fit (p) : ∃ D, Fit k.b.w D k.b.cfg (k.b.wet (light p) (fabric p)) (k.gear p) := by
  rw [k.wet]
  exact (k.lines p).fit k.e

open Relay.Lens

private theorem image (p) (v) : lens.wing (k.b.wetShot (light p) (fabric p) v) =
    k.pick.wing p v k.e := by
  rw [Tower.wetShot,k.wet]
  exact ((k.lines p).wing v k.e).symm

theorem trial (p) : Guarantees k.b.w k.b.ε k.b.cfg (k.b.wet (light p) (fabric p)) :=
  cutoff_good.2.2 { k.b.warm with } k.ready.sails.small

variable [Relay.Lens.Theory]

def tack (p : Pass) : k.b.Tack where
  l := light p
  c := fabric p
  r := k.gear p
  plain := (k.fit p).choose_spec.tiled
  solo := ⟨_,((k.trial p).valid (k.fit p).choose_spec).quality.solo⟩
  quality := by
    rw [funext (k.image p)]
    exact (k.lines p).quality.wing k.e

theorem wing (p v) : k.pick.wing p v k.e = (k.tack p).wing v := (k.image p v).symm

theorem op (p) (m : Tower.Travel) (f) :
    k.pick.op p k.e m.toMove f = (k.tack p).move m f := by
  funext x
  have h : Passport.ruling (k.pick.stave p) k.e x.1 = (k.tack p).rule x.1 :=
    congrArg ruling (k.wing p x.1)
  rw [Finder.op,h]; rfl

omit [Relay.Lens.Theory] in
theorem send (h : mer U ≤ 5) : k.b.send U = k.seat.map U := k.rig.map h

end Post

namespace Captain
variable (k : Captain)

theorem toBoat [Keel] [GenericTheory] [ArcTheory] (p) : (k.post p).b.toBoat = k.crew.boat p := rfl

end Captain

/-! ## Sheet for the lamp -/

namespace Post
variable (k : Post) [Keel] [GenericTheory] [ArcTheory]

theorem ring (Z) : Birth.Y k.j Z = k.b.c.ℓ • Z := by
  rw [k.casting.ℓ,Seat.radius,k.belt]; rfl

theorem y (U) : Birth.Y k.j (k.b.Z U) = k.seat.mer U := by
  rw [k.ring,Tower.Z,Chart.mer,smul_add,smul_smul,smul_smul,k.b.x_mer,k.b.y_mer,
    k.casting.a,k.casting.b]
  funext i
  fin_cases i <;>
    simp [Net.Axis.e, Net.Axis.f, Seat.mer, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      bot2, Net.Axis.mat, mul_comm]

theorem krad_eq (U) : krad (Birth.Y k.j (k.b.Z U)) = mer U := by
  rw [k.y,← k.seat.mer_length,← krad_sq,K.sqrt_sq (krad_nonneg _)]

def enter (Z t z) := k.seat.enter t z (Birth.Y k.j Z)

theorem z_enter (Z t z) : k.b.Z (k.enter Z t z) = Z := by
  have h := k.y (k.enter Z t z)
  rw [enter,Seat.mer_enter,k.ring,k.ring] at h
  rw [enter,k.ring]
  exact smul_right_injective _ k.b.cpos.ne' h

theorem enter_z (U) :
    k.enter (k.b.Z U) (k.seat.time U) (k.seat.az U) = U := by
  rw [enter,k.y,Seat.enter_id k.reg]

theorem az (v U) : k.b.az (v,U) = k.seat.az U := k.casting.az U

theorem az_enter (v Z t z) : k.b.az (v,k.enter Z t z) = z := by
  rw [k.az,enter,Seat.az_enter k.reg]

theorem phase_enter (Z t z) :
    k.b.c.phase (k.enter Z t z) = k.l.phase t z := by
  rw [k.casting.phase,enter,Seat.time_enter k.reg,Seat.az_enter k.reg]

variable {U U' : K4} {Z : KV 2}

theorem enter_mer (m : Z ∈ Birth.field k.j) (t z) : mer (k.enter Z t z) ≤ 4 := by
  rw [← k.krad_eq,k.z_enter]
  obtain ⟨r,h,a⟩ := m
  exact (a.trans ((K.real_strictMono h).trans_eq (map_ofNat ..))).le

theorem enter_send (m : Z ∈ Birth.field k.j) (t z) :
    k.b.send (k.enter Z t z) = k.l.X Z t z := by
  rw [k.send ((k.enter_mer m t z).trans (by kbnd [])), enter,
    Seat.map_enter k.reg,k.belt,k.cup.X]

theorem field (h : mer U ≤ 3.5) : k.b.Z U ∈ Birth.field k.j := by
  refine ⟨3.6,by norm_num,?_⟩
  rw [k.krad_eq]; exact h.trans_lt (by norm_num [map_ofNat])

theorem lamp (h : mer U ≤ 3.5) :
    k.l.X (k.b.Z U) (k.seat.time U) (k.seat.az U) = k.b.send U := by
  rw [← k.enter_send (k.field h), k.enter_z]

theorem same (h : mer U ≤ 5) (h' : mer U' ≤ 5)
    (e : k.b.send U = k.b.send U') : k.b.Z U = k.b.Z U' := by
  apply smul_right_injective _ k.b.cpos.ne'
  rw [k.send h,k.send h'] at e
  dsimp only
  rw [← k.ring,← k.ring,k.y,k.y,← Seat.find_map k.reg (h.trans (by kbnd [])),
    ← Seat.find_map k.reg (h'.trans (by kbnd [])), e]

theorem same_mer (h : mer U ≤ 5) (h' : mer U' ≤ 5)
    (e : k.b.send U = k.b.send U') : mer U = mer U' :=
  size (k.same h h' e)

/-! ## Jacobian probe fields -/

open Tower

def freeze (t : K) (z : Here) : K4 :=
  stack2 (vec2 t (k.b.az z)) (k.b.c.ℓ • k.b.Z z.2)

theorem frozen {z : Here} (h : k.b.On z) (t) :
    k.seat.belt.frame4 (k.freeze t z) * k.seat.rot = k.b.cfg.J z.2 := by
  rw [freeze,← k.ring,k.y,k.frame_eq (by kbnd [h.bound]),Seat.frame,Belt.frame4]
  change _root_.Eq (k.seat.belt.frame t (k.b.az z)
    (bot2 (stack2 _ (k.seat.mer z.2))) * _) _
  rw [bot2_stack2,show k.b.az z = k.seat.az z.2 from k.casting.az _]
  have aux (u y v) :
      k.seat.belt.frame u y v = AxK.rotM y * k.seat.belt.frame 0 0 v := by
    simpa using k.reg.frame_shift u y 0 0 v
  rw [aux t,aux (k.seat.time _)]

private theorem arc_port {z : K → Here} (h : k.b.Live false arc z)
    (a : k.b.Spun z) (m : Arc (fun t => k.b.Z (z t).2)) :
    Arc (fun t => k.b.cfg.J (z t).2) := by
  let t := k.seat.time (z 0).2
  let q := fun i => k.freeze t (z i)
  have qq : q 0 = k.seat.card (z 0).2 := by
    rw [show q 0 = k.freeze _ _ from rfl,freeze,← k.ring,k.y]
    rw [show k.b.az (z 0) = _ from k.casting.az _]; rfl
  have j : q 0 ∈ Belt.patch := qq.symm ▸
    Seat.card_patch _ (h.origin.bound.trans (by kbnd []))
  have aq : Arc q := by
    refine arc_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact (Arc.const t)
    · exact a.arc
    · exact ((Arc.const k.b.c.ℓ).smul m).apply 0
    · exact ((Arc.const k.b.c.ℓ).smul m).apply 1
  have mq : Set.MapsTo q delta (disc 0 (q 0)) := by
    intro i hi
    have s := (k.b.c.ringSize.price.mono (by zprice [] : 0 ≤ εVal)).smul_high (h.wire.close i hi)
    rw [add_zero,smul_sub] at s
    refine mem_disc.mpr (high_pi_iff.mpr fun j => ?_)
    fin_cases j
    · show High 0 (t-t); rw [sub_self]; exact .zero
    · exact a.little i hi
    · exact s.apply 0
    · exact s.apply 1
  exact ((((k.reg.frame_rate.hol _ j).arc aq mq).mul (.const k.seat.rot))).congr
    (fun i hi => k.frozen (h.on i hi) t)

theorem port_price {z} (h : k.b.On z) : Price 0 (k.b.cfg.J z.2) :=
  k.b.warm.J (by kbnd [h.bound])

theorem port_equal {z z'} (h : k.b.On z) (h' : k.b.On z')
    (mer : k.b.Z z.2 = k.b.Z z'.2) (az : k.b.az z = k.b.az z') :
    k.b.cfg.J z.2 = k.b.cfg.J z'.2 := by
  rw [← k.frozen h 0,← k.frozen h' 0,freeze,freeze,mer,az]

theorem port [IntegrationTheory] [FourierTheory] (i j) :
    k.b.Brilliant false (fun z => k.b.cfg.J z.2 i j) := by
  intro S u h
  have c := Temper.const h.fair ((k.port_price h.origin).entry i j)
  have p := fun i' hi => (k.port_price (h.on i' hi)).entry i j
  cases h.wire with
  | sharp a => exact arc_temper ((k.arc_port h a.toSpun a.curve.arc).entry i j) p
  | @yaw u a l =>
    have m := (Arc.const (k.b.Z (u 0).2)).congr (fun _ hi => l.mer _ hi)
    exact arc_temper ((k.arc_port h a m).entry i j) p
  | chord a =>
    exact c.congr h.fair fun t ht => by
      rw [k.port_equal h.origin (h.on t ht) (a.mer t) (a.az t).symm]
  | eqn e =>
    refine c.congr h.fair ?_
    rintro (_|_) ht
    · rfl
    rw [k.port_equal h.origin (h.on true ht) e.mer (e.az rfl)]

/-! ## Lifting from lamp spectra -/

def sample (f : Fn) (Z u ψ) := f (Lamp.raise 0 (k.l.state Z 0 u ψ))
abbrev Clear (f : Fn) := k.l.Spectrum (Birth.field k.j) Silver.brass f

variable {f : Fn} {z z' : Here}

theorem in_field (h : k.b.On z) : k.b.Z z.2 ∈ Birth.field k.j :=
  k.field (h.bound.trans (by kbnd []))

theorem sample_eq (c : k.Clear f) (h : k.b.On z) :
    f (k.b.air z) = k.sample f (k.b.Z z.2) (k.b.az z) (k.b.ψ z) := by
  refine Eq.trans ?_ ((c.shines 0).still (k.in_field h) (k.seat.time z.2) _ _)
  dsimp only [air,Lamp.profile,Lamp.state,Lamp.raise,ψ]
  rw [show k.b.az z = k.seat.az z.2 from k.casting.az _,
    k.lamp (h.bound.trans (by kbnd [])),k.casting.phase,add_sub_cancel_right]
  exact c.tie (Lamp.hue_addSeat ..).symm _

theorem sample_soft (c : k.Clear f) (h : k.b.On z) (n : ¬ Luma.Ring (k.b.Z z.2)) :
    f (k.b.air z) = k.sample f (k.b.Z z.2) (k.b.az z) 0 :=
  (k.sample_eq c h).trans (((c.shines 0).reg _).soft (k.in_field h) n _)

theorem sample_tie (c : k.Clear f) (h : k.b.On z) (h' : k.b.On z')
    (e : k.b.Tie false z z') : f (k.b.air z) = f (k.b.air z') := by
  by_cases n : Luma.Ring (k.b.Z z.2)
  · rw [k.sample_eq c h,k.sample_eq c h',e.phase n,e.mer,e.az rfl]
  rw [k.sample_soft c h n,k.sample_soft c h' (e.mer ▸ n),e.mer,e.az rfl]

private theorem sharp {u} (c : k.Clear f) (l : k.b.Live false arc u) (a : k.b.String u) :
    Arc (fun t => f (k.b.air (u t))) := by
  obtain ⟨p,e⟩ := a.phase
  let Z := fun t => k.b.Z (u t).2
  refine (arc_diag (fun t s => k.sample f (Z t) (k.b.az (u s)) (p - turn k.l.wind (Z t))) ?_ ?_).congr ?_
  · exact fun t ht => ((c.shines 0).slow (k.in_field (l.on t ht)) (k.b.az (u 0)) _).arc
      a.arc (fun i hi => a.little i hi)
  · exact fun s _ => ((c.shines 0).reg _).arc a.curve (fun t ht => k.in_field (l.on t ht)) p
  · intro t ht
    dsimp only [Z]
    rw [k.sample_eq c (l.on t ht),e t ht,k.casting.wind]

theorem luminous (c : k.Clear f) : k.b.Luminous false (f ∘ k.b.air) := by
  intro S u l
  cases l.wire with
  | sharp a => exact k.sharp c l a
  | @chord u a =>
    have q := ((c.shines 0).reg (k.b.az (u 0))).trig (k.in_field l.origin)
    have eq : (fun i => (f ∘ k.b.air) (u i)) = k.sample f (k.b.Z (u 0).2) (k.b.az (u 0)) := by
      funext i
      rw [Function.comp_apply,k.sample_eq c (l.on i trivial),← a.mer i,a.az i]
      by_cases n : Luma.Ring (k.b.Z (u 0).2)
      · rw [a.phase n]
      have x := ((c.shines 0).reg (k.b.az (u 0))).soft (k.in_field l.origin) n
      exact (x _).trans (x _).symm
    rw [eq]
    exact q
  | eqn e => exact (k.sample_tie c l.origin (l.on true trivial) e).symm
  | @yaw u a h =>
    suffices Arc (fun i => k.sample f (k.b.Z (u 0).2) (k.b.az (u i)) 0) by
      refine this.congr fun i hi => ?_
      rw [Function.comp_apply,k.sample_soft c (l.on _ hi) ((h.mer _ hi) ▸ h.off),← h.mer _ hi]
    exact ((c.shines 0).slow (k.in_field l.origin) (k.b.az (u 0)) 0).arc a.arc
      (fun i hi => a.little i hi)

variable [IntegrationTheory]

theorem payment (c : k.Clear f) : ∃ p, ∀ z, k.b.On z → Price p (f (k.b.air z)) := by
  let a : Here := mon (-1) • Cart.one
  obtain ⟨p,hp⟩ := (show CompactZ (boxZ (-a) a).set from MeasureZ.Finite.compact_set).exists_price_image
    (c.wide.lifts.mono (Set.subset_univ _))
  have pay (x : Here) (px : Price 0 x) : Price p (f x) := by
    refine hp x fun i => ?_
    have q := ((Cart.price_iff.mp px i).high (show (-1:ℝ) < 0 by norm_num)).abs_lt (ExactPrice.mon _).low
    rw [abs_of_pos (mon_pos _)] at q
    simp only [map_neg,Pi.neg_apply,a,map_smul,Pi.smul_apply,Cart.coord_one,smul_eq_mul,mul_one]
    exact Set.Icc_subset_uIcc (abs_le.mp q.le)
  refine ⟨p,fun z h => ?_⟩
  let u := k.b.az z
  let v := k.b.ψ z
  choose n hn en using fun i => IntK.exists_nearest ((v - k.l.phase 0 u) i)
  have eq : k.sample f (k.b.Z z.2) u (v - n) = k.sample f (k.b.Z z.2) u v := by
    rw [sub_eq_add_neg]
    exact (((c.shines 0).reg u).trig (k.in_field h)).periodic v _
      (CartInt.neg (cartInt_pi.mpr (fun i => cartInt_k.mpr (hn i))))
  rw [k.sample_eq c h, ← eq]
  refine pay _ (Price.pair ?_ (Lamp.price_X (k.cup.ready.mer (k.in_field h)) .zero u))
  have pv (i) : Price 0 ((v - n - k.l.phase 0 u) i) := by
    rw [sub_right_comm]
    exact Price.one.of_abs_le ((en i).trans (by kbnd []))
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact pv 0
  · exact pv 1
  · exact Price.zero

end Post

/-! ## Listening for probes -/

abbrev Test := Probe (Fin 3)

def sky (q : Test) := fun i => (q.visit i).1
def spot (q : Test) := fun i => (q.visit i).2

namespace Post

open Tower

variable (k : Post) [Keel] [GenericTheory] [ArcTheory]

/-- Pick up this probe on the wires, if it's here. -/
def Radio (q : Test) : Prop :=
  (∃ i ∈ q.scale.dom, ∃ U, mer U ≤ 4 ∧ k.b.send U = spot q i) →
    ∃ u, k.b.Wire false q.scale u ∧
      (∀ i, (u i).1 = sky q i) ∧
      ∀ i ∈ q.scale.dom, mer (u i).2 ≤ 4 ∧ k.b.send (u i).2 = spot q i

private def zfill (w : K) (Z : KV 2) (t u : K) (p : KV 2) : Here :=
  (Lamp.addSeat w (p-k.l.phase t u),k.enter Z t u)

private theorem zf (w Z t u p) : k.b.Z (k.zfill w Z t u p).2 = Z :=
  k.z_enter ..

private theorem pf (w Z t u p) : k.b.ψ (k.zfill w Z t u p) = p := by
  dsimp only [Tower.ψ,zfill]
  rw [k.phase_enter,Lamp.hue_addSeat,sub_add_cancel]

private theorem af (w Z t u p) : k.b.az (k.zfill w Z t u p) = u :=
  k.az_enter ..

private theorem by_fill (S : Scale) (w) (Z : S.I → KV 2) (t u : S.I → K) (p : S.I → KV 2)
    (g : ∀ i ∈ S.dom, Z i ∈ Birth.field k.j)
    (a : k.b.Wire false S (fun i => k.zfill w (Z i) (t i) (u i) (p i))) :
    k.Radio (Lamp.raised w ⟨S,fun i => k.l.state (Z i) (t i) (u i) (p i)⟩) := by
  intro _
  exact ⟨_,a,fun _ => rfl,fun i hi => ⟨k.enter_mer (g i hi) _ _,k.enter_send (g i hi) _ _⟩⟩

theorem color {q} (w) (g : q ∈ k.l.probes (Birth.field k.j)) :
    k.Radio (Lamp.raised w q) := by
  cases g with
  | @still Z t u p h =>
    refine k.by_fill Lamp.equalizer w (fun _ => Z) (fun i => cond i t 0) (fun _ => u) (fun _ => p)
      (fun _ _ => h) (.eqn ⟨⟨?_,?_⟩,?_⟩)
    all_goals simp only [zf,pf,af,implies_true]
  | @soft Z u p h n =>
    refine k.by_fill Lamp.equalizer w (fun _ => Z) (fun _ => 0) (fun _ => u) (fun i => cond i p 0)
      (fun _ _ => h) (.eqn ⟨⟨?_,?_⟩,?_⟩)
    all_goals simp [zf,af,n]
  | @chord Z u h =>
    refine k.by_fill Lamp.chorus w (fun _ => Z) (fun _ => 0) (fun _ => u) (fun i => i)
      (fun _ _ => h) (.chord ⟨?_,?_,?_⟩)
    all_goals simp only [zf,af,pf,implies_true]
  | @sharp z u p c h =>
    refine k.by_fill arc w z (fun _ => 0) (fun _ => u) (fun i => p-turn k.l.wind (z i))
      (fun _ hi => h hi) (.sharp ⟨⟨?_,?_⟩,?_,p,?_⟩)
    · simpa only [af] using Arc.const u
    · intro i _; rw [af,af,sub_self]; exact .zero
    · simpa only [zf]
    · intro i _; rw [pf,zf,k.casting.wind]
  | @yaw Z u c p h a m =>
    refine k.by_fill arc w (fun _ => Z) (fun _ => 0) u (fun _ => p)
      (fun _ _ => h) ?_
    have s : k.b.Spun (fun i => k.zfill w Z 0 (u i) p) :=
      ⟨by simpa only [af],fun i hi => by
        rw [af,af]; exact (mem_disc.mp (m hi)).sub_trans (mem_disc.mp (m zero_mem_delta)).sub_symm⟩
    by_cases g : Luma.Ring Z
    · refine .sharp ⟨s,?_,p + turn k.b.c.wind Z,?_⟩
      · simp only [zf]; exact .build g.core (.const _) (fun _ _ => .refl _)
      · intro i _; rw [pf,zf,add_sub_cancel_right]
    · exact .yaw s ⟨by simpa only [zf],fun i _ => by rw [zf,zf]⟩

theorem radio_cases {q} (m : q ∈ k.wx .ca) :
    q ∈ iso Silver.brass ∨ k.Radio q := by
  cases m with
  | basic a => exact .inl a
  | chroma w h => exact .inr (k.color w h)
  | @tie v v' x e =>
    right
    rintro ⟨_,_,U,h,r⟩
    refine ⟨fun i => (cond i v v',U),.eqn ⟨⟨rfl,?_⟩,fun _ => rfl⟩,
      fun _ => rfl, fun _ _ => ⟨h,r⟩⟩
    intro _
    show Lamp.hue v' + _ = Lamp.hue v + _
    rw [e]

/-- Field heard from the stage. -/
def Cast (x : Here) := ∃ z, k.b.On z ∧ k.b.air z = x

def Echoing (f : Fn) :=
  (∀ x, ¬ k.Cast x → f x = 0) ∧ k.b.Luminous false (f ∘ k.b.air)

variable [ElemTheory] [FourierTheory] [Duhamel.Solver] [IntegrationTheory]

theorem pickup {q} (r : k.Radio q) {i} (h : i ∈ q.scale.dom)
    (c : k.Cast (q.visit i)) :
    ∃ u, k.b.Live false q.scale u ∧ (∀ t, (u t).1 = sky q t) ∧
      ∀ t ∈ q.scale.dom, k.b.air (u t) = q.visit t := by
  obtain ⟨z,on,e⟩ := c
  obtain ⟨u,w,v,s⟩ := r ⟨i,h,z.2,on.bound.trans (by kbnd []),congrArg Prod.snd e⟩
  have a := fun t ht => show k.b.air (u t) = q.visit t from Prod.ext (v t) (s t ht).2
  refine ⟨u,w.live h (on.overlap_on ?_ (e.trans (a i h).symm)),v,a⟩
  rw [k.same_mer ((s i h).1.trans (by kbnd [])) (on.bound.trans (by kbnd []))
    (congrArg Prod.snd ((a i h).trans e.symm))]
  exact on.bound.trans (by kbnd [])

theorem broadcast {f} (p : k.Echoing f) {q} (m : q ∈ k.wx .ca) (r : k.Radio q) :
    q.scale.ok (fun i => f (q.visit i)) := by
  by_cases h : ∃ i ∈ q.scale.dom, k.Cast (q.visit i)
  · obtain ⟨i,hi,c⟩ := h
    obtain ⟨u,l,_,e⟩ := k.pickup r hi c
    exact l.fair.congr (p.2 l) (fun t ht => congrArg f (e t ht))
  · push Not at h
    have a : q.scale.Legal := Pass.valid .ca _ _ q m
    exact a.congr (a.const 0) (fun t ht => (p.1 _ (h t ht)).symm)

/-- A wall that behaves well allows watches. -/
theorem radio_alert [Relay.Lens.Theory] {q} (r : k.Radio q) (p : Pass)
    (a : Temper q.scale (fun i => light p (q.visit i)))
    (b : Temper q.scale (fun i => fabric p (q.visit i))) :
    (k.tack p).Alert q.scale (sky q) (spot q) := by
  intro i hi h
  obtain ⟨U,on,e,_⟩ := (k.tack p).active h
  obtain ⟨u,l,v,s⟩ := k.pickup r hi ⟨_,on,Prod.ext rfl e⟩
  have live : k.b.Live false q.scale (fun i => (sky q i, (u i).2)) := by
    simpa only [← v] using l
  refine ⟨⟨_,l.fair,live.on,fun i hi => congrArg Prod.snd (s i hi),
    fun g => g.bright live.harden,fun m n => k.port m n l,a.congr l.fair ?_,b.congr l.fair ?_⟩⟩
  · intro i hi; rw [← v, ← s i hi]; rfl
  · intro i hi; rw [← v, ← s i hi]; rfl

end Post
end

/-!
## The basic isotropic weather probes

Move regularity here is an easy application of the broad terminal
grammar test. We also locate the basic probes on stage. At the end
handle the probes for the dry setting.

-/

open scoped KArith

open ZoomCalc Silo Silo.Tabs

open Luma Split Bow Duhamel Glide Stage Stage.Scenario Fill Fill.Birth Tower
open scoped Matrix

open DSL

section

variable [Zoom] [DSL.ChartTheory]

theorem width_move {b R r} (w : 16*b ≤ R) (q : Palette.Quality b 0 b (palette r 0))
    {f : Here → KC} (a : UniformZ R f) (m : Move) (l : m.Legal 0) :
    UniformZ R (fun z : Here => m.op (r z.1) (fun y => f (z.1,y)) z.2) := by
  let p : Fin 1 → Palette Unit (Fin 3) := fun _ => palette r 0
  have h : Broad.Ready R b 0 p := ⟨le_rfl,q.nonneg,w,fun _ => q,fun _ => q.nonneg⟩
  have d : MI.Down (Set.univ : Set (MI Unit)) := ⟨trivial,fun _ _ => trivial⟩
  let t : DSL.Ticket (Fin 1) 1 := fun _ => 1
  have e : t.Enabled 0 := Nat.zero_lt_succ _
  have c := (Broad.theory h d 1).edge e l d.zero (f := fun _ => f) (h.mem _ fun _ => by rwa [sub_zero])
  have := c.space ()
  rw [DSL.Ticket.rate,mul_zero,zero_mul,add_zero,add_zero] at this
  exact this

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop] [Net] [Relay.Press] [Engine]
  [Desk] [Desk.Compact] [Scenario]

/-- Basic width on each pass. -/
def span : Pass → ℝ
  | .ca => Silver.brass
  | .ax => silver.width
  | .cb => 1000 * silver.width

theorem Captain.basic (k : Captain) (p) : iso (span p) ⊆ k.wx p := by
  cases p
  · exact fun _ h => .basic h
  · exact fun _ h => .inl h
  · exact fun _ h => .inl h

namespace Post

variable (k : Post)

theorem fare (p) : 1000 * (k.gear p).b ≤ span p := by
  cases p
  · show 1000 * s 476.81 ≤ Silver.brass
    eprice []
  · show 1000 * (today.year.x * c 69) ≤ today.year.x * c 70
    eprice [today.year.pos]
  · show 1000 * (today.year.x * c 69) ≤ 1000 * (today.year.x * c 70)
    eprice [today.year.pos]

theorem high_fee (p) : s 476.81 ≤ (k.gear p).b := by
  cases p
  · exact le_rfl
  all_goals show _ ≤ today.x * c 69
  all_goals rw [k.home.x]; eprice []

variable [Keel] [GenericTheory] [ArcTheory]

theorem room : 10^210 * k.b.w ≤ s 476.81 := (k.fit .ca).choose_spec.room

theorem width : k.b.width ≤ s 476.81 :=
  max_le (by zprice []) ((mul_le_mul_of_nonneg_right (by norm_num) k.b.toBoat.nonneg).trans k.room)

variable [Relay.Lens.Theory]

theorem slate (p) : Palette.Quality (k.gear p).b 0 (k.gear p).b (palette (k.tack p).rule 0) := by
  have g := (k.tack p).good
  exact ⟨le_rfl,g.nonneg,le_rfl,g.nonneg,
    fun _ => ((k.trial p).valid (k.fit p).choose_spec).sharp,
    fun i => { g.warp i with sec_g_inv := fun v l y z =>
      ((g.warp i).sec_g_inv v l y z).mono (neg_le_neg g.nonneg) }⟩

theorem broad [ChartTheory] (p) (m : Tower.Travel) {f} (h : UniformZ (span p) f) :
    UniformZ (span p) ((k.tack p).move m f) :=
  width_move ((mul_le_mul_of_nonneg_right (by norm_num) (k.slate p).nonneg).trans (k.fare p))
    (k.slate p) h _ m.legal

theorem wall_range (p z) : (k.tack p).wall z ∈ Set.Icc (0:K) 1 :=
  ((k.fit p).choose_spec.wallSlice z.1).wallLight z.2

theorem canvas_range (p z) : (k.tack p).canvas z ∈ Set.Icc (0:K) 1 :=
  ((k.fit p).choose_spec.wallSlice z.1).wall z.2

omit [Relay.Lens.Theory] in
theorem disc_port {z} (h : k.b.On z)
    {u} (a : Arc u) (m : Set.MapsTo u delta (disc k.b.width z)) (i j) :
    Temper arc (fun t => k.b.cfg.J (u t).2 i j) := by
  refine arc_temper ?_ (fun _ ht => (k.port_price (h.step (m ht))).entry i j)
  have r := (Seat.frame_rate k.reg).hol z.2 (h.bound.trans (by kbnd []))
  exact ((r.arc a.snd (fun _ ht => disc_anti (k.b.toBoat.nonneg.trans k.b.width_w)
    (mem_disc.mp (m ht)).snd)).entry i j).congr (fun t ht => by
      rw [k.frame_eq ((h.step (m ht)).bound.trans (by kbnd []))])

theorem iso_alert {r : ℝ} {q} {p : Pass} (h : q ∈ iso r)
    (w : k.b.width ≤ r-k.b.d)
    (m : (k.gear p).b/2 ≤ r-k.b.d ∨
      ∀ i ∈ q.scale.dom, light p (q.visit i) = 1 ∧ fabric p (q.visit i) = 1) :
    (k.tack p).Alert q.scale (sky q) (spot q) := by
  obtain ⟨a,⟨arc_a,ma⟩,rfl⟩ := h
  intro i hi n
  obtain ⟨V,on,e,_⟩ := (k.tack p).active n
  have le : r-k.b.d ≤ r := sub_le_self _ k.b.d_nonneg
  obtain ⟨g,_,hol,j⟩ := k.b.section_of_send (on.bound.trans (by kbnd []))
    (k.b.width_w.trans (w.trans le))
  let z : Here := ((a i).1,V)
  let u : K → Here := fun t => ((a t).1,g (a t).2)
  have diff : Set.MapsTo a delta (disc r (a i)) :=
    fun _ ht => (mem_disc.mp (ma ht)).sub_trans (mem_disc.mp (ma hi)).sub_symm
  have mu t (h : t ∈ delta) : (a t).2 ∈ disc r (k.b.send V) := by
    rw [e]
    exact (mem_disc.mp (diff h)).snd
  have b : Arc u := arc_a.fst.pair (hol.arc arc_a.snd (fun t => mu t))
  have at_u {s} (h : s ≤ r-k.b.d) : Set.MapsTo u delta (disc s z) :=
    fun t ht => disc_anti h (High.pair ((mem_disc.mp (diff ht)).fst.mono le) (j _ (mu t ht)).2)
  have st t (ht : t ∈ delta) : k.b.On (u t) := on.step (at_u w ht)
  have send t (ht : t ∈ delta) : k.b.air (u t) = a t := Prod.ext rfl (j _ (mu t ht)).1
  suffices Arc (fun t => (k.tack p).wall (u t)) ∧ Arc (fun t => (k.tack p).canvas (u t)) from
    ⟨⟨fun t => (u t).2,fair_arc,st,fun t ht => congrArg Prod.snd (send t ht),
      (fun g => arc_temper ((g.hol on).arc b (at_u w)) (fun t ht => g.price (st t ht))),
      k.disc_port on b (at_u w),
      arc_temper this.1 (fun t _ => Price.one.of_le (k.wall_range p (u t)).1
        (k.wall_range p (u t)).2),
      arc_temper this.2 (fun t _ => Price.one.of_le (k.canvas_range p (u t)).1
        (k.canvas_range p (u t)).2)⟩⟩
  rcases m with h|h
  · exact ⟨((k.fit p).choose_spec.wallLight.hol z).arc (c := u) b (at_u h),
      ((k.fit p).choose_spec.wall.hol z).arc (c := u) b (at_u h)⟩
  · refine ⟨(Arc.const 1).congr (fun t ht => ?_), (Arc.const 1).congr (fun t ht => ?_)⟩
    · show 1 = light p (k.b.air (u t))
      rw [send _ ht]; exact (h t ht).1.symm
    · show 1 = fabric p (k.b.air (u t))
      rw [send _ ht]; exact (h t ht).2.symm

omit [Relay.Lens.Theory] in
theorem depth (p) : k.b.width ≤ span p-k.b.d := by
  have w := k.width.trans (k.high_fee p)
  have d : k.b.d ≤ k.b.width := k.b.le.trans k.b.width_w
  karith [w,d,k.fare p,k.b.d_nonneg]

theorem basic_alert {q p} (h : q ∈ iso (span p)) :
    (k.tack p).Alert q.scale (sky q) (spot q) := by
  apply k.iso_alert h (k.depth p) (.inl ?_)
  have d := k.b.le.trans (k.b.width_w.trans (k.width.trans (k.high_fee p)))
  karith [k.fare p,d,k.b.d_nonneg]

end Post

theorem Captain.fair [ArcTheory] [IntegrationTheory] [FourierTheory]
    (k : Captain) {p q} (m : q ∈ k.wx p) : Fair q.scale :=
  ⟨Pass.valid p _ _ q m,Pass.block p m⟩

-- Internal proofs in a fixed camera context.

set_option linter.unusedSectionVars false

namespace Post

theorem light_ca : light .ca = fun _ => 1 := by
  funext x
  dsimp only [light,Function.uncurry,shutter,wax]
  rw [Shade.ramp_left (by kbnd []) (by kbnd []),zero_mul,sub_zero]

theorem fabric_ca : fabric .ca = fun _ => 1 := by
  funext x
  dsimp only [fabric,Function.uncurry,shutter,wax]
  rw [Shade.ramp_left (by kbnd []) (by kbnd []),zero_mul,sub_zero]

theorem wall_high (p x) (h : 0.5 ≤ ann.level x.2 / today.dial.Hdiam) :
    light p x = 1 ∧ fabric p x = 1 := by
  constructor
  · dsimp only [light,Function.uncurry,shutter]
    rw [Shade.ramp_right (by kbnd []) (show 0.3 ≤ _ from le_trans (by kbnd []) h),
      sub_self,mul_zero,sub_zero]
  · dsimp only [fabric,Function.uncurry,shutter]
    rw [Shade.ramp_right (by kbnd []) h, sub_self,mul_zero,sub_zero]

theorem light_low (x) (h : ann.level x.2 / today.dial.Hdiam ≤ 0.2) :
    light .cb x = 0 := by
  dsimp only [light,Function.uncurry,shutter,wax]
  rw [Shade.ramp_right (by kbnd []) (by kbnd []),Shade.ramp_left (by kbnd []) h,
    sub_zero,one_mul,sub_self]

/-! ## Dry pass -/

variable (k : Post) [Keel] [GenericTheory] [ArcTheory]
  [ElemTheory] [FourierTheory] [Duhamel.Solver] [IntegrationTheory]
  [TransferTheory] [FilterTheory]
  [Relay.Lens.Theory] [DSL.ChartTheory]

theorem dry : (k.tack .ca).wall = fun _ => 1 := by
  funext z; show light .ca _ = _; rw [light_ca]

theorem alert_ca {q} (m : q ∈ k.wx .ca) :
    (k.tack .ca).Alert q.scale (sky q) (spot q) := by
  rcases k.radio_cases m with h|h
  · exact k.basic_alert h
  · apply k.radio_alert h
    · rw [light_ca]; exact Temper.one (k.fair m)
    · rw [fabric_ca]; exact Temper.one (k.fair m)

theorem motion_ca (m : Tower.Travel) {f} (h : Cue (k.wx .ca) f) :
    Cue (k.wx .ca) ((k.tack .ca).move m f) := by
  let t := k.tack .ca
  have b := k.broad .ca m (h.uniform (k.basic .ca))
  have s := Lamp.cue_spectrum.mp h
  obtain ⟨p,r⟩ := k.payment s.re
  obtain ⟨p',r'⟩ := k.payment s.im
  have g : k.b.Azure false ((t.move m f) ∘ k.b.air) := by
    have a : k.b.Azure false (m.trace k.b t.wall (f ∘ k.b.air)) := by
      unfold t
      rw [k.dry]
      refine m.trace_azure (.const _) (fun _ _ l => Temper.one l.fair)
        (fun _ _ l => ⟨k.luminous s.re l,k.luminous s.im l⟩)
        ((h.lifts.comp k.b.air_lifts (fun _ _ => trivial)).mono (Set.subset_univ _))
        (p := min p p') (fun z h => price_kc_iff.mpr
          ⟨(r z h.on).mono (min_le_left ..),(r' z h.on).mono (min_le_right ..)⟩)
    intro S u l
    refine ⟨l.fair.congr (a l).1 (fun i hi => ?_),l.fair.congr (a l).2 (fun i hi => ?_)⟩
    all_goals dsimp only; rw [Function.comp_apply,t.move_eq _ h.lifts (l.on i hi)]
  have d x (n : ¬ k.Cast x) : t.move m f x = 0 := by
    apply t.dark
    by_contra u
    obtain ⟨V,on,e,_⟩ := t.active u
    exact n ⟨_,on,Prod.ext rfl e⟩
  refine ⟨b.lifts,fun q c => ?_⟩
  rcases k.radio_cases c with e|e
  · exact (cue_iso.mpr b).passes q e
  · exact ⟨k.broadcast (f := fun x => (t.move m f x).re)
      ⟨fun x n => by simp [d x n],fun _ _ l => (g l).1⟩ c e,
      k.broadcast (f := fun x => (t.move m f x).im)
      ⟨fun x n => by simp [d x n],fun _ _ l => (g l).2⟩ c e⟩

/-! ## Dry agreement inland -/

abbrev level (x : Here) := ann.level x.2
def layer (z) := level (k.b.air z)

variable (m : Tower.Travel) {z : Here} {s : K}

def strip (p : Pass) (f : Here → KC) (z s) :=
  ((m.density k.b (k.tack p).wall (k.b.atTime z s) : KC) * f (k.b.air (k.b.atTime z s))) *
    m.χ k.b z s

def beacon (p z) := m.lamp k.b (k.tack p).wall z

theorem formula {f} (l : Lifts f) (h : k.b.On z) (p) :
    (k.tack p).move m f (k.b.air z) =
      (k.beacon m p z : KC) * integralZ dial (k.strip m p f z) :=
  (k.tack p).move_eq m l h

theorem blackout (p f) {x} (n : ¬ k.Cast x) : (k.tack p).move m f x = 0 := by
  apply (k.tack p).dark
  by_contra u
  obtain ⟨V,on,e,_⟩ := (k.tack p).active u
  exact n ⟨_,on,Prod.ext rfl e⟩

def Lit (z) := k.b.glows z ≠ 0

theorem mark (h : k.Lit z) : k.b.Mark (k.b.astern z) := glows_mark h

theorem beacon_lit {p} (h : k.beacon m p z ≠ 0) : k.Lit z :=
  (mul_ne_zero_iff.mp (flash_ne h)).1

structure Reach (z : Here) (s : K) : Prop where
  lit : k.Lit z
  child : k.Lit (k.b.atTime z s)
  bound : -0.1*k.b.l ≤ m.σ*s
  kernel : m.χ k.b z s ≠ 0

theorem reach_of {p f} (l : k.Lit z) (n : k.strip m p f z s ≠ 0) :
    k.Reach m z s ∧ (k.tack p).wall (k.b.atTime z s) ≠ 0 ∧
      f (k.b.air (k.b.atTime z s)) ≠ 0 := by
  obtain ⟨n',x⟩ := mul_ne_zero_iff.mp n
  obtain ⟨d,h⟩ := mul_ne_zero_iff.mp n'
  have den : m.density k.b (k.tack p).wall (k.b.atTime z s) ≠ 0 :=
    fun e => d (by rw [e,KC.ofK_zero])
  obtain ⟨-,b,w⟩ := m.density_hit den
  rw [time_at] at b
  exact ⟨⟨l,(mul_ne_zero_iff.mp (flash_ne (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp den).2).1)).1,b,x⟩,w,h⟩

namespace Reach
variable {k m}
variable (h : k.Reach m z s)
include h

theorem on : k.b.On z := (k.mark h.lit).lineup

theorem small : |s| ≤ 1.5 := by
  rw [← k.b.time_at z s]
  exact (k.mark h.child).time

theorem slot : s ∈ Tower.slot :=
  slot_of (h.small.trans (by kbnd []))

theorem way (x : 0 ≤ k.layer z)
    (y : k.layer (k.b.atTime z s) ≤ 0.01 * ann.quiet) :
    |k.b.time z - s| ≤ 10 * (k.layer (k.b.atTime z s) - k.layer z) := by
  let pos := fun t => (k.f.shot k.a k.e z.1).chart.pos (k.cfg.out t)
  have a : ann.level (pos (k.b.astern z)) = k.layer z :=
    congrArg ann.level ((k.tack .ca).position z)
  have b : ann.level (pos (Function.update (k.b.astern z) 3 s)) =
      k.layer (k.b.atTime z s) := by
    rw [show Function.update (k.b.astern z) 3 s = k.b.astern (k.b.atTime z s) by
      rw [back_at]; ext i; fin_cases i <;> rfl]
    exact congrArg ann.level ((k.tack .ca).position (k.b.atTime z s))
  rw [← a] at x ⊢
  rw [← b] at y ⊢
  refine k.ready.way k.member k.e z.1 _ _ (k.mark h.lit).band
    (k.mark h.lit).time h.small ?_ x y
  show k.b.time z ≤ s ∧ s ≤ 0.1*k.b.l ∨ s ≤ k.b.time z ∧ -(0.1*k.b.l) ≤ s
  have o := m.order h.on h.slot h.kernel
  have q := h.bound
  rcases m.sign with e|e <;> rw [e] at o q
  · right; constructor <;> karith [o,q]
  · left; constructor <;> karith [o,q]

end Reach

variable [Cap] [Echo] [Forecast.Ready]

abbrev Dheight := today.dial.Hdiam

include k

theorem height_pos : 0 < Dheight := k.home.weight.fee_pos

theorem heights : Dheight < 0.1 * Silver.Z ∧ 5 * Silver.Z < 0.01 * ann.quiet := by
  have a := k.home.weight
  have A : High Silver.zVal Dheight :=
    a.fee_exact.price.high (by zprice [a.brass_fee])
  have B : High (s 475) (5 * Silver.Z) := by zprice []
  have A' : ExactPrice Silver.zVal (0.1 * Silver.Z) := by zprice []
  have B' : ExactPrice (s 475) (0.01 * ann.quiet) := by zprice [k.home.quiet_exact]
  have m := A.abs_lt A'.low; have n := B.abs_lt B'.low
  rw [abs_of_pos k.height_pos,abs_of_pos (mul_pos (by kbnd []) Silver.Z_pos)] at m
  rw [abs_of_pos (mul_pos (by kbnd []) k.home.quiet_pos),
    abs_of_pos (mul_pos (by kbnd []) Silver.Z_pos)] at n
  exact ⟨m,n⟩

omit k in
/-- Inland region: dry walls, and passed to relevant children. -/
structure Inland (P : K → Prop) : Prop where
  wall {x} : P x → 0.5*Dheight ≤ x
  pass {x y} : P x → (y ≤ 0.01*ann.quiet → x ≤ y) → P y

def farTie (x : K) : Prop := ∀ r : ℝ, r < 0.6 → K.real r * Dheight ≤ x

theorem tied : Inland farTie where
  wall p := by
    rw [← show K.real 0.5 = 0.5 by norm_num [map_ofNat]]
    exact p _ (by norm_num)
  pass {x y} p q r s := by
    by_contra! n
    have e : K.real r ≤ 1 :=
      ((K.real_strictMono (s.trans (by norm_num : (0.6:ℝ) < 1))).trans_eq (map_one _)).le
    have d := mul_le_mul_of_nonneg_right e k.height_pos.le
    exact n.not_ge ((p r s).trans (q (by
      karith [d,n,k.heights.1,k.heights.2,k.height_pos])))

theorem deep {r : ℝ} (l : 0.3 < r) (u : r ≤ 2) :
    Inland (fun x => K.real r * Silver.Z ≤ x) where
  wall p := by
    have e := K.real_strictMono l
    rw [show K.real 0.3 = 0.3 by norm_num [map_ofNat]] at e
    exact (show 0.5*Dheight ≤ 0.3*Silver.Z by karith [k.height_pos,k.heights.1]).trans
      ((mul_le_mul_of_nonneg_right e.le Silver.Z_pos.le).trans p)
  pass p q := by
    have e := K.real_strictMono.monotone u
    rw [map_ofNat] at e
    have d := mul_le_mul_of_nonneg_right e Silver.Z_pos.le
    by_contra! n
    exact n.not_ge (p.trans (q (by karith [n,d,k.heights.2,Silver.Z_pos])))

variable {P : K → Prop}

theorem clear (h : Inland P) (p) (x) (hx : P (level x)) :
    light p x = 1 ∧ fabric p x = 1 :=
  wall_high p x ((le_div_iff₀ k.height_pos).mpr (h.wall hx))

theorem white (h : Inland P) (p) {z} (hx : P (k.layer z)) : (k.tack p).wall z = 1 :=
  (k.clear h p _ hx).1

theorem inland_move (h : Inland P) {f g} (l : Lifts f) (l' : Lifts g) {v}
    (e : ∀ x, P (ann.level x) → f (v,x) = g (v,x))
    (p) (x) (hx : P (ann.level x)) :
    (k.tack p).move m f (v,x) = (k.tack .ca).move m g (v,x) := by
  by_cases c : k.Cast (v,x)
  · obtain ⟨z,on,d⟩ := c
    have ve : z.1 = v := congrArg Prod.fst d
    have hz : P (k.layer z) := by unfold layer; rw [d]; exact hx
    rw [← d,k.formula m l on,k.formula m l' on,
      show k.beacon m p z = k.beacon m .ca z by
        unfold beacon Tower.Travel.lamp
        rw [k.white h p hz,k.white h .ca hz]]
    by_cases a : k.beacon m .ca z = 0
    · rw [a,KC.ofK_zero,zero_mul,zero_mul]
    have lit := k.beacon_lit m a
    congr 2
    funext s
    by_cases r : k.Reach m z s
    · have y := h.pass hz (fun hy => by
        have w := r.way ((mul_nonneg (by kbnd []) k.height_pos.le).trans (h.wall hz)) hy
        karith [w,abs_nonneg (k.b.time z-s)])
      unfold strip Tower.Travel.density
      subst v
      rw [k.white h p y,k.white h .ca y]
      have eq : f (k.b.air (k.b.atTime z s)) = g (k.b.air (k.b.atTime z s)) := e _ y
      rw [eq]
    · exact (not_ne_iff.mp (fun n => r (k.reach_of m lit n).1)).trans
        (not_ne_iff.mp (fun n => r (k.reach_of m lit n).1)).symm
  rw [k.blackout _ _ _ c,k.blackout _ _ _ c]

theorem rule_tie {v v'} (e : Lamp.hue v = Lamp.hue v') :
    (k.tack .ca).rule v = (k.tack .ca).rule v' := by
  have g : (k.b.load v).g = (k.b.load v').g := by
    show (k.f.load k.a k.e v).g = (k.f.load k.a k.e v').g
    rw [k.rig.field,k.rig.field,k.ready.nom]
    unfold nom; rw [e]
  have w : (k.tack .ca).shot v = (k.tack .ca).shot v' := by
    show k.b.wetShot (light .ca) (fabric .ca) v = k.b.wetShot (light .ca) (fabric .ca) v'
    rw [light_ca,fabric_ca]
    unfold wetShot Tower.wet; rw [g]
  unfold Tack.rule Tack.wing; rw [w]

theorem motion_ax {f} (h : Cue (k.wx .ax) f) :
    Cue (k.wx .ax) ((k.tack .ax).move m f) := by
  obtain ⟨u,t⟩ := Silver.cue_PAx_iff.mp h
  refine Silver.cue_PAx_iff.mpr ⟨k.broad .ax m u, ?_⟩
  intro x hx φ ψ z w
  let v := ![φ, ψ, z]
  let v' := ![φ, ψ, w]
  let g : Here → KC := fun y => f (v',y.2)
  have l : Lifts g := h.lifts.comp ((LiftsOn.const v').pair LiftsOn.id.snd) (fun _ _ => trivial)
  have e (y) (hy : farTie (ann.level y)) : f (v,y) = g (v,y) := t _ hy ..
  rw [k.inland_move m k.tied h.lifts l e _ _ hx,
    k.inland_move m k.tied h.lifts h.lifts (fun _ _ => rfl) _ _ hx,Tack.move,Tack.move]
  dsimp only
  rw [k.rule_tie (show Lamp.hue v = Lamp.hue v' from rfl)]

theorem motion {p} (n : p ≠ Pass.cb) {f} (h : Cue (k.wx p) f) :
    Cue (k.wx p) ((k.tack p).move m f) := by
  cases p
  · exact k.motion_ca m h
  · exact k.motion_ax m h
  · exact (n rfl).elim

theorem alert_ax {q} (h : q ∈ k.wx .ax) :
    (k.tack .ax).Alert q.scale (sky q) (spot q) := by
  rcases h with e|⟨x,φ,ψ,ζ,hx,rfl⟩
  · exact k.basic_alert e
  · let v := fun i => ![φ,ψ,ζ i]
    have wall (i) := k.clear k.tied .ax (v i,x) hx
    have r : k.Radio (Silver.tie x φ ψ ζ) := by
      rintro ⟨_,_,U,h,e⟩
      let u : K → Here := fun i => (v i,U)
      have s : k.b.Spun u := ⟨Arc.const (k.b.az (u 0)),fun _ _ => mem_disc.mp mem_disc_self⟩
      refine ⟨u,?_,fun _ => rfl,fun _ _ => ⟨h,e⟩⟩
      by_cases g : Luma.Ring (k.b.Z U)
      · exact Wire.sharp ⟨s,.build g.core (.const (k.b.Z U)) (fun _ _ => .refl _),
          k.b.ψ (u 0) + turn k.b.c.wind (k.b.Z U),fun _ _ => (add_sub_cancel_right ..).symm⟩
      · exact Wire.yaw s ⟨g,fun _ _ => rfl⟩
    exact k.radio_alert r .ax
      ((Temper.one fair_arc).congr fair_arc (fun i _ => (wall i).1.symm))
      ((Temper.one fair_arc).congr fair_arc (fun i _ => (wall i).2.symm))

theorem alert_deep {q} (h : q ∈ k.wx .ca)
    (d : ∀ i ∈ q.scale.dom, Silver.deep (level (q.visit i))) :
    (k.tack .cb).Alert q.scale (sky q) (spot q) := by
  have c i (hi : i ∈ q.scale.dom) : light .cb (q.visit i) = 1 ∧ fabric .cb (q.visit i) = 1 := by
    obtain ⟨r,lo,a⟩ := d i hi
    exact k.clear (k.deep (lt_min lo (by norm_num)) (min_le_right ..)) _ _
      ((mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (min_le_left ..)) Silver.Z_pos.le).trans a)
  rcases k.radio_cases h with e|r
  · exact k.iso_alert e (k.depth .ca) (.inr c)
  · have u := Temper.one (k.fair h)
    exact k.radio_alert r .cb (u.congr (k.fair h) (fun i hi => (c i hi).1.symm))
      (u.congr (k.fair h) (fun i hi => (c i hi).2.symm))

/-! ## Reduce splicing to coastal probes -/

/-- Shift up the dry root flash. -/
def next : Tower.Travel where
  toMove := { m.toMove with root := m.root+1 }
  legal := ⟨m.legal.scale,m.legal.kernel⟩

def gauze (x : Here) :=
  flare m.root (((k.tack .cb).chart x.1).pad x.2)

theorem double (e : k.beacon m .cb z ≠ 0) :
    k.beacon (next m) .ca z = 1 := by
  have h : 1 < 2^(m.root+1) * (k.b.glows z * (k.tack .cb).wall z) :=
    flare_nonzero (fun n => e ((KC.ofK_eq_zero _).mp n))
  unfold beacon Tower.Travel.lamp
  rw [k.dry]
  apply KC.ofK_injective
  rw [KC.ofK_one]
  show flare (m.root+1) (k.b.glows z * 1) = 1
  refine flare_one ?_
  rw [← mul_assoc] at h ⊢
  have p : 0 < 2^(m.root+1) * k.b.glows z :=
    pos_of_mul_pos_left (zero_lt_one.trans h) (k.wall_range .cb z).1
  exact h.le.trans (mul_le_mul_of_nonneg_left (k.wall_range .cb z).2 p.le)

theorem high {f} (l : Lifts f)
    (off : ∀ x, level x ≤ Silver.Z → f x = 0) :
    (k.tack .cb).move m f =
      (k.tack .ca).move (next m) f * (fun x => (k.gauze m x : KC)) := by
  funext x
  rw [Pi.mul_apply]
  by_cases c : k.Cast x
  · obtain ⟨z,h,rfl⟩ := c
    rw [k.formula m l h,k.formula (next m) l h,
      show k.gauze m (k.b.air z) = k.beacon m .cb z from
        congrArg (flare m.root) ((k.tack .cb).pad (h.bound.trans (by kbnd [])))]
    by_cases e : k.beacon m .cb z = 0
    · rw [e,KC.ofK_zero,zero_mul,mul_zero]
    rw [k.double m e,KC.ofK_one,one_mul,mul_comm _ (k.beacon m .cb z : KC)]
    congr 2
    funext s
    change k.strip m .cb f z s = k.strip m .ca f z s
    by_cases u : k.layer (k.b.atTime z s) ≤ Silver.Z
    · unfold strip; rw [off _ u,mul_zero,mul_zero]
    · have hz : K.real 1 * Silver.Z ≤ k.layer (k.b.atTime z s) := by
        rw [map_one,one_mul]; exact le_of_not_ge u
      have w := k.deep (r := 1) (by norm_num) (by norm_num)
      unfold strip Tower.Travel.density
      rw [k.white w .cb hz,k.white w .ca hz]
  · rw [k.blackout _ _ _ c,k.blackout _ _ _ c,zero_mul]

def ShoreAlert : Prop :=
  ∀ ⦃u⦄, silver.Shape u → ∀ a, (k.tack .cb).Alert arc a (fun t => ann.pocketChart (u t))

def Short : Prop :=
  ∀ ⦃f⦄, Lifts f → silver.Hear f → (∀ x, 2 * Silver.Z ≤ level x → f x = 0) →
    silver.Hear ((k.tack .cb).move m f)

theorem alert (s : k.ShoreAlert) {p q} (h : q ∈ k.wx p) :
    (k.tack p).Alert q.scale (sky q) (spot q) := by
  cases p with
  | ca => exact k.alert_ca h
  | ax => exact k.alert_ax h
  | cb =>
    rcases h with h|⟨g,d⟩|⟨u,a,g,rfl⟩
    · exact k.basic_alert h
    · exact k.alert_deep g d
    · exact s g a

theorem splice (a : k.ShoreAlert) (s : k.Short m) :
    silver.Splice (k.wx .ca) ((k.tack .cb).move m) where
  deep lo hi f g l c e :=
    ⟨_, k.motion_ca m c, fun x h =>
      k.inland_move m (k.deep lo hi) l c.lifts (fun _ h => e _ h) _ _ h⟩
  high c e := by
    refine ⟨_,k.gauze m,k.motion_ca (next m) c,?_,k.high m c.lifts e⟩
    intro u h v
    have p := (a h v).pad fair_arc
    exact ((flare_uniform m.root).hol _).arc p.ok (fun _ ht => p.high ht)
  short l h e := s l h e

end Post

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
