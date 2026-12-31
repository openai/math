module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge.Forge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Wager

/-!
# Wage positions (F.D5, D8)

Geometry and the local packet equations. The fixed point is decoded on
a slot, in an exact moving frame. We work first with all four physical
coordinates (axial constraint used later). A pose possesses a passive
cover time, allowing us to lift from a cover on which the chirps are
simple.

See `Forge` for the abstract carrier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora Elastic Elastic.Taylor Elastic.Taylor.Oven Trade
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b}

/-- A pilot region in physical coordinates. -/
structure Pose (o : Office b) where
  c : o.a.Cell
  n : Node b.page
  S : Set K4
  tv : TV

namespace Pose

variable (a : Pose o)

abbrev sky : Air := ![0,0,a.tv 1]
abbrev p (q : K4) := o.a.send a.c (a.tv 0) q
abbrev ξ := o.a.mark a.c a.n.job
abbrev X (q : K4) := b.ann.pocketChart (a.p q)
abbrev d (q : K4) := o.field a.sky (a.ξ q) (a.p q)

def space : Forge.Space where
  S := a.S
  g q := ((o.a.lensAt a.c).metric b.ann o.a.lamp q).map KC.ofK
  Λ := KC.ofK (((o.a.lensAt a.c).unit b.ann o.a.lamp)^2 * b.lam)

/-- Fee row: label, phase, momentum, axial frequency. We can enforce
the momentum identities through a pose by using zero momenta off the pose. -/
abbrev Row (m : Menu) := Label m × Forge.Φ × Forge.Space.Hz × K

variable {m : Menu}

abbrev Row.key (t : Row m) := t.1
abbrev Row.phi (t : Row m) := t.2.1
abbrev Row.hz (t : Row m) := t.2.2.1
abbrev Row.coin (t : Row m) := t.2.2.2

def ray (r : Ray b.page) (x : Chit b.page K) : Row b.page :=
  ((show Stem o.a from (a.c,r,x)).word,
    fun q => o.a.note a.c r x (a.ξ q) (a.p q),
    a.S.indicator (o.a.graver a.c r x),
    o.a.coin a.c r x)

def take (k : Form) (t : Row b.page) (f : Packet b.page) (q : K4) : KM :=
  KC.phase (-t.phi q) • k.toGlass o.a a.c (a.p q) (f.seats (a.d q) t.key)

def bar {σ : Type} [Finite σ] (p : Sample b.page σ) (t : σ → Row b.page) : Forge.Bar σ where
  toSpace := a.space
  p i := (t i).hz
  y I := a.take .metric (∑ i ∈ I, t i) (p.grit o.rig I).y
  F I := a.take .density (∑ i ∈ I, t i) (p.grit o.rig I).F

end Pose

namespace Wager
variable {n : Node b.page} (w : Wager o n)

def pose : Pose o := ⟨w.s.cell,n,{q | Forge.drop w.room.toPatch q ∈ w.room.area},w.tv⟩

abbrev apr := Forge.drop w.room.toPatch

def leg (i : Leg n.kind) : Pose.Row b.page :=
  w.pose.ray (n.ray i) (key n w.s w.t i).x

/-- One-time offset (the target cash digit). -/
def rent : Pose.Row b.page :=
  (0,
    (fun q => w.pod.phase (w.pose.ξ q) (w.pose.p q)),
    w.pose.S.indicator (w.room.offset ∘ w.apr),
    w.s.cash * b.mz)

def kBar (i : Leg n.kind) (d : IOU) (f : Spark) : Forge.Bar Bool :=
  w.pose.bar (kPack o n w.s w.t i d f)
    (fun b => if b then w.rent - w.leg i else w.leg i)

def wBar (e : Edge n.kind) (f : Part → Spark) : Forge.Bar Part :=
  w.pose.bar (wPack o n w.s w.t e f) (w.leg ∘ dims.hit e)

/-- The slot view at a payment. -/
abbrev view (r : Ray b.page) (x : Chit b.page K) (q : K4) :=
  o.vignette.view (w.pose.X q) (w.pose.ray r x).key.1

abbrev incoming (i : Leg n.kind) (q : K4) : Bench :=
  w.room.bench (w.freq i) (w.apr q)
abbrev old (r : Ray b.page) (q : K4) : Bench :=
  w.room.bench (o.a.rail w.s.cell r w.s.parent).p (w.apr q)

structure Reads (q : K4) (p : Axis.Pixel KC) (z : Bench) : Prop where
  roundtrip (v) : p.label (p.emit v) = v
  test (X) :
    assess p X =
      z.test (Form.density.toGlass o.a w.s.cell (w.pose.p q) X)
  label (X) :
    p.label X =
      z.read (Form.metric.toGlass o.a w.s.cell (w.pose.p q) X)

structure Stage : Prop where
  lab_lifts (i) {y} (hy : LiftsOn y w.room.area) : LiftsOn (w.room.lab (w.freq i) y) w.room.area
  axial : w.pose.space.Axial w.room.toPatch
  freq (i) : w.pose.space.Engraved w.room.toPatch (w.leg i).hz (w.freq i)
  rent : w.pose.space.Engraved w.room.toPatch w.rent.hz w.room.offset
  sum (e : Edge n.kind) (he : ¬ dims.Feature e) :
    ∑ i, w.leg (dims.hit e i) = w.rent
  sum_old {e : Edge n.kind} {r arm} (he : dims.Feature e) (hr : n.prev? = some (r,arm)) :
    ∑ i, w.leg (dims.hit e i) = w.rent + w.pose.ray r w.s.parent
  view (i) (q) (hq : q ∈ w.pose.S) :
    w.Reads q (w.view (n.ray i) (-(key n w.s w.t i).x) q) (w.incoming i q)
  old {r arm} (hr : n.prev? = some (r,arm)) (q) (hq : q ∈ w.pose.S) :
    w.Reads q (w.view r w.s.parent q) (w.old r q)

/-- Incoming and reverse equations at the slot. -/
structure Two (i : Leg n.kind) (d : IOU) (f : Spark) : Prop where
  hot : (w.kBar i d f).Hot w.room.w
  equations : (w.kBar i d f).Equations
  primary : (w.kBar i d f).Solves {false}
  slice (j q) (hq : q ∈ w.pose.S) :
    SW.Slice axis ((w.kBar i d f).y {j} q)
  four (q) (hq : q ∈ w.pose.S) :
    (w.incoming i q).rest ((w.kBar i d f).F {true} q) = 0

  debt (q) (hq : q ∈ w.pose.S) :
    (w.incoming i q).read ((w.kBar i d f).y {true} q) =
      w.atTV d (w.apr q)
  lab (x) (hx : x ∈ w.room.area) (hr : x 2 = w.room.sRef) :
    (w.room.bench (w.freq i) x).read ((w.kBar i d f).y {false} (Forge.top x)) =
      f (w.here i x)

/-- Equations for an edge not paying a parent. -/
structure New (e : Edge n.kind) (f : Part → Spark) : Prop where
  hot : (w.wBar e f).Hot w.room.w
  equations : (w.wBar e f).Equations
  solves (I) (hne : I.Nonempty) (hi : I.card + 2 ≤ Fintype.card Part) :
    (w.wBar e f).Solves I
  slice (I) (hne : I.Nonempty) (hi : I ≠ Finset.univ) (q) (hq : q ∈ w.pose.S) :
    SW.Slice axis ((w.wBar e f).y I q)
  four (i q) (hq : q ∈ w.pose.S) :
    (w.incoming (dims.hit e i) q).rest
      ((w.wBar e f).F (Finset.univ.erase i) q) = 0
  lab (i q) (hq : q ∈ w.pose.S) :
    (w.incoming (dims.hit e i) q).read
      ((w.wBar e f).y (Finset.univ.erase i) q) = 0

/-- Identities at the zero ticket. -/
structure Central : Prop where
  metro {y} (h : Packs o w.pod 0 y) :
    w.pose.space.Local (w.pose.take .metric w.rent y)
  dens {F} (h : Packs o w.pod 0 F) :
    w.pose.space.Local (w.pose.take .density w.rent F)

  linear {y} (h : Packs o w.pod 0 y) :
    Set.EqOn (w.pose.space.lin w.rent.hz (w.pose.take .metric w.rent y))
      (w.pose.take .density w.rent (libra o.rig y)) w.pose.S
  div {F} (h : Packs o w.pod 0 F) (hdiv : divNom o.rig F = 0)
      (q) (hq : q ∈ w.pose.S) :
    w.pose.space.div w.rent.hz (w.pose.take .density w.rent F) q = 0

/-- Slot certificate: exact equations at nonpaying edges,
and leading estimate at paying edges. `paid` means we are already
able to read rolled debts on the slot. -/
structure Verified : Prop where
  stage : w.Stage
  central : w.Central
  two (i) {d f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f)
    (paid : ∀ q ∈ w.pose.S,
      let t := w.rent - w.leg i
      KC.phase (-t.phi q) •
          (lay o n w.s w.t i d).seats (w.pose.d q) t.key =
        (o.vignette.view (w.pose.X q) t.key.1).emit (w.atTV d (w.apr q))) :
    w.Two i d f
  new {e f} (he : ¬ dims.Feature e) (hf : ∀ i, Tender b n.date.val (f i)) :
    w.New e f
  old {e r a f} {q : Part → ℝ} (he : dims.Feature e) (hr : n.prev? = some (r,a))
    (hf : ∀ i, Tender b n.date.val (f i)) (price : ∀ i, Price (q i) (f i))
    (x) (hx : x ∈ w.room.area) :
    Price ((∑ i, q i) + b.i 11)
      (KC.ofK (w.s.normer n) •
        (w.old r (Forge.top x)).test ((w.wBar e f).F Finset.univ (Forge.top x))
        - w.pennon e f x)

end Wager

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
