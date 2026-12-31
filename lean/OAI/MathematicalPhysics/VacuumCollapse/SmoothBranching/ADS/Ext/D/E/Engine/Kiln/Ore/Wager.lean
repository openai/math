module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnOreLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassBadge

/-!
# Wedge receipts at a pilot (F.D5, F.D8)

Fix a session, tags, and passive variables.

* Loom wedges, pair filler wedges (no payment to a parent), and
  the debt terms: exact equation receipts. Includes missing-leg
  equations, Ward identities, and liftability of the densities so
  these identities can be used exactly also in superposition.
* Pair wedges on a paying edge: instead a leading formula, with
  gain. For use against the hard-rank determinant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora Elastic Elastic.Taylor Elastic.Taylor.Oven Trade
open scoped ZoomCalc.Tablet Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book}

structure Wager (o : Office b) (n : Node b.page) where
  s : Session o.a
  t : Tags b
  tv : TV

namespace Wager

variable {o : Office b} {n : Node b.page} (w : Wager o n)

abbrev pod := w.s.pod (h := o.toJar) n
abbrev room := o.a.scene w.s.cell n w.s.cash
abbrev freq (i : Leg n.kind) : Freq :=
  (o.a.rail w.s.cell (n.ray i) (w.s.pay n w.t)).p
abbrev opp (i : Leg n.kind) := w.room.offset - w.freq i

abbrev here (i : Leg n.kind) (x : Pnt) :=
  tuple o.a w.s.cell (n.ray i) (Atlas.tile x) (w.tv 0) (w.tv 1)

abbrev atTV {A : Type} (g : Booth → A) (x : Pnt) := g (x,w.tv)

/-- Primary wave, reverse leg wave for a debt, and the interacting
waves on an edge; also the missing-leg residual densities, tested
to give `DM`/`WM`. Edge accounts here are for nonpaying edges only. -/
structure Chest (w : Wager o n) where
  pill : Leg n.kind → Spark → Wave
  fane : Leg n.kind → IOU → Wave
  weave : Edge n.kind → (Part → Spark) → Finset Part → Wave
  peakD : Leg n.kind → IOU → Wave
  peakW : Edge n.kind → (Part → Spark) → Part → Wave

structure Primary (i : Leg n.kind) (f : Spark) (y : Wave) : Prop where
  primary : w.room.Primary w.room.w (w.freq i) y
  lab (x) (hx : x ∈ w.room.area) (hr : x 2 = w.room.sRef) :
    w.room.lab (w.freq i) y x = f (w.here i x)
  solves (x) (hx : x ∈ w.room.area) : w.room.lin (w.freq i) y x = 0

/-- Missing-leg equations. -/
structure Peak (i : Leg n.kind) (P : IOU) (F : Wave) : Prop where
  hol (x) (hx : x ∈ w.room.area) : Hol F (disc w.room.w x)
  symm (x) (hx : x ∈ w.room.area) : (F x).IsSymm
  four : w.room.Four (w.freq i) F
  div (x) (hx : x ∈ w.room.area) : w.room.div (w.opp i) F x = 0
  formula (x) (hx : x ∈ w.room.area) : w.atTV P x = w.room.test (w.freq i) F x

namespace Chest

variable {w} (Y : Chest w)

structure Reverse (i : Leg n.kind) (d : IOU) : Prop where
  debt : w.room.Debt w.room.w (w.freq i) (w.opp i) (Y.fane i d)
  lab (x) (hx : x ∈ w.room.area) :
    w.room.lab (w.freq i) (Y.fane i d) x = w.atTV d x
  peak : w.Peak i (DM o 0 n w.s w.t i d) (Y.peakD i d)
  peak_eq (x) (hx : x ∈ w.room.area) :
    Y.peakD i d x = w.room.lin (w.opp i) (Y.fane i d) x

structure Pairing (i : Leg n.kind) (d : IOU) (f : Spark) : Prop where
  soft (x) (hx : x ∈ w.room.area) :
    w.atTV (KSoft o n w.s w.t i d f) x =
    w.room.quad (w.freq i) (w.opp i) (Y.pill i f) (Y.fane i d) x
  div (x) (hx : x ∈ w.room.area) :
    w.room.div w.room.offset (w.atTV (KSoft o n w.s w.t i d f)) x +
      w.room.bendOn (w.freq i) (Y.pill i f) (Y.peakD i d x) x = 0

structure Wedge (e : Edge n.kind) (f : Part → Spark) : Prop where
  single (i) : Y.weave e f {i} = Y.pill (dims.hit e i) (f i)
  aperture (i) : w.room.Open w.room.w (w.freq ∘ dims.hit e) i (Y.weave e f)
  peak (i) : w.Peak (dims.hit e i) (WM o 0 n w.s w.t e f i) (Y.peakW e f i)
  peak_eq (i) (x) (hx : x ∈ w.room.area) :
    Y.peakW e f i x =
    w.room.pnl (w.freq ∘ dims.hit e) (Y.weave e f) (Finset.univ.erase i) x
  soft (x) (hx : x ∈ w.room.area) :
    w.atTV (WSoft o n w.s w.t e f) x =
    w.room.src (w.freq ∘ dims.hit e) (Y.weave e f) Finset.univ x
  div (x) (hx : x ∈ w.room.area) :
    w.room.div w.room.offset (w.atTV (WSoft o n w.s w.t e f)) x +
      ∑ i, w.room.bendOn (w.freq (dims.hit e i))
        (Y.pill (dims.hit e i) (f i)) (Y.peakW e f i x) x = 0

end Chest

/-- Reading through the nominal linear operators in the soft charge. -/
structure HC : Prop where
  div {F} (h : Packs o w.pod 0 F) (hdiv : divNom o.rig F = 0)
      (x) (hx : x ∈ w.room.area) :
    w.room.div w.room.offset (w.atTV (read o w.pod .density F)) x = 0
  linear {y} (h : Packs o w.pod 0 y) (x) (hx : x ∈ w.room.area) :
    w.atTV (read o w.pod .density (libra o.rig y)) x =
      w.room.lin w.room.offset (w.atTV (read o w.pod .metric y)) x

/-- Leading test, at a paying edge. -/
def pennon (e : Edge n.kind) (f : Part → Spark) (x : Pnt) : Fin 2 → KC :=
  ∑ u, (∏ i, f i (w.here (dims.hit e i) x) (u i)) •
    (KC.ofK ∘ o.a.badge w.s.cell n none e u)

structure ChestJoint {J R : Type} [Reps J R] [Tabular J] (Y : Chest w) : Prop where
  lifts_pill (i) {f : J → Spark} (good : ∀ j, Tender b n.date.val (f j))
    (price : ∃ q, Price q f) (lift : Lifts (Function.uncurry f)) :
    LiftsOn (fun z => Y.pill i (f z.1) z.2) {z : J × Pnt | z.2 ∈ w.room.area}
  lifts_peakD (i) {d : J → IOU} (good : ∀ j, w.pod.Ready (d j))
    (price : ∃ q, Price q d) (lift : Lifts (Function.uncurry d)) :
    LiftsOn (fun z => Y.peakD i (d z.1) z.2) {z : J × Pnt | z.2 ∈ w.room.area}
  lifts_peakW {e} (he : ¬ dims.Feature e) {f : J → Part → Spark}
    (good : ∀ j i, Tender b n.date.val (f j i))
    (price : ∃ q, Price q f) (lift : ∀ i, Lifts (fun z : J × KV 4 => f z.1 i z.2)) (i) :
    LiftsOn (fun z => Y.peakW e (f z.1) i z.2) {z : J × Pnt | z.2 ∈ w.room.area}

structure Success (Y : Chest w) : Prop extends HC w where
  primary (i) {f} (hf : Tender b n.date.val f) :
    w.Primary i f (Y.pill i f)
  reverse (i) {d} (hd : w.pod.Ready d) :
    Y.Reverse i d
  pairing (i) {d} {f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f) :
    Y.Pairing i d f
  wedge {e} {f : Part → Spark} (he : ¬ dims.Feature e)
    (hf : ∀ i, Tender b n.date.val (f i)) :
    Y.Wedge e f
  leading {e r a} (he : dims.Feature e) (hr : n.prev? = some (r, a))
    {f : Part → Spark} {q : Part → ℝ}
    (hf : ∀ i, Tender b n.date.val (f i)) (price : ∀ i, Price (q i) (f i))
    (x) (hx : x ∈ w.room.area) :
    Price ((∑ i, q i) + b.i 11)
      (KC.ofK (w.s.normer n) • w.atTV (WRow o n w.s w.t r e f) x - w.pennon e f x)
  joint {J R : Type} [Reps J R] [Tabular J] : w.ChestJoint (J := J) Y

end Wager

abbrev rubbing (b : Book) := b.f * b.page.v 222.2

/-- All wage receipts. -/
structure Mine (o : Office b) (n : Node b.page) : Prop where
  lifts (pair : n.kind = .pair) :
    LiftsOn (fun s : Session o.a => s.normer n) {s | s.Eligible o.g n}
  lifts_inv (pair : n.kind = .pair) :
    LiftsOn (fun s : Session o.a => (s.normer n)⁻¹) {s | s.Eligible o.g n}
  low (pair : n.kind = .pair) {s : Session o.a} (he : s.Eligible o.g n) :
    Low (rubbing b) (s.normer n)
  price (pair : n.kind = .pair) {s : Session o.a} (he : s.Eligible o.g n) :
    Price (-rubbing b) (s.normer n)
  chest (w : Wager o n) (he : w.s.Eligible o.g n) : ∃ Y, w.Success Y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
