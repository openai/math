module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Wager
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Night
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission

/-!
# The pilot samples used in local calculations

These are receipts **before** evaluating the slots. For each transaction to
be tried on a slot, ask that the nominal samples are furnished with equations
and feedback at specific labels (one per leaf), as well as stage-specific
input rules for support, payment, and regularity in auxiliary parameters.
This is the part of the receipts that concerns the grading of the samples and
their eligibility for engine operations; not yet estimates in pen coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora Trade Band
open scoped Matrix ZoomCalc.Tablet Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book}

section
variable {m : Menu} {σ : Type}

/-- One label throughout. -/
structure Pure (w : σ → Label m) (I : Finset σ) (f : Packet m) : Prop where
  symm : f.FSymm
  size : ∃ q, Price q f
  label {d l} : CartInt l → f.seats d l ≠ 0 → l = ∑ i ∈ I, w i

variable [Finite σ] (o : Office b)
variable (s : Show o.toJar) (p : Sample b.page σ) (w : σ → Label b.page)

/-- Common coefficient rules. -/
structure Nugget : Prop where
  glass : Butterfly.Glass o.oracle.Λ (o.oracle.venue, 0) (fun i => (0, p.seed i)) (p.grit o.rig)
  dc : (p.grit o.rig ∅).y = 0
  cart (i) : CartInt (w i)
  met {I} (hne : I.Nonempty) : Pure w I (p.grit o.rig I).y
  den {I} (hne : I.Nonempty) : Pure w I (p.grit o.rig I).F
  fee (I : Finset σ) (v) (hne : I.Nonempty)
    (seed : (∃ i, I = {i} ∧ v = p.seed i) ∨ (2 ≤ I.card ∧ v = 0)) :
    (o.house s .warm).Feedback (o.rig.furnace p.t) v (p.grit o.rig I).y (p.grit o.rig I).F

/-- Also recognize one coefficient as computed with a raw input
(typically instead of a retained wave packet). -/
structure Release (t : Ret) (i : σ) (v : Packet b.page) : Prop where
  fee : (o.house s .warm).Feedback (o.rig.furnace t) v
    (p.grit o.rig {i}).y (p.grit o.rig {i}).F

structure Gem (e : Age) (w : σ → Label b.page) (ζ : σ → K)
    (I : Finset σ) (f : Packet b.page) : Prop where
  cabin : Cabin o e f
  sing (d t) :
    f.seats (north d t) (∑ i ∈ I, w i) =
      KC.phase ((∑ i ∈ I, ζ i) * t) • f.seats d (∑ i ∈ I, w i)

structure Gemmed (e : Age) (p : Sample b.page σ) (w : σ → Label b.page)
    (ζ : σ → K) : Prop extends Nugget o (e.showing o.toJar) p w where
  cabY {I} (hne : I.Nonempty) : Gem o e w ζ I (p.grit o.rig I).y
  cabF {I} (hne : I.Nonempty) : Gem o e w ζ I (p.grit o.rig I).F
  full (I) (many : 2 ≤ I.card) : (∑ i ∈ I, w i) = 0 → (p.grit o.rig I).y = 0

end

variable {o : Office b}

/-! ## Star -/

namespace Moon
variable (m : Moon o)

abbrev showtime := m.e.showing o.toJar
abbrev tap := m.F.focus m.c m.ask m.x

structure Oar : Prop where
  nugget : Nugget o m.showtime m.sample (fun i => (m.key i).word)
  full : (m.sample.grit o.rig Finset.univ).y = 0
  contract (i) : m.showtime.Contract (m.tap i)
  release (i) : Release o m.showtime m.sample (.mac (some m.e.j)) i (o.seed (m.tap i))
  price : Price (-b.i 3) m.x

end Moon

/-! ## Transition -/

namespace Sun
variable (s : Sun o)
abbrev showtime := spa o.toJar Pre.age s.t (s.T / s.k)
abbrev tap := s.F.focus s.c s.ask s.x
abbrev sample := s.tap.sunPack o
abbrev line (I) := ∑ i ∈ I, (s.key i).word

structure Oar (valid : Show o.toJar → Prop) : Prop where
  nugget : Nugget o s.showtime s.sample (fun i => (s.key i).word)
  contract (i) : s.showtime.Contract (s.tap i)
  price : Price (-b.i 3) s.x
  range : o.g.Range b.f (s.t.spoke s.k s.T s.z)
  legal : valid s.showtime
  wafer (I) (hne : I.Nonempty) (proper : I ≠ Finset.univ) (d) :
    Packet.seats (s.sample.grit o.rig I).y d (s.line I) ≠ 0 →
      ∀ i ∈ I, (Pre.age.showing o.toJar).Speaks d (s.key i)
  full (d) : Packet.seats s.chip.y d (s.line Finset.univ) ≠ 0 →
    ∃ θ, ∀ i, (Pre.age.showing o.toJar).Speaks (d.1, θ, d.2.2) (s.key i)

end Sun

/-! ## Wage -/

namespace Wager
variable {n : Node b.page} (w : Wager o n)
abbrev day := w.pod.age
abbrev showtime := w.day.showing o.toJar
abbrev spoke := key n w.s w.t
abbrev stamp (i) := (w.spoke i).word
abbrev hz (i) := o.a.coin w.s.cell (n.ray i) (w.spoke i).x
abbrev tap (i : Leg n.kind) (f : Spark) : Kick o.a := Pi.single (w.spoke i) f
abbrev pairPack := kPack o n w.s w.t
abbrev edgePack := wPack o n w.s w.t

/-- Sample liftability in auxiliary parameters, both samples. -/
structure Tiller {J R : Type} [Reps J R] [Tabular J] : Prop where
  pair (i) {d : J → IOU} {f : J → Spark}
    (gd : ∀ j, w.pod.Ready (d j)) (pd : ∃ q, Price q d) (ld : Lifts (Function.uncurry d))
    (gf : ∀ j, Tender b n.date.val (f j)) (pf : ∃ q, Price q f) (lf : Lifts (Function.uncurry f))
    (I : Finset Bool) (hne : I.Nonempty) :
    LiftsPacket (fun j => ((w.pairPack i (d j) (f j)).grit o.rig I).y) ∧
    LiftsPacket (fun j => ((w.pairPack i (d j) (f j)).grit o.rig I).F)
  edge (e) {f : J → Part → Spark}
    (good : ∀ j i, Tender b n.date.val (f j i))
    (price : ∃ q, Price q f) (lift : ∀ i, Lifts (fun z : J × KV 4 => f z.1 i z.2))
    (I : Finset Part) (hne : I.Nonempty) :
    LiftsPacket (fun j => ((w.edgePack e (f j)).grit o.rig I).y) ∧
    LiftsPacket (fun j => ((w.edgePack e (f j)).grit o.rig I).F)

structure Reciprocal (i : Leg n.kind) (d : IOU) (f : Spark) : Prop where
  gemmed : Gemmed o w.day (w.pairPack i d f)
    (fun p => bif p then -w.stamp i else w.stamp i)
    (fun p => bif p then w.s.cash * b.mz - w.hz i else w.hz i)
  release :
    Release o w.showtime (w.pairPack i d f) (.mac (some n.date.val)) false (o.seed (w.tap i f))

structure Fan (e : Edge n.kind) (f : Part → Spark) : Prop where
  gemmed : Gemmed o w.day (w.edgePack e f) (w.stamp ∘ dims.hit e) (w.hz ∘ dims.hit e)
  release (i) :
    Release o w.showtime (w.edgePack e f) (.mac (some n.date.val))
      i (o.seed (w.tap (dims.hit e i) (f i)))

structure Oar : Prop where
  pair (i) {d f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f) :
    w.Reciprocal i d f
  edge (e) {f} (hf : ∀ i, Tender b n.date.val (f i)) :
    w.Fan e f
  tiller {J R : Type} [Reps J R] [Tabular J] : w.Tiller (J := J)

end Wager

structure Grain (o : Office b) (valid : Show o.toJar → Prop) : Prop where
  moon (m : Moon o) (h : m.Right) : m.Oar
  sun (s : Sun o) (h : s.Right) : s.Oar valid
  wage {n} (w : Wager o n) (h : Admitted o.toJar n w.s) : w.Oar

/-! ## Singletons agree for different samples -/

omit [Place.Socket] in
theorem mold_one {m : Menu} {σ τ : Type} [Finite σ] [Finite τ]
    (r : Rig (Fin (G.dim m))) (t : Ret) (u : Packet m)
    {v : σ → Packet m} {w : τ → Packet m} {i j} (he : v i = w j) :
    mold r t u v {i} = mold r t u w {j} := by
  simp only [mold, Furnace.response, Butterfly.variation_singleton, he]

namespace Wager
variable {n : Node b.page} (w : Wager o n)

theorem up (i d f) :
    (w.pairPack i d f).grit o.rig {false} = (w.pairPack i 0 f).grit o.rig {false} := by
  apply mold_one
  exact Eq.trans (b := play o 0 n w.s w.t i f) rfl rfl

theorem down (i d f) :
    (w.pairPack i d f).grit o.rig {true} = (w.pairPack i d 0).grit o.rig {true} := by
  apply mold_one
  exact Eq.trans (b := lay o n w.s w.t i d) rfl rfl

theorem payback (i d f) :
    ((w.pairPack i d f).grit o.rig {true}).F = force o.rig 0 (lay o n w.s w.t i d) := by
  unfold force jet
  rw [show (Finset.univ : Finset Unit) = {()} from rfl]
  apply congrArg
  apply mold_one; rfl

theorem clone (e f i) :
    (w.edgePack e f).grit o.rig {i} = (w.pairPack (dims.hit e i) 0 (f i)).grit o.rig {false} := by
  apply mold_one; rfl

end Wager

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
