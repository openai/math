module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tuning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Transmit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Casting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.AirPlug

/-!
# Radio reception at a pose

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Anchor Emission UV Cuisine Tide PIT Telemetry

set_option backward.isDefEq.lazyProjDelta false

open Lite

variable {α : Preamble W} {n : ℕ}

abbrev pickbay (α : Preamble W) := (α.strait false 1).left

omit [VelocityKit] [Reamp] in
lemma pickbay_sound (α : Preamble W) : (pickbay α).Sound :=
  let h := α.strait_sound false one_pos
  ⟨h.left,h.good.left,h.nonneg⟩

abbrev utter (e : Ephemeris α) (v : α.Pose)
    (x : α.Glow I) (p : α.RPack U) :=
  (e.r false 1 x p).x v

abbrev initialUtter (e : Ephemeris α) (v : α.Pose) :=
  (e.hall false 1).x v

/-- Unary availability and paths of a single pose. -/
structure Paths (e : Ephemeris α) (v : α.Pose) : Prop where
  up : α.RU
  seat {I : Type} {U : UFrame I} {n} {x : α.Glow I} {p : α.RPack U} :
    α.Lit n x p →
      Primed U (W.Rgov.coupon I) g.dimensions α.b.face p.m ∧
      ULit (pickbay α) p.m (utter e v x p)
  hall :
    α.Sunny →
      Primed mainU (α.G.coupon _) g.dimensions α.b.face α.hall.data ∧
      ULit (pickbay α) α.hall.data (initialUtter e v)
  inc {I : Type} {U : UFrame I} {n} {x : α.Glow I} {p p' : α.RPack U} :
    α.Lit n x p → α.Lit n x p' → α.Inc x p p' →
      RiseCross (W.Rgov.years I) α.b.face p.m p'.m (pickbay α).Wide
        (utter e v x p) (utter e v x p')
  hop {I : Type} {U : UFrame I} {b : Hop α U} :
    b.OK → ∀ h : (b.shift.projector α.b.face α.hall.data b.pad.data).Plugged,
      Cross h (pickbay α).Wide (initialUtter e v)
        (utter e v b.x (α.seat b.pad))
  sweep {I J : Type} {U : UFrame I} {V : UFrame J} {s : Sweep α U V} {n} :
    s.OK n →
      SampleCross (reel U V) (W.Rgov.years _) α.b.face s.p.m
        (fun w ws => (pickbay α).Wide w ∧ ws = fun _ => w)
        (utter e v s.x s.p) (fun i => utter e v (s.y i) (s.row i))

/-- One-pose dish at an arbitrary deck. -/
abbrev recordAt (e : Ephemeris α) (v : α.Pose)
    (x : α.Glow I) (p : α.RPack U) :
    Lite.Dish Unit (W.Rgov.years I) U .direct α.b.face p.m :=
  (dish _ _ (e.r false 1 x p)).select (fun _ => v)

namespace Paths

variable {e : Ephemeris α} {v : α.Pose} (s : Paths e v)
variable {x : α.Glow I} {p : α.RPack U}
variable [Bear.TransmitLaw]
include s

lemma broadcasts (h : α.Lit n x p) :
    Bear.Broadcasting (W.Rgov.coupon I) g.dimensions .direct
      (pickbay α) p.m (utter e v x p) :=
  Bear.TransmitLaw.broadcasts trivial (s.seat h).1
    (pickbay_sound α) (s.seat h).2

lemma tap {b : Hop α U} (ok : b.OK) :
    Lite.Air (e.radio.atOne v).here
      ((e.radio.atOne v).listen b.x b.pad) b.shift := by
  have listening := s.seat (ok.bright 0)
  have here := s.hall ok.sunny
  have bc : Bear.Broadcasting _ _ .direct (pickbay α) α.hall.data (initialUtter e v) :=
    Bear.TransmitLaw.broadcasts trivial here.1 (pickbay_sound α) here.2
  have air := ok.leg.air α.b.nonempty α.b.sub_union
  exact fun peg _ => bc.air air listening.1 listening.2 (s.hop ok (Gig.air_plug air)) peg

lemma samples {q : Sweep α U V} (ok : q.OK n) :
    Lite.Sample (reel U V) (recordAt e v q.x q.p)
      (fun i => recordAt e v (q.y i) (q.row i)) := by
  intro peg _
  obtain ⟨B,w,h,k⟩ :=
    (s.broadcasts ok.lit).sample
      (ok.choir s.up α.b.nonempty α.b.sub_union)
      (ok.rows.mono fun _ => s.seat) (s.sweep ok) peg
  exact ⟨B,w,h,k.mono fun _ a _ => a⟩

lemma receiver [BareLaw] [Theme.GrowLaw] :
    Receiver (e.radio.atOne v) n := by
  constructor
  · intro I U x i h a _
    exact (s.broadcasts (lit_heard h)).chant a
  · intro I U x l
    refine l.joint s.up (e.radio.atOne v) ?_
    intro d m g
    let p : α.RPack U := ⟨d,m⟩
    refine ⟨recordAt e v x p, fun i h mem agree ride peg _ => ?_⟩
    have lt := lit_gallery (p := p) l g
    exact (s.broadcasts (lit_heard h)).incl ride (s.seat lt).1 (s.seat lt).2
      (s.inc (lit_heard h) lt (inc_gallery lt h mem agree)) peg
  · intro I J U V x y i t f
    exact s.samples (n := n) (q := scan x i y t) (scan_ok f)
  · intro I U x i f h _ j
    exact s.tap (b := ⟨x,f,h,i⟩) j

end Paths
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
