module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Preamble.Morning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Purchaser
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair

/-!
# Calendar reservations

Movement comparisons at the low apertures. Light unary recipes at
all valid poses; a twin recipe honoring its appointments at each
eligible site, for the generic hall independently of how to get there.
An accepted calendar should reserve all this as well as the palette
promotions (quotes).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply Emission Cuisine Tide

namespace Payload

variable {α : Preamble W}
  {K : Ac.{0}} [Tensor K] {S : Theme I} {x : Years K S}

structure LampsOn (d j) (x : Years K S) (m : S.Records) (p : Payload α U (x.lamp m)) : Prop where
  left {f} : (α.origin j).Valid f → ULit (α.strait d j).left m (p.x f)
  right {f} : (α.origin j).Valid f → ULit (α.strait d j).right m (p.y f)

structure Rises (d j) (x : Years K S) (m n : S.Records) (p : Payload α U (x.lamp m)) (q : Payload α U (x.lamp n)) : Prop where
  both : RiseCross x (α.pair d).face m n (α.strait d j).Wide p.k q.k
  left {f} : (α.origin j).Valid f →
    RiseCross x (α.pair d).fx m n (α.strait d j).left.Wide (p.x f) (q.x f)
  right {f} : (α.origin j).Valid f →
    RiseCross x (α.pair d).fy m n (α.strait d j).right.Wide (p.y f) (q.y f)


variable {T : Theme J} {y : Years K T}
variable {M : Type} {R : UFrame M} {N : M → Type} {Z : ∀ i, UFrame (N i)}

structure Flies (d j) {π : U.Branch V} (b : Calendar x π y) (m : S.Records) (n : T.Records)
    (p : Payload α U (x.lamp m)) (q : Payload α V (y.lamp n)) : Prop where
  both (h : (b.harbor (α.pair d).face m n).Plugged) :
    Cross h (α.strait d j).Wide p.k q.k
  left {f} : (α.origin j).Valid f → ∀ h : (b.harbor (α.pair d).fx m n).Plugged,
    Cross h (α.strait d j).left.Wide (p.x f) (q.x f)
  right {f} : (α.origin j).Valid f → ∀ h : (b.harbor (α.pair d).fy m n).Plugged,
    Cross h (α.strait d j).right.Wide (p.y f) (q.y f)

structure Samples (d j) (π : (R.bind Z).Reindex U)
    (x : Years K S) (m : S.Records)
    (p : Payload α U (x.lamp m))
    (q : ∀ i, Payload α (Z i) (rowLamp π x m i)) : Prop where
  both :
    SampleCross π x (α.pair d).face m
      (fun u us => (α.strait d j).Wide u ∧ ∀ᶠ i in R.f, (α.strait d j).Wide (us i))
      p.k (fun i => (q i).k)

  left {f} : (α.origin j).Valid f →
    SampleCross π x (α.pair d).fx m
      (fun u us => (α.strait d j).left.Wide u ∧ us = fun _ => u)
      (p.x f) (fun i => (q i).x f)
  right {f} : (α.origin j).Valid f →
    SampleCross π x (α.pair d).fy m
      (fun u us => (α.strait d j).right.Wide u ∧ us = fun _ => u)
      (p.y f) (fun i => (q i).y f)

end Payload


namespace Preamble
variable (α : Preamble W)

abbrev Voucher {X : WireSys W.bg.N}
    (P : Gig.Seat W.toPalace X U) (z : Gig.Mood W.toPallas (fun _ => X))
    (d j) :=
  Choreo.Claim (P.career (α.pair d).face) P.buttons g.dimensions
    (α.strait d j) (α.strait d j) (α.rate d j)
    (z.bill (α.flag d) α.b.colors j) (z.meeting (α.flag d) α.b.colors j)

lemma Lit.rise {N} {x : α.Glow I} {p q : α.RPack U} (h : α.Lit N x p) (up : α.RU)
    (i : α.Inc x p q) (f) : Rise U f p.m f q.m :=
  ⟨subset_rfl,rfl,(h.incl up i α.b.union_nonempty subset_rfl).aug.enlarges⟩

end Preamble

namespace Ephemeris
variable {α : Preamble W} (e : Ephemeris α)

structure Seeded : Prop where
  r {I : Type} {U : UFrame I} {N} {x : α.Glow I} {p : α.RPack U} {t} :
    α.Lit N x p → α.Cloud U x t → ∀ d j, 0 < j →
      α.Voucher (α.venue x p) (α.booking U x t).toMood d j (e.r d j x p).k
  hall {I : Type} {U : UFrame I} {b : Hop α U} {t} :
    b.OK → α.Cloud U b.x t → ∀ d j, 0 < j →
      α.Voucher α.hallVenue (α.invitation b t).toMood d j (e.hall d j).k


structure Addresses : Prop where
  r {I : Type} {U : UFrame I} {N} {x : α.Glow I} {p : α.RPack U} :
    α.Lit N x p → ∀ d j, 0 < j →
      Payload.LampsOn d j (W.Rgov.years _) p.m (e.r d j x p)
  hall :
    α.Sunny → ∀ d j, 0 < j →
      Payload.LampsOn d j (α.G.years _) α.hall.data (e.hall d j)

structure Traffic : Prop where
  rise {I : Type} {U : UFrame I} {N} {x : α.Glow I} {p p' : α.RPack U} :
    α.Lit N x p → α.Lit N x p' → α.Inc x p p' → ∀ d j, 0 < j →
      Payload.Rises d j (W.Rgov.years _) p.m p'.m (e.r d j x p) (e.r d j x p')

  fly {I : Type} {U : UFrame I} {b : Hop α U} :
    b.OK → ∀ d j, 0 < j →
      Payload.Flies d j b.shift.calendar α.hall.data b.pad.data
        (e.hall d j) (e.atSeat d j b.x b.pad)
  sample {I J : Type} {U : UFrame I} {V : UFrame J} {s : Sweep α U V} {N} :
    s.OK N → ∀ d j, 0 < j →
      Payload.Samples d j (reel U V) (W.Rgov.years _) s.p.m
        (e.r d j s.x s.p) (fun i => e.r d j (s.y i) (s.row i))


structure Accepted (L : Daylight g.setup) : Prop where
  rooted : α.Rooted L
  quoted : e.Quoted
  clear : e.Clear
  seeded : e.Seeded
  addresses : e.Addresses
  traffic : e.Traffic

end Ephemeris
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
