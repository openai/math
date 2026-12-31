module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Enrollment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Outing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Downhill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Convoy

/-!
# Era Ride
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

set_option autoImplicit false
open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Mountain Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]
variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

open Iris Clearance Latitude
variable [TravelKit]
variable {D : Daylight S} {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H} {d : Dealer S}
  {e : Episode l a V} {g : Tune l a}
  {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ}

namespace Episode

variable {R₀ : Theme I} {U : UFrame I} {c : Crew B.N.op R₀}
  {b : U.Branch (stage V)} {σ : Shift c.years b (u.years e.width)}
  {β : TempoBand U} {A : R₀.Patch}

abbrev manifest (e : Episode l a V) (u : Hut s o l) (g : Tune l a)
    (r : e.Streets u) (k : e.Circuit u) :
    CampManifest (Worth.Mask S) (e.crew u r) k :=
  fun i => (e.list u g (k.m i)).bids g.w

namespace Enrollment

variable {p : Pack R₀ U} {z : Roll S c.years U p.m}
  (E : e.Enrollment D u g c σ β A p z)
include E

omit [TravelKit] in
lemma anchor : (g.player X Y).Anchor c.years U c.p p.m z :=
  ⟨E.ready,E.active⟩

variable (app : Applause D u sx d) (red : g.Red V e.T e.t X Y)
  (r : e.Streets u) (adj : σ.Adjusts c.streets r)
include app red adj

lemma convoy {k : e.Circuit u}
    (fits : k.Fits b β e.cap A (e.patch u) σ.cable p) :
    (g.player X Y).Convoy S σ (diagonal V) k
      (z.bids g.w) (e.manifest u g r k) (e.order D sx g r) := by
  have o := E.era.outing E.onAir fits
  have h := app.motor E.onAir red
  have anchor i :
      (g.player X Y).Anchor (u.years e.width) (stage V) (u.buttons e.width)
        (k.m i) (e.list u g (k.m i)) :=
    list_anchor E.whole (o.camp i)
  have low i j (t : 0 < j) :
      e.Low u g j (k.m i) (e.list u g (k.m i) j) :=
    Whole.low (E.whole j t) (o.camp i)
  have rise {i i'} (leg : Camp.Leg i i') (j) (t : 0 < j) :
      Tide.RiseCross (u.years e.width) g.pair.face (k.m i) (k.m i') (g.strait j).Wide
        (e.list u g (k.m i) j) (e.list u g (k.m i') j) :=
    (app.encore E.onAir t).step (o.step leg) (low i j t) (low i' j t)
  refine ⟨?_, ?_, ?_, app.downhill E.onAir red E.whole r o.fx.choir o.fy.choir⟩
  · have enter j (t : 0 < j) := E.enter j t _ (o.play ▸ o.camp .w) o.pair.air _ (low .w j t)
    exact h.emit c (e.crew u r) σ E.anchor (anchor .w) adj o.fx.air o.fy.air
      (enter 1 (by decide)).1 (fun j t => (enter j t).2)
  · intro i j leg
    exact h.incl _ (anchor i) (anchor j) (rise leg.leg) (o.fx.incl leg.leg) (o.fy.incl leg.leg)
  · intro i j leg
    exact h.back _ (anchor i) (anchor j) (rise leg.leg) (o.fx.fastLeg leg) (o.fy.fastLeg leg)

lemma parcel {k : e.Circuit u}
    (fits : k.Fits b β e.cap A (e.patch u) σ.cable p) :
    (g.player X Y).Afloat S c U p.m (z.bids g.w) (g.card.meter g.D) ∧
    (g.player X Y).Ride S (Voyage.parcel (d := e.crew u r) σ (diagonal V) k p.m)
      (z.bids g.w) (e.order D sx g r) :=
  (E.convoy app red r adj fits).parcel _ E.onAir.meter (app.afloat E.onAir red r)

lemma mail {k : e.Circuit u}
    (fits : k.Fits b β e.cap A (e.patch u) σ.cable p) (i) :
    (g.player X Y).Afloat S (e.crew u r) (stage V) (k.m i)
      (e.manifest u g r k i) (g.card.meter g.D) ∧
    (g.player X Y).Ride S (Voyage.mail (e.crew u r) (diagonal V) k i)
      (e.manifest u g r k i) (e.order D sx g r) :=
  (E.convoy app red r adj fits).mail i _ E.onAir.meter (app.afloat E.onAir red r)

lemma afloat (ok : p.Ok β A e.f) :
    (g.player X Y).Afloat S c U p.m (z.bids g.w) (g.card.meter g.D) := by
  obtain ⟨_,fits⟩ := E.era.route ok
  exact (E.parcel app red r adj fits).1

end Enrollment

lemma Enrollment.sendOff {p : Ridge R₀ U} {z : Roll S c.years U p.data}
    (E : e.Enrollment D u g c σ β A (p.pack e.f) z)
    (app : Applause D u sx d) (red : g.Red V e.T e.t X Y)
    (r : e.Streets u) (adj : σ.Adjusts c.streets r)
    (ok : (p.pack e.f).Ok β A e.f) :
    (g.player X Y).Afloat S c U p.data (z.bids g.w) (g.card.meter g.D) ∧
    (g.player X Y).Ride S
      (Voyage.sendOff (d := e.crew u r) σ (e.patch u) (diagonal V) e.f p (e.stop u))
      (z.bids g.w) (e.order D sx g r) := by
  obtain ⟨k,fits⟩ := E.era.route ok
  obtain ⟨af,ride⟩ := E.parcel app red r adj fits
  exact ⟨af, ride.congr
    (E.era.direct E.onAir r adj fits ⟨_,g.left.property⟩ Finset.subset_union_left)
    (E.era.direct E.onAir r adj fits ⟨_,g.right.property⟩ Finset.subset_union_right)⟩

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
