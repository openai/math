module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Listener
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level

/-!
# Royalties and encore

Ground earned receipts, at each probe satisfying the low chamber
requirement. We also sample ground years together with the canonical
take of an episode: starting with any Low at this take, match year
earnings at low. This file states what the encore gives; note it's
not asking for renewal credentials of `Active` on ground.

The song sheets on the years are *definitionally* Persona Quest
recipes whenever the required Ground proofs are in hand (the total
row family below just extends these sheets by an arbitrary fallback).
For users of Appoint, Cache and mountain payroll.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]

variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

namespace Episode

variable (e : Episode l a V) (u : Hut s o l) (i : J)

abbrev bill := (e.pad u.rush i).data
abbrev headliner := (e.canon u.rush).data

abbrev Sheet := u.Rolls frame (fun _ => e.W i) (e.bill u i)
abbrev AlbumRoll := u.Rolls (stage V) e.width (e.headliner u)

variable (g : Tune l a) (j : ℚ)

abbrev artist :=
  u.career frame (fun _ => e.W i) (e.bill u i) g.pair

abbrev Singing :=
  (e.artist u i g).Shows (fun _ => e.T i) (g.dial j).b
    (u.film frame (fun _ => e.W i) (e.bill u i) g.pair)
    (g.high j).Wide ((g.dial j).price (e.T i))

/-- Era endorsement through Ground (we refrain from asserting Ground
renewal or asynchronous switching). -/
structure Royalty (r : e.Sheet u i) : Prop where
  ready : Ready frame (u.buttons (fun _ => e.W i)) (fun _ => S.clock.totalDim) g.pair (e.bill u i)
  good : Recipe.Good ((e.bill u i).station frame g.pair.face) r (g.strait j).Wide
    (fun q => Almanac.budget ((g.dial j).price (e.T i) q))
  live : Live ((e.bill u i).station frame g.pair.face) r (g.strait j).Wide
  shows : e.Singing u i g j (ink (e.artist u i g) r)

variable {e u i g j} {D : Daylight S} {x : Tape u.plate v}

namespace Ground

variable (b : e.Ground D g i) (sx : x.Slot H) (j : ℚ)

/-- The actual score to use on Ground. -/
abbrev sheet : e.Sheet u i :=
  Quest.recipe (b.persona sx).cab (b.persona sx).curtain j

abbrev Shines :=
  Quest.Shines (b.persona sx).cab (b.persona sx).curtain j

structure Paid : Prop where
  playing : (b.persona sx).Playing
  shines : b.Shines sx j
  pay : e.Royalty u i g j (b.sheet sx j)

end Ground

end Episode
namespace Episode

variable {u : Hut s o l} {x : Tape u.plate v}

open Classical in
def book (e : Episode l a V) (D : Daylight S) (sx : x.Slot H) (g : Tune l a) (j : ℚ) (i : J) :
    e.Sheet u i :=
  if b : e.Ground D g i then b.sheet sx j else ⟨fun _ _ _ => ⊥⟩

variable {e : Episode l a V} {D : Daylight S} {g : Tune l a} {i : J}
omit [VelocityKit] in
lemma Ground.book (b : e.Ground D g i) (sx : x.Slot H) (j : ℚ) :
    e.book D sx g j i = b.sheet sx j := dite_eq_left b

/-- The reindex reads the rows among all stations. -/
abbrev diagonal (V : UFrame J) :
    (V.bind (fun _ => frame)).Reindex (stage V) :=
  .id _

abbrev Duet (e : Episode l a V) (u : Hut s o l) (g : Tune l a) (σ : Strait g.pair)
    (r : e.AlbumRoll u) (r' : ∀ i, e.Sheet u i) :=
  SampleCross (diagonal V) (u.years e.width) g.pair.face (e.headliner u)
    (Both V σ.Wide) r r'

structure Reunion (e : Episode l a V) (D : Daylight S) (sx : x.Slot H)
    (g : Tune l a) (j : ℚ) : Prop extends e.Troupe u g j where
  paid (i : J) (b : e.Ground D g i) : b.Paid sx j
  singsHigh {r} : e.High u g j (e.headliner u) r →
    e.Duet u g (g.high j) r (e.book D sx g j)
  sings {r} : e.Low u g j (e.headliner u) r →
    e.Duet u g (g.strait j) r (e.book D sx g j)

end Episode

/-- Actual service with Era years. -/
def Encore (D : Daylight S) (u : Hut s o l) {x : Tape u.plate v} (sx : x.Slot H) : Prop :=
  ∀ {a J} {V : UFrame J} {e : Episode l a V} {g j},
    e.OnAir D g → 0 < j → e.Reunion D sx g j

variable {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H} {D : Daylight S}
  {e : Episode l a V} {g : Tune l a} {j : ℚ}

lemma Encore.scala (h : Encore D u sx) : Scala D u := fun w pos => (h w pos).toTroupe

lemma Episode.Reunion.royalty (w : e.OnAir D g) (h : e.Reunion D sx g j) :
    ∀ᶠ i in V.f, e.Royalty u i g j (e.book D sx g j i) := by
  filter_upwards [w.ground] with i b
  rw [b.book]
  exact (h.paid i b).pay

lemma Episode.Whole.sings (h : e.Whole u g j) (p : e.Reunion D sx g j) :
    e.Duet u g (g.strait j)
      (e.low u g j (e.headliner u)) (e.book D sx g j) :=
  p.sings (h.low p.canon)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
