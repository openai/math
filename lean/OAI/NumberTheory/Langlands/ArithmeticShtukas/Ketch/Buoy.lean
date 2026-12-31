module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sleigh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Seasons
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock

/-!
# The chamber shared between two arrivals

The vertical path first enters a variable chamber (independent of the
donor).  Here we describe just what we need for such a chamber, for
the unary payout comparison.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}
variable {G : Hull g E}

abbrev Hull.Active (G : Hull g E) (p : Spark g) (i : G.gov.Pad U) :=
  G.gov.Works p p.face i

abbrev Hull.patch (G : Hull g E) (p : Spark g) : (G.script.theme I).Patch :=
  G.gov.workPatch p p.face

abbrev Hull.Front (G : Hull g E) (U : UFrame I) :=
  Deck E (G.script.theme I) U

abbrev Hull.venue (G : Hull g E) (x : G.Front U) (σ : Seal.Mode) (p : Spark g)
    (i : G.gov.Pad U) :=
  (x.reload i.data).venue σ p.face

structure Buoy (G : Hull g E) where
  actor : Costume E G.script
  view : Multiplier → actor.View

namespace Buoy

variable (B : Buoy G)

abbrev deck (v : Voyage U V) : G.Front V :=
  ⟨fun _ => B.actor, B.view ∘ v.d, fun _ => default⟩

abbrev stock : EraStock G.gov where
  year d := B.actor.year (B.view d)
  buttons d := B.actor.buttons (B.view d)

abbrev Fee (σ : Seal.Mode) :=
  Bonus (bareDepot L σ) B.stock

end Buoy

variable {B : Buoy G} {x : G.Front U} {v : Voyage U V}

abbrev Dock {G : Hull g E} (x : G.Front U) (B : Buoy G) (v : Voyage U V) :=
  Cruise x v.b (B.deck v)

namespace Dock

variable (d : Dock x B v)

abbrev Boards (p : Spark g) (i : G.gov.Pad U) (n : (G.script.theme J).Records) :=
  d.shift.Boarded (G.patch p) i n

abbrev east (σ : Seal.Mode) (p : Spark g) (i : G.gov.Pad U) (n : (G.script.theme J).Records) :=
  (bareDepot L σ).emit d.shift p.face i.data n

/-- Vertical charge in old coordinates. -/
abbrev tally (f : B.Fee σ) (p : Spark g) (i : G.gov.Pad U) (n : (G.script.theme J).Records) :
    (G.venue x σ p i).C.Obj → ℂ :=
  (d.east σ p i n).pull (f.read v.d v.ν p p.face (i.roll v.b n))

structure Touch (σ : Seal.Mode) (p : Spark g) (i : G.gov.Pad U)
    (n : (G.script.theme J).Records) : Prop where
  boards : d.Boards p i n
  active : G.Active p (i.roll v.b n)
  hoist : (d.helix.reload i.data n).Hoist σ p.face (d.east σ p i n)

end Dock

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
