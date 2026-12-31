module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Broker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Airfield
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wage.Mandate
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico

/-!
# Sea routes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Pair Illum Cuisine Anchor
open Windrose Windrose.Air

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [DG.Db.Law]
variable {q p : Pole g K} {b : Spark g} {a : Pilot q p}
variable {A : Air g K} {e : A.Spool}

local notation "M" => Plaque g.setup

abbrev outpost (w : Wage A.D A.gov) : A.Feed w.G := ⟨w.o,w.c⟩

/-- Era broker service (all pilots; activity is asked only on valid ones). -/
abbrev Brokers (A : Air g K) (b : Spark g) :=
  ∀ (q p : Pole g K) (a : Pilot q p), A.Broker b a M

abbrev charter (br : A.Broker b a M) (P : Profile A.gov) (r : A.Ration P.i M)
    (front : Fitment e (base b a).x P.i) (back : Fitment e (base b a).y P.i)
    (jx jy : A.Pad) : Cabin e M (base b a) where
  i := P.i
  front := front
  back := back
  lo := P.lo
  jx := jx
  jy := jy
  minDeal := (auction r (fun z _ _ => br.pay (base b a) z)
    front.mount front.star.lens (opens (c := P.lo) front.pin)
    back.mount back.star.lens (opens (c := P.lo) back.pin)).swap

/-- Open desk accepts the sensor's ration issue at the principal lot. -/
def Admits (br : A.Broker b a M) (f : Fieldbook e M) : Prop :=
  ∀ P r, br.Issued (base b a) P r →
    ∃ front back jx jy, f.booked (charter br P r front back jx jy)

/-- Missions accepted; blades chosen globally before the pilot. -/
def SeaRoute (b : Spark g) (B : Brokers A b) (y x : Wage A.D A.gov) : Prop :=
  ∃ s Ω, ∀ q p a, Pilot.Valid a b → a.Full y.G x.G →
    ∃ (e : A.Spool) (f : Fieldbook e M),
      f.Ready (outpost (A := A) y) (outpost (A := A) x) b a s Ω ∧ Admits (e := e) (B q p a) f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
