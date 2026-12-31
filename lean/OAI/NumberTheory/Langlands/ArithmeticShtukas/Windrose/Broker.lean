module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Profile
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stipend
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Windrose ration broker

Horizontal arithmetic Era purchase method. Syntax to specify scope
of procurement for an airfield. No semantics here (besides
the obligation to pay the stipulated prices on each mask).

* Profiles: appointments at a specified era pad / lot.
* Broker sealed ration (positive kernel) at any of them.
* A Ward buyer (principal sensor) can present evidence of
  such a seal instead of taking the broker's choice.
* Regardless of origins, we allow registering any such valid issuance.
  The buyer will later access the Tune on the purchased ration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Cuisine

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K}

abbrev Profile.lo {L : Ac.{0}} [Tensor L] {R : RGov g K L} (P : Profile R) : ℚ :=
  P.pass.card.g + 1

namespace Air
variable [Serre.Available.{0}]
variable (A : Air g K)

abbrev Ration (i : A.Pad) (M : Type) := Recipe mainU ((A.f.years _).lamp i.data) M

structure Broker (b : Spark g) (a : Pilot q p) (M : Type) where
  pr : Regional.Price g K
  area : M → ℝ
  «seal» (w : Coord g) (P : Profile A.gov) (r : A.Ration P.i M) : Prop

namespace Broker

variable {A} {b : Spark g} {a : Pilot q p} {M : Type} (br : A.Broker b a M)

abbrev pay := stipend br.area b a

structure Issued (w : Coord g) (P : Profile A.gov) (r : A.Ration P.i M) : Prop
    extends P.Ready br.pr b a w where
  «seal» : br.seal w P r

def Stocked : Prop :=
  ∀ ⦃w P⦄, Profile.Ready P br.pr b a w → ∃ r, br.Issued w P r

end Broker
end Air

/-!
## Era clearance sextant

Layered authority for Era rations in the clearance regime (Fare).
The fare may be taken high enough to also use it for moving a preexisting
receipt. In a voyage the fare is fixed and valid at all campaigns visited.
-/
namespace Air

variable [Serre.Available.{0}]
variable (A : Air g K)

abbrev Logs := A.f.records MainIdx
abbrev Portion (m : A.Logs) (M : Type) := Recipe mainU ((A.f.years _).lamp m) M

variable {A} {b : Spark g} {a : Pilot q p} {M : Type} (br : A.Broker b a M)

namespace Broker

/-- A plain clearance appointment: campaign z with visible lot w. -/
structure Seat (t : Fare g) (w z : Coord g) (d : Deck mainU) (m : A.Logs) : Prop where
  land : lot b a w
  top : lot b a z
  le : w ≤ z
  price : t.OK a.v br.pr z
  under : d.Under z.xy.shape
  covers : d.Covers w.xy.shape
  tempo : ∀ i ∈ d, i.tempo = mainTempo
  ok : (A.gov.plainPatch a.v (z.xy.palette mainU)).OK d m

structure Sextant (br : A.Broker b a M) where
  Auth (t : Fare g) (w z : Coord g) (d : Deck mainU) (m : A.Logs) (r : A.Portion m M) : Prop

namespace Sextant

variable {br} (s : br.Sextant)

structure Allows (t : Fare g) (w z : Coord g) (d : Deck mainU) (m : A.Logs) (r : A.Portion m M) :
    Prop extends br.Seat t w z d m where
  auth : s.Auth t w z d m r

/-- Can get clearance authorizations. -/
structure Offers : Prop where
  supply ⦃t w z d m⦄ : br.Seat t w z d m → ∃ r, s.Allows t w z d m r
  bought ⦃t w P r⦄ : br.Issued w P r →
    Fare.OK t a.v br.pr w → P.pass.card.g ≤ t.card.g →
    s.Allows t w w {P.i.card} P.i.data r

end Sextant
end Broker
end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
