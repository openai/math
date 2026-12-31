module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Active station claim

Low authorization out to the KH layer of the Vertical Era,
complementing the transitions of Movement. In particular we ask for
**every** station of every sanctioned era to receive its predicted
contact fees, allowing operator motion without solving any extra
billing problems in the year frames.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}

open Emission

variable {L : Ac.{0}} [Tensor L]
  {G : GGov g L}
  {I J : Type} {U : UFrame I} {V : UFrame J}


open Cuisine

namespace Poll

variable [Serre.Available.{0}]
variable {x : Years L (G.script.theme I)} {y : Years L (G.script.theme J)}
variable (P : Poll G U x) (Q : Poll G V y)
variable (b : Spark g) (t : TariffCard)


structure Current (p : x.Buttons) : Prop where
  ready {d : Deck U} {m} :
    Here b G d m → ∀ ι, Tide.Ready U p (sequence g) (xy b ι) m
  active {d : Deck U} {m} :
    Here b G d m → ∀ ι {a}, 0 < a →
      Tide.Active (strait b ι t a) m (P.recipe m ι a)
  price {d : Deck U} {m} :
    Here b G d m → ∀ ι {a}, 0 < a →
      (P.recipe m ι a).Good (m.station U (xy b ι).face)
        (strait b ι t a).Wide (fee b ι a)

end Poll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
