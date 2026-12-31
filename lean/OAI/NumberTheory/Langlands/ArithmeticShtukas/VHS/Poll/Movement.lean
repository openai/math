module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample

/-!
# Station movements in an era

The plot attests station scope (and, where appropriate, movement
eligibility). For lens movements use literal repetition — then the
new station deck can itself be produced by playback.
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


def Rising : Prop :=
  ∀ {d : Deck U} {m e n}, Rise b G d m e n → ∀ ι {a}, 0 < a →
    Tide.RiseCross x (xy b ι).face m n (strait b ι t a).Wide
      (P.recipe m ι a) (P.recipe n ι a)

/-- Crossing through a qualifying maneuver (calendar of year stocks).
Separate laws for the era provide actual air/resource movement; thus
stated here for any plugging proof. -/
def Rolls {r : U.Branch V} (k : Shift x r y) : Prop :=
  ∀ {d : Deck U} {m}, Here b G d m → ∀ ι {a}, 0 < a →
    let n : (G.script.theme J).Records := fun j => m (r.base j)
    ∀ h : (k.calendar.harbor (xy b ι).face m n).Plugged,
    Tide.Cross h (strait b ι t a).Wide (P.recipe m ι a) (Q.recipe n ι a)


open Filter

variable {N : J → Type} {W : ∀ j, UFrame (N j)}

/-- Sampling flat versus rows. Use synchronized decks; here asking
for samples whose row stations are in scope everywhere. -/
def Splits (π : (V.bind W).Reindex U)
    (Q : ∀ j, Poll G (W j) (Tide.rowYears π x j)) : Prop :=
  ∀ {d : Deck U} {m}, Here b G d m →
    V.CI → Function.Bijective π →
    (∀ j, ∃ e : Deck (W j), d.Sync (Tide.slice π j) e ∧
      Here b G e (fun k => m (Tide.slice π j k))) →
    ∀ ι {a}, 0 < a →
      let wide := (strait b ι t a).Wide
      Tide.SampleCross π x (xy b ι).face m (fun q qs => wide q ∧ ∀ᶠ j in V.f, wide (qs j))
        (P.recipe m ι a) (fun j => (Q j).recipe (fun k => m (Tide.slice π j k)) ι a)

end Poll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
