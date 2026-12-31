module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Merchant
public import OAI.NumberTheory.Langlands.LatticeModifications.Refrain

/-!
# Earned cabinets sing the refrain
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open Filter LatticeModifications Custodian
open scoped Ac _root_.Topology
open PIT Supply Emission Lander Teller Wall Cabinet

-- composite definitional equalities of the repetition
set_option backward.isDefEq.lazyProjDelta false

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I J : Type} {U : UFrame I} {V : UFrame J} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    {σ : Type} {O : Pillar.Orchard σ} {f : Face}

abbrev reprise (r : Run g.costumer T) (ρ : J → I) : Run g.costumer (T.pull ρ) where
  actor j := r.actor (ρ j)
  win j := r.win (ρ j)
  d j := r.d (ρ j)
  e j := r.e (ρ j)

abbrev replies (c : Cabinet r O) (ρ : J → I) : Cabinet (reprise r ρ) O :=
  fun j => c (ρ j)
end

class EncoreLaw : Prop where
  encore {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} {g : Foundry B S}
      {I J : Type} {U : UFrame I} {V : UFrame J} {T : Theme I}
      {r : Run g.costumer T} {m : T.Records}
      {σ : Type} {O : Pillar.Orchard σ} {f : Face}
      {R : Roster} {H : Wall.Shape R} {Q : Counter H f}
      {q : YearPeriod r m U f O} {p : O.Prices Q} {c : Cabinet r O}
      {s : Radiation r m}
      (ρ : V.Reindex U)
      {q' : YearPeriod (reprise r ρ) (copybook m ρ) V f O}
      {s' : Radiation (reprise r ρ) (copybook m ρ)} :
    Earned c q → Earned (replies c ρ) q' → Operating q → Operating q' →
    (cashier q p s).Opened → (cashier q' p s').Opened →
      Deposit.Refrain ρ (cashier q p s).deposit (cashier q' p s').deposit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
