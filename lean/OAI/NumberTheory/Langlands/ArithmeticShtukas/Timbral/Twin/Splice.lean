module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.LatticeModifications.EmberDrape
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares.Load

/-! Changing which syntax displays a price cut. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Display Yard Flares

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height) (k : PIT.Grade)

abbrev chassis := spool m x.2 ((g.costumer.ambient r.T).v k)

lemma priceD_eq (p) :
    r.priceD w k p = wash x.2 w t r.valid x.1.a r.z (r.chassis k)
      (r.JD.drape w k p) :=
  congrArg (r.markD w k) (r.fleet.CD.cameo_pull _ k p)

lemma priceA_eq (p) :
    r.priceA w k p = load m x.2 w (r.chassis k)
      (fun i => (r.JA i).drape w k (p i)) :=
  congrArg (r.markA w k)
        (funext fun i => (r.fleet.CA i).cameo_pull _ k (p i))

end Twin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
