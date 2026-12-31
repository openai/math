module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boathouse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.BoatyardClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stowing

/-! Annual trade: Twin specialization. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
open LatticeModifications Place Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

lemma trades (r : t.Twin s x) (w : Height) : r.fleet.Trades w :=
  r.fleet.trades w (r.stowage w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
