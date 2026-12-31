module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flyer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Launch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sonata

/-!
# End Flights
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open LatticeModifications LatticeModifications.Place Lander

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [RoundKit]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)

theorem flights (v : t.Valid) (u : m.Polished) (rent : m.toPodium.Rent)
    (loom : (m.window u.back).General) :
    t.Flights v u :=
  fun _ _ _ _ => t.launch v u _ _ _ _ (v.warm.separable _) rent loom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

