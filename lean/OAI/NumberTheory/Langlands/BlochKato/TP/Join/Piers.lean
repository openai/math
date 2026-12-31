module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin

/-!
# Pin coordinates in the actor poles
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

structure Piers (P : Type) [AddCommGroup P] [Lattice P] where
  mass : P →+ ℝ
  pin : Pin →+ P
  mono_mass : Monotone mass
  pin_inf (x y) : pin (x ⊓ y) = pin x ⊓ pin y
  mass_pin (x) : mass (pin x) = Pin.width x

namespace Piers

variable {P : Type} [AddCommGroup P] [Lattice P] (b : Piers P)

def size (x : P) := max (b.mass x) 0

theorem size_nonneg (x : P) : 0 ≤ b.size x := le_max_right ..

theorem mono_pin : Monotone b.pin :=
  fun _ _ h => inf_eq_left.mp (by rw [← b.pin_inf, inf_eq_left.mpr h])

end Piers
end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join

