module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Route

/-!
# Caps with a passive pole allowance
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

open ED Cap

variable {R : Type} [CommRing R] [Algebra K0 R]
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U}
variable [Quartic] [Package] {M : ℕ}

/-- A cap on the difference between an actor and a pulse's label.

* `d`: baseline.
* `L`: extra pole on the passive axis. We allow both a homogeneous
  budget increase by `L` and a fixed fee of `f` times `L`.
* `a`: active auxiliary pole; its price doesn't matter.
* `T`: the base shape. Absolute depth loss `f`.
-/
def Discount (T : Shape B ℝ) (d L a : U) (f : ℝ)
    (x : Pulse B (J M)) (c : Line B.Trunc) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∃ ℓ, Color.of B.quiet ℓ = x ∧
    Under (T.route (d + L + t • a) (f • L + t • a) f) (c - J.tor M _ ℓ)

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
