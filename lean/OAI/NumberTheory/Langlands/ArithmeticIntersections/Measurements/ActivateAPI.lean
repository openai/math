module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI

/-!
# Residue activation (measurements:W:activation)

Formulated for alphabets equipped with a side symbol. Fiber cardinalities
upper-bounded by M suffice here; pricing (`Game`) will use exact sizes via
an alphabet equivalence. `Window.activate` applies to any window state (so
in particular one scene via the constant window).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

class Activation [semiOutParam VerticalSystem] : Prop where
  activate {p : ℕ} [Fact p.Prime] {N L X C : Type}
    [Nontrivial N] [Finite X] [Finite C] [Finite L] [Nonempty L]
    (w : Window p N)
    {s : w.State L} {t} {x : L → X} (hx : w.Held s (0,t) x)
    {a : Apt N} {v : Plane} (side : X → C)
    (hc : w.Held s (a.atTime t v) (side ∘ x))
    {M : ℕ} (hM : 1 < M) (hcard : ∀ c, Nat.card {i // side i = c} ≤ M)
    {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
    (y : X → unitBall (Cp p))
    (hsep : ∀ i j, side i = side j → i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u r (M*r) → ENNReal.ofReal ⟪v,q⟫ ≤
      (w.spectrum s).profile a t x (Reading.physical y) q) :
    w.Held s (a.atTime t v) x

namespace Window
export Activation (activate)
end Window
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
