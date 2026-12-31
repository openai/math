module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame

/-!
# Energy tests

Vocabulary for the solver variant of [V] C2–4.
In the multiplier method we operate in residual space: symmetric
matrix fields on punctured spacetime, echo-periodic (`k` octaves,
positive), with **total** Sobolev norms. For solving at level `s`:

* `F`: equation (may lose a derivative),
* `B`: test operator of order `2s`,
* `R`: regularizer of order `-2`.

See `Galerkin`, `SolveLinear` for solving principles (`c > 0`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev IX := Fin 4 × Fin 4

/-- Operator matrices (on the 16 raw components). -/
abbrev Staff := Matrix IX IX ℂ

/-- Euclidean pairing with density `|x|⁻⁴`. -/
def pair (k : ℕ) (f g : Met) : ℝ :=
  DSS.periodIntegral k fun x => ∑ i, ∑ j, f x i j * g x i j

/-- Residual space membership. -/
def Has (k : ℕ) (s : ℝ) (f : Met) : Prop :=
  f.Symm ∧ Gear.Has k s f

/-- Tests: membership to all orders. -/
def Test (k : ℕ) (f : Met) : Prop :=
  ∀ s : ℝ, Has k s f

abbrev Mn (k : ℕ) (s : ℝ) (f : Met) := Gear.norm k s f

/-- Coercivity of the equation in the pairing with `B`. -/
def Strong (k : ℕ) (s : ℝ) (B F : Met → Met) (c : ℝ) : Prop :=
  ∀ f : Met, Test k f → c * Mn k s f ^ 2 ≤ pair k (B f) (F f)

/-- For separating the range by tests: `pair k (B (R w)) w` controls
the level `s-1` norm squared. -/
def Sep (k : ℕ) (s : ℝ) (B R : Met → Met) (c : ℝ) : Prop :=
  ∀ w : Met, Test k w → c * Mn k (s - 1) w ^ 2 ≤ pair k (B (R w)) w

/-- Estimates on the regularizer. -/
def Reg (k : ℕ) (s : ℝ) (R : Met → Met) (C : ℝ) : Prop :=
  ∀ w : Met, Test k w → Test k (R w) ∧ Mn k (s + 1) (R w) ≤ C * Mn k (s - 1) w

/-- Enough continuity for Galerkin and for extending lower-level a priori estimates. -/
def FLip (k : ℕ) (m : ℝ) (F : Met → Met) : Prop :=
  (∀ f, Has k m f → Has k (m - 1) (F f)) ∧
  ∃ C : ℝ, ∀ f g, Has k m f → Has k m g →
    Mn k (m - 1) (F f - F g) ≤ C * Mn k m (f - g) ∧
    Mn k 0 (F f - F g) ≤ C * Mn k (m - 1) (f - g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
