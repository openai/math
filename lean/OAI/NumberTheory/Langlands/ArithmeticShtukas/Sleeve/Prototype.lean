module

public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom

/-!
# Prototyping a cell

We really attach the cohomology of the residual evaluation, which
can vary with residual and mesh index. To set budgets and certify
readings we proxy it by a fixed window each index (decided with
the mechanism of this step).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory Filter

variable {C D : TriCat.{0}}

def MassBounded (P : Price C) (y : C → ℝ) : Prop :=
  ∃ M : ℝ, ∀ v, |y v| ≤ M * P.mass v

def SendsNarrow (Q : Price C) (P : Price D) (L : C ⥤ D) (a : ℝ) : Prop :=
  ∀ ⦃v⦄, Q.Icc 0 0 v → P.Icc (-a) a (L.obj v)

/-- A single rate on phase-zero objects. -/
def SingleRate (Q : Price C) : Prop :=
  ∀ z : C → ℝ, IsCharge z → (∀ v, Q.Icc 0 0 v → 0 ≤ z v) →
    ∃ r : ℝ, ∀ v, Q.Icc 0 0 v → z v = r * Q.mass v

/-- `v` fits in prototype `u` both ways (as quotient and as subobject). -/
structure Wraps (Q : Price C) (u v : C) : Prop where
  pure : Q.Icc 0 0 v
  quotient : ∃ k, Q.Icc 0 0 k ∧ C.ext k u v
  subobject : ∃ h, Q.Icc 0 0 h ∧ C.ext v u h

/-- A prototype per mesh index. Eventually its mass is a strictly
positive fixed multiple of mesh depth; any wrapped coefficient
therefore also meets the corresponding upper bound. Calibration will
let us force exact readings on all pure coefficients from sufficiently
good asymptotics at these prototypes. -/
structure Prototype (m : Mesh) (Q : Price C) (N : ℕ → C) : Prop where
  pure (j : ℕ) : Q.Icc 0 0 (N j)
  rate : ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in m.along, Q.mass (N j) = B * (m.d j : ℝ)
  calibrate : SingleRate Q
