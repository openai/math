module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase

/-!
# Time-oriented Lorentzian linear algebra
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d n : ℕ}

/-- A symmetric form of signature (-,+,...,+): negative on some vector and
positive definite on the orthogonal complement to that vector. -/
structure IsLorentz (g : Mat d) : Prop where
  symm : g.Symm
  exists_pos : ∃ u, g.bil u u < 0 ∧ ∀ v ≠ 0, g.bil u v = 0 → 0 < g.bil v v

/-- Lorentzian with time-orientation specified by a timelike covector `τ`.
It is **positive** on future causal vectors (excluding zero); i.e.
the metric-dual vector points to the past. -/
structure Oriented (g : Mat d) (τ : X d) : Prop where
  lorentz : IsLorentz g
  neg : g.inv.bil τ τ < 0

/-- The closed future cone, **including zero**. -/
def Future (g : Mat d) (τ v : X d) : Prop :=
  g.bil v v ≤ 0 ∧ 0 ≤ τ ⬝ᵥ v

/-- Future timelike. -/
def Timelike (g : Mat d) (τ v : X d) : Prop :=
  g.bil v v < 0 ∧ 0 < τ ⬝ᵥ v

/-- Future null (**excluding zero**). -/
def Lightlike (g : Mat d) (τ v : X d) : Prop :=
  g.bil v v = 0 ∧ 0 < τ ⬝ᵥ v

/-- A temporal covector: for `Oriented g τ` this is equivalent to
positivity on all nonzero future vectors. -/
def IsTime (g : Mat d) (τ σ : X d) : Prop :=
  Timelike g τ (-g.inv.mv σ)

/-- The differential of the zeroth coordinate. -/
abbrev dtCov : X (n+1) := Pi.single 0 1

/-- A Lorentzian form for which the zeroth coordinate can serve as time. -/
abbrev Temporal (g : Mat (n+1)) := Oriented g dtCov

/-- Minkowski metric. -/
def mink (n : ℕ) : Mat (n+1) := fun i j =>
  if i = j then (if i = 0 then -1 else 1) else 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
