module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Coordinate derivative bounds

Boxes of anisotropic widths are represented by reciprocal costs `c`.
The bounds on sequences of fields are local, at a single sequence of
points.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For each fixed finite `n ≤ k`, ambient `CAt n` eventually. No bounds. -/
def UCAt (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  ∀ n : ℕ, n ≤ k → Ev (CAt n f x)

namespace Gauge

variable [Axes E ι]

/-- `G.Sym k f x c s`: symbol bounds on coordinate derivatives at a hyperpoint.
Costs `c i` per differentiation along axis `i`; size `s`; through order `k`.
Optional `Mask` restricting which multi-indices get bounds (not affecting regularity). -/
structure Sym (G : Gauge) (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (s : ℋ ℝ) (m : Mask ι := ⊤) : Prop where
  uc : UCAt k f x
  bound (w : List ι) (_ : w.length ≤ k) (_ : w ∈ m := by exact True.intro) :
    G.Dom (pds w f x) (s * (w.map c).prod)

/-- Like `Sym`, omitting the bound on the value. E.g. the coordinates of a
transformation preserving small boxes of certain widths (the respective sizes)
need not themselves be small. -/
structure Drift (G : Gauge) (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (s : ℋ ℝ) (m : Mask ι := ⊤) : Prop where
  uc : UCAt k f x
  bound (w : List ι) (_ : w ≠ []) (_ : w.length ≤ k) (_ : w ∈ m := by exact True.intro) :
    G.Dom (pds w f x) (s * (w.map c).prod)

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
