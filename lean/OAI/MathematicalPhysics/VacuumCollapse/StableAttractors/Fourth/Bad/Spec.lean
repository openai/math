module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Goal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLocal

/-!
# Reduction to sources separated from the ruling lines (EBad.1)

Specification of the reduction. See `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open I Set

variable [Epoch]

/-- Bounds on the actual coupling, only needed for a special erasure. -/
structure Coupled (j : Job) (C : ℋ (Coupler j.shape)) : Prop where
  band : (Ep.wedgeV 50).Band j.order (10 * Ep.p) 0 C.actual
  smooth : Ev (COn ⊤ C.actual (Ep.wedge 50))

/-- Reduction: f = wave of u + g (slow) + v (clear), modulo negligible,
where g has delay if requested and v meets the support goal G. -/
structure Reduction (j : Job) (γ : ℋ ℝ) (C : ℋ (Coupler j.shape))
    (x c : ℝ) (o a : ℋ ℝ) (G : ℋ (Set (X 4))) (f u g v : ℋ j.Pair) : Prop where
  reply : Reply j γ 40 x c 0.3 o a u g
  source : Source j γ x c 0.3 o a v
  clear (p : ℋ (X 4)) : Ev (p ∈ tsupport v) → Ep.Clear p
  goal : Ev (tsupport v ⊆ G)
  equation : (wed 40 γ).Null ((C.op .interior).act u + g + v - f)

/-- Allow the basic (diagonal, no goal requirement) case, or the special
case: off-axis source, possible coupling and goal requirement. -/
def Case (j : Job) (C : ℋ (Coupler j.shape)) (G : ℋ (Set (X 4))) (f : ℋ j.Pair) : Prop :=
  Ev (C = 0 ∧ G = univ) ∨
  (Coupled j C ∧ MacroStart (tsupport f) ∧ Admits (tsupport f) G)

/-- Requirement for the reduction to clear sources. Given an internal
family of local sources (e.g., from partitioning in time), get an internal
family of reductions. Window radius increases .2 → .3; sharp past support
for rough jobs is preserved. Output costs: cap increment χ/10, fee as
in `Job.Toll`. -/
def Reduces (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (C : ℋ (Coupler j.shape)) (x c fee : ℝ), Ep.eps0 ≤ x → j.Toll x fee →
  ∀ (o a : ℋ (ℤ → ℝ)) (G : ℋ (ℤ → Set (X 4))) (f : ℋ (ℤ → j.Pair)),
    (∀ i : ℋ ℤ, Source j γ x c 0.2 (o i) (a i) (f i)) →
    (∀ i : ℋ ℤ, Case j C (G i) (f i)) →
    ∃ u g v : ℋ (ℤ → j.Pair), ∀ i : ℋ ℤ,
      Reduction j γ C (x + Ep.χ / 10) (c + fee) (o i) (a i) (G i) (f i) (u i) (g i) (v i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
