module

public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.Analysis.Langlands.Energy.MeshLaw
public import OAI.Analysis.Langlands.Energy.BoxLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs

/-!
# Mesh geometry and jump-cost theorem interfaces
-/

@[expose] public section

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

open ArithmeticIntersections TimeGroup _root_.MeasureTheory TopologicalSpace
open scoped ENNReal

/-- Mesh geometry theorem. -/
class GeometryAPI : Prop where
  geometry (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] : MeshGeometry G

section

variable {G G₀ : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
         [Group G₀] [TopologicalSpace G₀]

/-- Tail bound as seen at a Lie level. -/
def TailBound (Ω : Measure (TimeGroup G)) (p : G →ₜ* G₀) (A : ℝ) : Prop :=
  ∀ r, 0 < r → r ≤ 1 → Ω (window G 1 \ (TimeGroup.map p ⁻¹' expBox r)) ≤
    ENNReal.ofReal (A * Real.log (2 / r))

variable [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [IsCompactLie G₀]
         [MeasurableSpace G₀] [BorelSpace G₀]

/-- Package of box and mesh costs. -/
structure MeshCosts (E : Profile G → ℝ≥0∞) (Ω : Measure (TimeGroup G))
    (p : G →ₜ* G₀) (A C : ℝ) : Prop where
  box : BoxLaw E p
  mesh : MeshLaw E p C
  artin {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] (q : G →ₜ* H)
      (d : ℝ) :
    0 ≤ d → Ω ({z | |z.1.toAdd| ≤ 1 ∧ q z.2 ≠ 1}) ≤ ENNReal.ofReal (A * (1 + d)) →
      MeshArtinLaw E p q d C

end

/-- Mesh costs via the jump formula. Uniform even varying groups. -/
class MeshAPI : Prop where
  costs (A : ℝ) (hA : 0 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {G G₀ : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
      [Group G₀] [TopologicalSpace G₀] [IsCompactLie G₀] [MeasurableSpace G₀] [BorelSpace G₀]
      {F : (TimeGroup G → ℝ) → ℝ≥0∞} {Ω : Measure (TimeGroup G)} {p : G →ₜ* G₀},
      FiniteOffOne Ω → HasJumpFormula F Ω → Function.Surjective p → TailBound Ω p A →
        MeshCosts (fun f => F f.signal) Ω p A C

end OAI.Analysis.Langlands.Energy
