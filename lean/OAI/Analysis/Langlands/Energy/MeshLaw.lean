module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
public import OAI.MeasureTheory.Langlands.ThinMesh
public import OAI.Analysis.Langlands.Energy.MeshBudget

/-!
# Energy budgets using meshes on a base compact Lie quotient

Applicable to a finer level `G` than the one used to build the mesh.
`MeshArtinLaw` adds a cost for completely unconstrained labeling on a finite
quotient — e.g. `d` a logarithmic root discriminant.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Controlled meshes -/

namespace OAI.Analysis.Langlands.Energy

open _root_.MeasureTheory TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] {α : Type*}

/-- Points in a unit band where the label can change at the given scale. -/
def unstable (label : TimeGroup G → α) (x r : ℝ) : Set (TimeGroup G) :=
  {z | z.1.toAdd ∈ Set.Icc x (x + 1) ∧ ∃ w, z⁻¹ * w ∈ expBox r ∧ label w ≠ label z}

variable [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

/-- Geometric control with logarithmic cost `b`. -/
structure Control (label : TimeGroup G → α) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  bound (x : ℝ) {r : ℝ} : 0 < r → r ≤ 1 →
    kappa G (unstable label x r) ≤ ENNReal.ofReal (Real.exp b * r)

end OAI.Analysis.Langlands.Energy

/-! ## Energy budget via a quotient -/

namespace OAI.Analysis.Langlands.Energy

open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
         [IsTopologicalGroup G] [CompactSpace G]
         {G₀ : Type} [Group G₀] [TopologicalSpace G₀] [IsCompactLie G₀]
         [MeasurableSpace G₀] [BorelSpace G₀]
         {A : Type}

/-- Uniform cost law for meshes read via a quotient `p`. -/
structure MeshLaw (E : Profile G → ℝ≥0∞) (p : G →ₜ* G₀) (C : ℝ) : Prop where
  budget {α : Type} {label : TimeGroup G₀ → α} {b} : Control label b →
    MeshBudget E (label ∘ TimeGroup.map p) b C

/-- Additional law for refinement by an Artin readout `q`. -/
structure MeshArtinLaw (E : Profile G → ℝ≥0∞) (p : G →ₜ* G₀) (q : G → A) (d C : ℝ) : Prop where
  budget {α : Type} {label : TimeGroup G₀ → α} {b} : Control label b →
    MeshBudget E (fun z ↦ (label (TimeGroup.map p z), q z.2)) (b + d) C

end OAI.Analysis.Langlands.Energy

/-! ## Geometric constructions -/

namespace OAI.Analysis.Langlands.Energy

open MeasureTheory.Langlands

open TimeGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]

/-- A mesh of resolution `exp (-b)` up to time `T`, with a small set of gaps, and
positive separation between different cells outside those gaps.
Constant `C` can be taken depending only on `G`. -/
structure GapGrid (C b T : ℝ) where
  n : ℕ
  code : TimeGroup G → Fin n
  measurable : Measurable code
  control : Control code (C * b)
  small {z w : TimeGroup G} : |z.1.toAdd| ≤ T → code z = code w → z⁻¹ * w ∈ expBox (Real.exp (-b))
  gap : Set (Fin n)
  gap_bound (x : ℝ) :
    (kappa G).real {z | z.1.toAdd ∈ Set.Icc x (x+1) ∧ code z ∈ gap} ≤ Real.exp (-2 * b)
  sep {i j} : i ≠ j → i ∉ gap → j ∉ gap →
    ∀ z ∈ closure {z | code z = i}, ∀ w ∈ closure {w | code w = j},
      z⁻¹ * w ∉ expBox (Real.exp (-C * b))

/-- Small regular patch near a point. -/
structure Patch (C b : ℝ) (g : G) where
  region : Set G
  thin : ThinBoundary region (Real.exp (C * b)) 1
  mem : g ∈ region
  vol : Real.exp (-C * b) ≤ (haarProb G).real region
  small : ∀ h ∈ region, ∃ X, ‖X‖ ≤ Real.exp (-b) ∧ LieAlg.exp X = g⁻¹ * h

/-- Geometric mesh constructions available. -/
structure MeshGeometry : Prop where
  thinMesh : Nonempty (ThinMesh G)
  gapGrid : ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ T, Nonempty (GapGrid G C b T)
  patch : ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ g : G, Nonempty (Patch G C b g)

end OAI.Analysis.Langlands.Energy
