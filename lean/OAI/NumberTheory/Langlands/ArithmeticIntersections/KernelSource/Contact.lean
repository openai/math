module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermPair
public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-! Contact property on layers at a return germ. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G]
variable {R : Arith} {P : PrimePlaces R}

/-- `transfer:germ-inclusion` for a particular cell and thicknesses.
`m` is the horizon weight multiplier (so the depth factor).
`z` is the return. -/
def LayerContact (k : KernelSource R G) (γ : ReturnGerm P) (m : ℝ) (z : TimeGroup G)
    (w l H : ℝ) (U : Profile.Cell G) (a t r : ℝ) : Prop :=
  let high c : ℝ → (k.T w).Cut := fun _ => k.ker w (U.layer c)
  let low c : ℝ → (k.T w).Cut := fun n => k.ker w ((U.layer c).right (z⁻¹ * tauBack n))
  let projects := γ.Projects (k.T w) (m * (H * (a + t))) (m * (l * r)) (high a) (low t)
  projects (high (a + t - r)) ∧ projects (low (a + t - r))

/-- `transfer:germ-inclusion` at selected germs. We use all cells,
not just short bands (can reduce to short bands by subdivision). -/
def Contact (k : KernelSource R G) (s : Sample P G) (m : ℝ) : Prop :=
  ∀ (γ : ReturnGerm P), γ.Selected s → ∀ {w : ℝ}, 0 ≤ w →
    ∀ {l H : ℝ}, 0 < l → l ≤ H →
    ∀ U : Profile.Cell G, (∀ z ∈ U, scale z ∈ Set.Icc l H) →
    ∀ {a t r : ℝ}, 0 ≤ a → 0 ≤ t → 0 < r → r < a + t →
    k.LayerContact γ m (γ.theta s) w l H U a t r

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
