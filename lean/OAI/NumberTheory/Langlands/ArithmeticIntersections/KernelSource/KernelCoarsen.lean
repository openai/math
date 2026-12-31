module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
# A kernel source can be restricted to coarser profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open scoped Ac

open ArithmeticIntersections

open Filter Topology _root_.MeasureTheory TimeGroup

variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {R : Arith}

/-- Restriction along projected profiles. -/
@[instance_reducible] def coarsen (k : KernelSource R G) (φ : G →ₜ* H) : KernelSource R H where
  toTapeSource := k.toTapeSource
  ker w f := k.ker w (f.pull φ)

variable [IsTopologicalGroup H]

lemma right_pull (φ : G →ₜ* H) (f : Profile H) (z : TimeGroup G) :
    (f.pull φ).right z = (f.right (TimeGroup.map φ z)).pull φ := by
  ext x
  change f (TimeGroup.map φ (x * z⁻¹)) = f (TimeGroup.map φ x * (TimeGroup.map φ z)⁻¹)
  rw [map_mul,map_inv]

lemma right_pull_back (φ : G →ₜ* H) (f : Profile H) (n : ℝ) :
    (f.pull φ).right (tauBack n) = (f.right (tauBack n)).pull φ := by
  have e : TimeGroup.map φ (tauBack n) = tauBack n := Prod.ext rfl (map_one φ)
  rw [right_pull, e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
