module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.ParabolicLie
public import OAI.NumberTheory.Langlands.IndSpec.SectionInner

/-!
# The open cell in the induced model

Properties interface. In lower induction the open cell is the product
of the lower parabolic and the upper unipotent radical (`U` below).
We include integration of equivariant functions, constructing sections
with compact support on the cell, and the smooth chart property.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Topology
open scoped InnerProductSpace

namespace IndSpec

open LieTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie M]
  (s : IndSpec G P M) (U : Subgroup G)

/-- Multiplication, parametrizing the cell. -/
def mulMap (x : P × U) : G := s.emb x.1 * x.2

/-- The cell. -/
def cell : Set G := Set.range (s.mulMap U)

/-- The restriction of the compact-model quotient integral to the cell.
In this setting it equals the whole integral on all continuous densities. -/
def IsCellMeasure [MeasurableSpace U] (μ : Measure U) : Prop :=
  ∀ (F : G → ℂ), Continuous F →
    (∀ p x, F (s.emb p * x) = (s.half p : ℂ) ^ 2 * F x) →
    Integrable (fun u : U => F u) μ ∧ s.kMean F = ∫ u : U, F u ∂μ

/-- Properties of open-cell induction. -/
structure CellProps : Prop where
  isOpenEmbedding : IsOpenEmbedding (s.mulMap U)
  plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n) (f : E → P × U) (x : E) :
    PlotAt n (s.mulMap U ∘ f) x → PlotAt n f x
  dense : Dense (s.cell U)
  conull [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    ∀ᵐ g ∂μ, g ∈ s.cell U
  measure [MeasurableSpace U] [BorelSpace U] :
    ∃ μ : Measure U, μ.IsHaarMeasure ∧ s.IsCellMeasure U μ
  mkSection (τ : HilbRep M) (f : U → τ) (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ F : s.sections τ, (∀ u : U, F.val u = f u) ∧ ∀ g ∉ s.cell U, F.val g = 0
  mkSmooth (τ : HilbRep M) (f : U → τ)
    (hc : Smooth fun x : M × U => τ.ρ x.1 (f x.2)) (hs : HasCompactSupport f) :
    ∃ v, (∀ u : U, s.sect τ v u = f u) ∧ ∀ g ∉ s.cell U, s.sect τ v g = 0
  eval_surjective (τ) : Function.Surjective (s.eval τ)
  nontrivial (τ : HilbRep M) [Nontrivial τ] : Nontrivial (s.ind τ)

variable {s U}

lemma CellProps.ext (H : s.CellProps U) {τ} (f g : s.sections τ)
    (h : ∀ u : U, f.val u = g.val u) : f = g := by
  apply Subtype.ext
  funext x
  exact closure_minimal (by
    rintro _ ⟨⟨p, u⟩, rfl⟩
    change f.val (s.emb p * u) = g.val (s.emb p * u)
    rw [f.property.2, g.property.2, h]) (isClosed_eq f.property.1 g.property.1) (H.dense x)

lemma CellProps.ext_smooth (H : s.CellProps U) [s.Sound] {τ} {v w}
    (h : ∀ u : U, s.sect τ v u = s.sect τ w u) : v = w :=
  s.sect_injective τ (congrArg Subtype.val
    (H.ext ⟨_, s.sect_mem τ v⟩ ⟨_, s.sect_mem τ w⟩ h))

variable [MeasurableSpace U] {μ : Measure U} {τ : HilbRep M}

omit [TopologicalSpace P] [IsMatrixLie G] [IsMatrixLie M] in
lemma IsCellMeasure.inner [s.CompactSound] (H : s.IsCellMeasure U μ) (h : τ.Unitary)
    (f g : s.sections τ) :
    Integrable (fun u : U => ⟪f.val u, g.val u⟫_ℂ) μ ∧
    ⟪s.encode τ f, s.encode τ g⟫_ℂ = ∫ u : U, ⟪f.val u, g.val u⟫_ℂ ∂μ := by
  rw [(s.compactModel τ).inner_eq]
  exact H _ (f.property.1.inner g.property.1) (sections_inner_transforms h f g)

omit [TopologicalSpace P] in
lemma IsCellMeasure.inner_smooth [s.Sound] (H : s.IsCellMeasure U μ) (h : τ.Unitary)
    (v w : (s.ind τ).Smooth) :
    Integrable (fun u : U => ⟪s.sect τ v u, s.sect τ w u⟫_ℂ) μ ∧
    ⟪v.val, w.val⟫_ℂ = ∫ u : U, ⟪s.sect τ v u, s.sect τ w u⟫_ℂ ∂μ := by
  rw [← encode_sect, ← encode_sect]
  exact H.inner h ⟨_, s.sect_mem τ v⟩ ⟨_, s.sect_mem τ w⟩

end IndSpec

/-- Open cell properties for archimedean parabolic induction. -/
class HasArchCell : Prop extends HasArchInd where
  cellProps {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (s.lowerSpec K).CellProps (s.unipotent K)

namespace Blocks

export HasArchCell (cellProps)

end Blocks

end OAI.NumberTheory.Langlands
