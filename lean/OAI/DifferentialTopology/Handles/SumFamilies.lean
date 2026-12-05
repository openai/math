module

public import OAI.DifferentialTopology.Handles.Relabeling
public import OAI.DifferentialTopology.Handles.ComposeSurgeries

namespace OAI

@[expose] public section

/-! Sums of families. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I J X : Type} {k h : I → ℕ} {s t : J → ℕ}

abbrev sumIndex (k : I → ℕ) (s : J → ℕ) := Sum.elim k s
infixr:64 " ✣ " => sumIndex

def splitSigma {I J : Type} (P : I ⊕ J → Type) [∀ i, TopologicalSpace (P i)] :
    (Σ i, P i) ≃ₜ
     (Σ i, P (.inl i)) ⊕ (Σ j, P (.inr j)) where
  toFun
  | ⟨.inl i, z⟩ => .inl ⟨i, z⟩
  | ⟨.inr j, z⟩ => .inr ⟨j, z⟩
  invFun
  | .inl ⟨i, z⟩ => ⟨.inl i, z⟩
  | .inr ⟨j, z⟩ => ⟨.inr j, z⟩
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl
  continuous_toFun := continuous_sigma (by
    rintro (_|_)
    · exact continuous_inl.comp continuous_sigmaMk
    exact continuous_inr.comp continuous_sigmaMk)
  continuous_invFun := by
    rw [continuous_sum_dom]
    exact ⟨continuous_sigma fun _ => continuous_sigmaMk,
           continuous_sigma fun _ => continuous_sigmaMk⟩

abbrev splitRegions (k h : I → ℕ) (s t : J → ℕ) :
    attachingRegions (k ✣ s) (h ✣ t) ≃ₜ attachingRegions k h ⊕ attachingRegions s t := splitSigma (fun z =>
      attachingRegion (euclidean ((k ✣ s) z)) (euclidean ((h ✣ t) z)))

abbrev splitBlocks (k h : I → ℕ) (s t : J → ℕ) :
    handleBlocks (k ✣ s) (h ✣ t) ≃ₜ handleBlocks k h ⊕ handleBlocks s t := splitSigma (fun z =>
      handleBlock (euclidean ((k ✣ s) z)) (euclidean ((h ✣ t) z)))

def sumAttachingMaps (f : AttachingMaps k h X) (z : AttachingMaps s t X) : AttachingMaps (k ✣ s)
    (h ✣ t) X
  | .inl i => f i
  | .inr j => z j

variable (f : AttachingMaps k h X) (z : AttachingMaps s t X)

@[simp] lemma sumAttachingMaps_inl (i) : sumAttachingMaps f z (.inl i) = f i := rfl
@[simp] lemma sumAttachingMaps_inr (i) : sumAttachingMaps f z (.inr i) = z i := rfl

@[simp] lemma coreImages_sumAttachingMaps : coreImages (sumAttachingMaps f z) = coreImages f ∪ coreImages z := by
  simp only [coreImages, iUnion_sum]; rfl

@[simp] lemma openExterior_sumAttachingMaps : openExterior (sumAttachingMaps f z) = openExterior f ∩ openExterior z := by simp [openExterior]
@[simp] lemma closedExterior_sumAttachingMaps : closedExterior (sumAttachingMaps f z) = closedExterior f ∩ closedExterior z := by
  simp only [closedExterior, iUnion_sum, compl_union]; rfl

lemma splitSigma_marks : attachingMap (sumAttachingMaps f z) =
    Sum.elim (attachingMap f) (attachingMap z) ∘ splitRegions k h s t := by
  apply funext; rintro ⟨(_|_), _⟩ <;> rfl

def DisjointAttachments : Prop := ∀ x y, attachingMap f x ≠ attachingMap z y

variable {f z}

lemma DisjointAttachments.symm (e : DisjointAttachments f z) : DisjointAttachments z f := fun _ _ => (e _ _).symm

lemma DisjointAttachments.disj (e : DisjointAttachments f z) : Disjoint (range (attachingMap f))
    (range (attachingMap z)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, r⟩; exact e x y r.symm

lemma DisjointAttachments.mem_closedExterior (e : DisjointAttachments f z) (x) :
    attachingMap z x ∈ Handles.closedExterior f := by
  intro t
  obtain ⟨i, v, m, w⟩ := mem_iUnion.mp t
  exact e (indexedAttachment f i v m.le) x w

lemma DisjointAttachments.mem_openExterior (e : DisjointAttachments f z) (x) :
    attachingMap z x ∈ Handles.openExterior f := by
  intro t
  obtain ⟨i, v, w⟩ := mem_iUnion.mp t
  exact e (indexedAttachment f i (v, 0) (by simp)) x w

variable [TopologicalSpace X] [SmoothRetract X]

lemma DisjointAttachments.sum_injection (e : DisjointAttachments f z)
    (a : AdmissibleAttachingMaps f) (b : AdmissibleAttachingMaps z) :
    ContinuousInjection (Sum.elim (attachingMap f) (attachingMap z)) := a.continuousInjection.elim b.continuousInjection e

lemma AdmissibleAttachingMaps.sumAttachingMaps_iff :
    AdmissibleAttachingMaps (sumAttachingMaps f z) ↔ AdmissibleAttachingMaps f ∧ AdmissibleAttachingMaps z ∧ DisjointAttachments f z := by
  constructor
  · intro a
    have d := a.injective
    rw [splitSigma_marks] at d
    have w : Injective (Sum.elim (attachingMap f) (attachingMap z)) := by
      intro x y; obtain ⟨_, rfl⟩ := (splitRegions k h s t).surjective x
      obtain ⟨_, rfl⟩ := (splitRegions k h s t).surjective y
      exact fun h => congr_arg _ (d h)
    obtain ⟨x, y, n⟩ := Sum.elim_injective.mp w
    exact ⟨⟨fun i => a.localDiffeoAt (.inl i), x⟩, ⟨fun i => a.localDiffeoAt (.inr i), y⟩, n⟩
  rintro ⟨a, b, d⟩
  constructor
  · rintro (i|j)
    · exact a.localDiffeoAt i
    exact b.localDiffeoAt j
  rw [splitSigma_marks]
  exact (d.sum_injection a b).injective.comp (splitRegions k h s t).injective

lemma DisjointAttachments.sum_admissible (e : DisjointAttachments f z)
    (a : AdmissibleAttachingMaps f) (b : AdmissibleAttachingMaps z) :
    AdmissibleAttachingMaps (sumAttachingMaps f z) :=
  AdmissibleAttachingMaps.sumAttachingMaps_iff.mpr ⟨a, b, e⟩

end DifferentialTopology.Handles

end

end

end OAI
