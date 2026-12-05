module

public import OAI.DifferentialTopology.Handles.SurgeryPieces

/-! Conditions on the family of attaching maps for a surgery. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

open Metric

variable {I : Type} {n m : ℕ} {k h : I → ℕ}

abbrev unitEuclideanSphere (n : ℕ) := unitSphere (euclidean n)
abbrev attachingChartDomain (n m : ℕ) := unitEuclideanSphere n × euclidean m
abbrev closedAttachingDomain (n m : ℕ) := {p : attachingChartDomain n m | ‖p.2‖ ≤ 1}
abbrev coreInclusion (x : unitEuclideanSphere n) : attachingChartDomain n m := (x, 0)
abbrev AttachingMaps (k h : I → ℕ) (X : Type) := ∀ i, attachingChartDomain (k i) (h i) → X

abbrev attachingCoordinates (z : attachingRegion (euclidean n) (euclidean m)) :
    attachingChartDomain n m := (z.1, z.2.val)
abbrev asAttachment (z : attachingChartDomain n m) (w : ‖z.2‖ ≤ 1) : attachingRegion
    (euclidean n) (euclidean m) :=
  (z.1, ⟨z.2, mem_closedBall_zero_iff.mpr w⟩)

lemma attachingCoordinates_closedAttachingDomain
    (z : attachingRegion (euclidean n) (euclidean m)) :
    attachingCoordinates z ∈ closedAttachingDomain n m := z.2.le
lemma range_attachingCoordinates (n m : ℕ) : range
    (attachingCoordinates (n := n) (m := m)) = closedAttachingDomain n m :=
  Subset.antisymm (range_subset_iff.mpr attachingCoordinates_closedAttachingDomain) (fun z w => ⟨asAttachment z w, rfl⟩)
lemma continuousInjection_attachingCoordinates (n m : ℕ) : ContinuousInjection
    (attachingCoordinates (n := n) (m := m)) :=
  (ContinuousInjection.identity _).prod (.subtype _)

lemma compact_closedAttachingDomain (n m : ℕ) : IsCompact (closedAttachingDomain n m) :=
  range_attachingCoordinates n m ▸ isCompact_range (continuousInjection_attachingCoordinates n m).continuous

def attachingMap (f : AttachingMaps k h X) (z : attachingRegions k h) :=
    f z.1 (attachingCoordinates z.2)
def indexedAttachment (_f : AttachingMaps k h X) (i : I) (z : attachingChartDomain (k i) (h i))
    (w : ‖z.2‖ ≤ 1) : attachingRegions k h :=
  ⟨i, asAttachment z w⟩

omit [TopologicalSpace X] in lemma attachingMap_indexedAttachment (f : AttachingMaps k h X) (i : I) (z : attachingChartDomain (k i) (h i)) (w : ‖z.2‖ ≤ 1) :
    attachingMap f (indexedAttachment f i z w) = f i z := rfl

abbrev coreSphere (f : AttachingMaps k h X) (i : I) := fun x : unitEuclideanSphere (k i) => f i (x, 0)
def coreImages (f : AttachingMaps k h X) := ⋃ i, range (coreSphere f i)

-- Work in the complement of the open attaching regions.
def closedExterior (f : AttachingMaps k h X) := (⋃ i, f i '' {z | ‖z.2‖ < 1})ᶜ
def openExterior (f : AttachingMaps k h X) := (coreImages f)ᶜ

variable [SmoothRetract X]

structure AdmissibleAttachingMaps (f : AttachingMaps k h X) : Prop where
  localDiffeoAt : ∀ i, ∀ z : attachingChartDomain (k i) (h i), ‖z.2‖ ≤ 1 → LocalDiffeoAt (f i) z
  injective : Injective (attachingMap f)

variable {f : AttachingMaps k h X}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma mem_attachingImage (f : AttachingMaps k h X) (i : I)
    (z : attachingChartDomain (k i) (h i)) (w : ‖z.2‖ ≤ 1) :
    f i z ∈ range (attachingMap f) := ⟨indexedAttachment f i z w, rfl⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma exists_interior_preimage (f : AttachingMaps k h X) (x : X) :
    x ∈ closedExterior f ∨ ∃ i, ∃ z : attachingChartDomain (k i) (h i), ‖z.2‖ < 1 ∧ f i z = x := by
  by_cases w : x ∈ closedExterior f
  · exact .inl w
  exact .inr (mem_iUnion.mp (not_not.mp w))

omit [TopologicalSpace X] [SmoothRetract X] in
lemma framedCircle (f : AttachingMaps k h X) (x : X) :
    x ∈ range (attachingMap f) ∨ x ∈ closedExterior f := by
  rcases exists_interior_preimage f x with p|⟨i, z, w, rfl⟩
  · exact .inr p
  exact .inl (mem_attachingImage f i z w.le)

omit [TopologicalSpace X] [SmoothRetract X] in
lemma mem_coreImages (f : AttachingMaps k h X) (i : I) (x : unitEuclideanSphere (k i)) : f i
    (x, 0) ∈ coreImages f :=
  mem_iUnion.mpr ⟨i, x, rfl⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma closedExterior_subset_openExterior (f : AttachingMaps k h X) :
    closedExterior f ⊆ openExterior f := by
  intro x w d
  obtain ⟨i, y, rfl⟩ := mem_iUnion.mp d
  exact w (mem_iUnion.mpr ⟨i, (y, 0), by simp, rfl⟩)

namespace AdmissibleAttachingMaps
variable (p : AdmissibleAttachingMaps f)
include p

lemma index_eq {i j : I}
    {z : attachingChartDomain (k i) (h i)} {w : attachingChartDomain (k j) (h j)}
    (u : ‖z.2‖ ≤ 1) (v : ‖w.2‖ ≤ 1)
    (e : f i z = f j w) : i = j :=
  congr_arg Sigma.fst (p.injective (a₁ := indexedAttachment f _ z u) (a₂ := indexedAttachment f _ w v) e)

lemma parameters_eq {i : I} {z w : attachingChartDomain (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) (v : ‖w.2‖ ≤ 1)
    (e : f i z = f i w) : z = w := by
  have d := sigma_mk_injective (p.injective (a₁ := indexedAttachment f _ z u) (a₂ := indexedAttachment f _ w v) e)
  simpa only using congr_arg attachingCoordinates d

lemma closedAttachingDomain_diffeoOn (i : I) : DiffeoOn (f i) (closedAttachingDomain (k i) (h i)) :=
  ⟨p.localDiffeoAt i, fun _ u _ v => p.parameters_eq u v⟩

lemma continuousInjection : ContinuousInjection (attachingMap f) := ⟨continuous_sigma (fun i =>
  (p.closedAttachingDomain_diffeoOn i).cont.comp_continuous (continuousInjection_attachingCoordinates _ _).continuous (fun z => attachingCoordinates_closedAttachingDomain z)), p.injective⟩

lemma mem_closedExterior_iff {i : I} {z : attachingChartDomain (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) : f i z ∈ closedExterior f ↔ ‖z.2‖ = 1 := by
  constructor
  · intro h
    exact u.eq_or_lt.resolve_right (fun q => h (mem_iUnion.mpr ⟨i, z, q, rfl⟩))
  intro q h
  obtain ⟨j, w, s, t⟩ := mem_iUnion.mp h
  obtain rfl := p.index_eq u s.le t.symm
  rw [p.parameters_eq u s.le t.symm] at q
  exact s.ne q

lemma mem_coreImages_iff {i : I} {z : attachingChartDomain (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) : f i z ∈ coreImages f ↔ z.2 = 0 := by
  constructor
  · intro h
    obtain ⟨j, x, e⟩ := mem_iUnion.mp h
    change f j (x, 0) = _ at e
    obtain rfl := p.index_eq u (w := (x, 0)) (by simp) e.symm
    rw [p.parameters_eq u (w := (x, 0)) (by simp) e.symm]
  intro d
  rcases z with ⟨x, v⟩
  obtain rfl : v = 0 := d
  exact mem_coreImages f i x

lemma mem_openExterior_iff {i : I} {z : attachingChartDomain (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) : f i z ∈ openExterior f ↔ z.2 ≠ 0 :=
  (p.mem_coreImages_iff u).not

lemma attachingMap_mem_iff (v : attachingRegions k h) :
    attachingMap f v ∈ closedExterior f ↔ v ∈ range (attachingEdges k h) := by
  constructor
  · intro w
    obtain ⟨i, x, y⟩ := v
    obtain ⟨z, rfl⟩ := (rim_sphereToDisk y).mpr ((p.mem_closedExterior_iff (i := i) (z := attachingCoordinates (x, y)) y.le).mp w)
    exact ⟨⟨i, x, z⟩, rfl⟩
  · rintro ⟨⟨i, x, y⟩, rfl⟩
    exact (p.mem_closedExterior_iff (z := (x, y.val)) y.unit.le).mpr y.unit

lemma closed : IsClosed (closedExterior f) := by
  apply (isOpen_iUnion _).isClosed_compl
  intro i
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, w, rfl⟩
  change ‖z.2‖ < 1 at w
  exact (p.localDiffeoAt _ _ w.le).image_mem_nhds ((isOpen_lt (continuous_norm.comp continuous_snd)
    continuous_const).mem_nhds w)

lemma isCompact_coreImages [Finite I] : IsCompact (coreImages f) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_range
  have v : Continuous (fun x : unitEuclideanSphere (k i) => (x, (0 : euclidean (h i)))) := by fun_prop
  exact (p.closedAttachingDomain_diffeoOn i).cont.comp_continuous v (fun x => by simp [closedAttachingDomain])

lemma isOpen_openExterior [Finite I] : IsOpen (openExterior f) :=
    p.isCompact_coreImages.isClosed.isOpen_compl

def edgeInExterior : commonBoundaries k h → closedExterior f :=
  fun x => ⟨attachingMap f (attachingEdges k h x), (p.attachingMap_mem_iff _).mpr ⟨x, rfl⟩⟩

lemma attachment_pushout :
    CompactPushout (attachingEdges k h) p.edgeInExterior (attachingMap f) (Subtype.val : closedExterior f → X) := by
  refine ⟨⟨p.continuousInjection, ContinuousInjection.subtype _,?_⟩,
    continuous_injective_boundaryInclusion _ _, ((continuous_injective_boundaryInclusion _ _).join p.continuousInjection).codRestrict _,?_⟩
  · intro z y
    constructor
    · intro d
      obtain ⟨q, rfl⟩ := (p.attachingMap_mem_iff z).mp (d.symm ▸ y.prop)
      exact ⟨q, rfl, Subtype.ext d⟩
    rintro ⟨q, rfl, rfl⟩; rfl
  · intro x
    exact (framedCircle f x).imp id fun w => ⟨⟨x, w⟩, rfl⟩

end AdmissibleAttachingMaps
end DifferentialTopology.Handles

end

end

end OAI
