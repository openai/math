module

public import OAI.DifferentialTopology.Handles.ResizeTrace

namespace OAI

@[expose] public section

/-! Extend across cores. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {I : Type} [Finite I] {k h : I → ℕ} {U : Set X}
 {f : AttachingMaps k h X} {g : AttachingMaps k h Y} {c d : X → Y}

omit [TopologicalSpace X] [SmoothRetract X] [Finite I] in
lemma pivot_surjectiveDifferential (f : AttachingMaps k h X) : coreImages f ⊆ range
    (attachingMap f) := by
  rw [coreImages, iUnion_subset_iff]
  intro i
  rintro _ ⟨y, rfl⟩
  exact ⟨(⟨i, y, 0⟩ : attachingRegions k h), rfl⟩

omit [TopologicalSpace X] [SmoothRetract X] [Finite I] in
lemma carry_coreImages (b : AdmissibleAttachingMaps g)
    (e : ∀ x, d (attachingMap f x) = attachingMap g x) :
    BijOn d (coreImages f) (coreImages g) := by
  have a (i x) : d (coreSphere f i x) = coreSphere g i x := e ⟨i, x, 0⟩
  refine ⟨?_, (show InjOn d (range (attachingMap f)) from ?_).mono (pivot_surjectiveDifferential _),?_⟩
  · intro x t; obtain ⟨i, y, rfl⟩ := mem_iUnion.mp t
    rw [a]; exact mem_coreImages g _ _
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ v
    rw [e, e] at v
    rw [b.injective v]
  intro x t; obtain ⟨i, y, rfl⟩ := mem_iUnion.mp t
  exact ⟨_, mem_coreImages f i y, a i y⟩

lemma extend_across_cores (a : AdmissibleAttachingMaps f) (b : AdmissibleAttachingMaps g)
    (m : range (attachingMap f) ⊆ U)
    (w : DiffeoOn c (U ∩ openExterior f))
    (n : MapsTo c (U ∩ openExterior f) (openExterior g))
    (e : ∀ x, attachingMap f x ∈ openExterior f → c (attachingMap f x) = attachingMap g x) :
    ∃ d : X → Y, (∀ x, d (attachingMap f x) = attachingMap g x) ∧ EqOn d c (openExterior f) ∧
      DiffeoOn d U ∧ d '' U = (c '' (U ∩ openExterior f)) ∪ coreImages g := by
  have t (x : X) : ∃ y, (∀ z, attachingMap f z = x → y = attachingMap g z) ∧
      (x ∈ openExterior f → y = c x) := by
    by_cases u : x ∈ openExterior f
    · refine ⟨c x,?_, fun _ => rfl⟩
      rintro z rfl; exact e z u
    obtain ⟨z, rfl⟩ := pivot_surjectiveDifferential f (not_not.mp u)
    exact ⟨_, fun v d => congr_arg (attachingMap g) (a.injective d.symm), fun p => (u p).elim⟩
  choose d v r using t
  have p (x) : d (attachingMap f x) = attachingMap g x := v _ x rfl
  have q := carry_coreImages b p
  refine ⟨d, p, fun _ => r _, ⟨?_,?_⟩,?_⟩
  · intro x m0
    by_cases s : x ∈ openExterior f
    · exact (w.localDiffeoAt _ ⟨m0, s⟩).congrNear
        ((a.isOpen_openExterior.eventually_mem s).mono r)
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp (not_not.mp s)
    have b0 : ‖(0 : euclidean (h i))‖ ≤ 1 := by simp
    exact ((b.localDiffeoAt i (y, 0) b0).congrNear (f' := d ∘ f i)
      (((continuous_norm.comp continuous_snd).continuousAt.eventually
         (gt_mem_nhds (by simp))).mono
        fun z h => p (indexedAttachment f i z h.le))).descend_localDiffeoAt (a.localDiffeoAt _ _ b0)
  · have l (x) (h : x ∈ U) (w : x ∈ openExterior f) : d x ∈ openExterior g :=
      by rw [r x w]; exact n ⟨h, w⟩
    intro x hx y hy e
    by_cases z : x ∈ coreImages f <;> by_cases j : y ∈ coreImages f
    · exact q.injOn z j e
    · exact (l y hy j (e ▸ q.mapsTo z)).elim
    · exact (l x hx z (e.symm ▸ q.mapsTo j)).elim
    rw [r x z, r y j] at e
    exact w.injOn ⟨hx, z⟩ ⟨hy, j⟩ e
  · conv_lhs =>
      rw [show U = U ∩ openExterior f ∪ coreImages f from by
        have k := (pivot_surjectiveDifferential f).trans m
        unfold openExterior
        exact Set.ext fun x => ⟨fun w => (em _).elim Or.inr (fun e => Or.inl ⟨w, e⟩),
          fun w => w.elim And.left (k ·)⟩]
    rw [image_union, image_congr (show EqOn d c (U ∩ openExterior f) from fun _ h => r _ h.2),
        q.image_eq]

end DifferentialTopology.Handles

end

end

end OAI
