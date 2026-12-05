module

public import OAI.DifferentialTopology.Handles.Connectivity

namespace OAI

@[expose] public section

/-! Closing a disk up in an exterior. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type} [TopologicalSpace X] {U : Set X}

lemma close_disk_in_exterior {n : ℕ} {v : euclidean n → X}
    (w : SphereExtensionProperty U n)
    (h : ContinuousOn v (closedBall 0 1))
    (d : ∀ z : unitEuclideanSphere n, v z.val ∈ U) :
    ∃ f : unitEuclideanSphere (n+1) → X, Continuous f ∧
      (∀ z, f (stereographicCap (splitLastAxis n) 1 z) = v z.val) ∧
      MapsTo f (openCap (splitLastAxis n) 1)ᶜ U := by
  have c := h.comp_continuous (ContinuousInjection.subtype _).continuous (fun z : unitEuclideanDisk n => z.prop)
  let k : unitEuclideanSphere n → U := fun x => ⟨_, d x⟩
  obtain ⟨a, i, j⟩ := w k ((c.comp (continuousInjection_sphereToDisk _).continuous).subtype_mk d)
  obtain ⟨f, m, p, q⟩ := (stereographicCap_compactPushout (splitLastAxis n) zero_lt_one).paste c
    (continuous_subtype_val.comp i)
    (fun t => congr_arg Subtype.val (congr_fun j t).symm)
  refine ⟨f, m, p, fun x w => ?_⟩
  obtain ⟨y, rfl⟩ := (stereographicCap_comp (splitLastAxis n) zero_lt_one).symm ▸ w
  rw [q]
  exact Subtype.prop _

lemma path_sphereExtensionProperty (d : IsPathConnected U) : SphereExtensionProperty U 1 := by
  intro f c
  obtain ⟨x, q⟩ := d.nonempty
  let y : U := ⟨x, q⟩
  have h := isPathConnected_iff_pathConnectedSpace.mp d
  let a := fun i => (PathConnectedSpace.somePath (f i) y)
  exact HasDiskExtension.edges (homotopicOn_of_unitInterval (a := fun z => a z.2 z.1)
    (((show Continuous (fun i => (a i).toContinuousMap) from continuous_of_discreteTopology).comp continuous_snd).eval continuous_fst)
    (fun i => (a i).source) (fun i => (a i).target)) (HasDiskExtension.const y)

variable [SmoothRetract X]

lemma path_embeddingOn {v : euclidean 1 → X}
    (w : IsPathConnected U) (o : IsOpen U)
    (x : HasDimension X 4)
    (h : EmbeddingOn v (closedBall 0 1))
    (d : ∀ z : unitEuclideanSphere 1, v z.val ∈ U) :
    ∃ f : unitEuclideanSphere 2 → X, EmbeddingOn f univ ∧
      (∀ z, f (stereographicCap (splitLastAxis 1) 1 z) = v z.val) ∧
      MapsTo f (openCap (splitLastAxis 1) 1)ᶜ U := by
  obtain ⟨f, c, m, t⟩ := close_disk_in_exterior (path_sphereExtensionProperty w) h.cont d
  let p := splitLastAxis 1
  let b := stereographicCap p 1
  have k := isCompact_range (stereographicCap_continuousInjection p zero_lt_one).continuous
  let g := v ∘ p.projection
  have d (z) : p.projection (b z) = z.val := by simp [b, stereographicCap]
  have q₁ : EmbeddingOn g (range b) :=
    (show DiffeoOn p.projection (range b) from
      ⟨by rintro _ ⟨z, rfl⟩; exact p.localDiffeoAt_projection (p.stereographic_ne _),
        by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a; rw [d, d] at a; rw [Subtype.ext a]⟩).embeddingOn.join
      h (by rintro _ ⟨x, rfl⟩; rw [d]; exact x.prop)
  obtain ⟨u, ⟨j, z, _⟩, y⟩ := ((embeddingOn_position isCompact_univ k c.continuousOn q₁
    (by
      rintro _ ⟨⟨x, rfl⟩, _⟩
      exact (congr_arg v (d x)).trans (m x).symm)
    (countable_empty (α := X) |>.countablyParametrized (n := 0)) (height_euclideanSphere 2) x
    (by decide) (by decide)).and_eventually
    (compactOpenNhds_open (openCap_open p 1).isClosed_compl.isCompact (subset_univ _) o t)).exists
  exact ⟨u, j, fun x => (z.eqOn (mem_range_self _)).trans (congr_arg v (d x)), y⟩
end DifferentialTopology.Handles

end

end

end OAI
