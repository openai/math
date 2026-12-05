module

public import OAI.DifferentialTopology.Handles.CancelZeroHandles

namespace OAI

@[expose] public section

/-! Surgery away from thin cores: preserve path connectivity. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

lemma height_euclideanSphere (n) : HasDimension (unitEuclideanSphere n)
    (n-1) := by simpa using height_unitSphere (euclidean n)

variable {k h n : ℕ} {I : Type} [Finite I]
  {f : UniformAttachingMaps I k h X} {g : UniformAttachingMaps I h k Y} {c : X → Y}

omit [CompactSpace X] in
lemma AdmissibleAttachingMaps.parametrizedDimension (a : AdmissibleAttachingMaps f) :
    CountablyParametrized (k-1) (coreImages f) := by
  refine ⟨range (fun i => parametrizeMap (coreSphere f i)), countable_range _,?_⟩
  intro x w
  obtain ⟨i, u, rfl⟩ := mem_iUnion.mp w
  exact ⟨_, ⟨i, rfl⟩, u, a.core_smoothAt i u, (height_euclideanSphere _ u).le, rfl⟩

omit [CompactSpace X] in
lemma _root_.OAI.DifferentialTopology.CountablyParametrized.dense
    {R : Set X} {i} (a : CountablyParametrized i R)
    (e : HasDimension X n) (w : i < n) :
    Dense Rᶜ := by
  intro x
  apply _root_.mem_closure_iff.mpr
  intro U c b
  exact a.point e w c ⟨x, b⟩

omit [CompactSpace Y] [CompactSpace X] in
lemma FramedSurgery.keep_paths (a : FramedSurgery f g c)
    (e : HasDimension X n)
    (v : IsConnected (univ : Set X))
    (small : 1+(k-1) < n) :
    IsPathConnected (openExterior g) := by
  rw [← a.exteriorImage]
  apply IsPathConnected.image' _ a.diffeoOn.cont
  simpa [openExterior, Set.sdiff_eq] using a.sourceAdmissible.parametrizedDimension.isPathConnected_complement e small isOpen_univ v

omit [CompactSpace Y] [CompactSpace X] in
lemma FramedSurgery.connected
    (a : FramedSurgery f g c)
    (e : HasDimension X n)
    (d : HasDimension Y n) (v : IsConnected (univ : Set X))
    (small : 1+(k-1) < n) (small' : h-1 < n) :
    IsConnected (univ : Set Y) := by
  have b := a.targetAdmissible.parametrizedDimension.dense d small'
  rw [← b.closure_eq]
  exact (a.keep_paths e v small).isConnected.closure

omit [CompactSpace Y] in
lemma SurgeryBatch.preserves_connectedness {u : Trace X Y}
    (b : SurgeryBatch k u)
    (e : HasDimension X 4)
    (v : IsConnected (univ : Set X))
    (t : k ∈ Icc 1 3) :
    IsConnected (univ : Set Y) := by
  rcases t with ⟨(p : 1 ≤ k), (q : k ≤ 3)⟩
  have d := b.preserves_dimension (by omega) e
  obtain ⟨_, _, _, _, _, a, _⟩ := b
  exact a.connected e d v (by omega) (by unfold complementaryIndex; omega)
end DifferentialTopology.Handles

end

end

end OAI
