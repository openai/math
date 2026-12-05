module

public import OAI.DifferentialTopology.Handles.Relabeling
public import OAI.DifferentialTopology.OrthogonalSplitting

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {E F : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open Metric

def diskRotation (a : E ≃ₗᵢ[ℝ] F) (x : unitDisk E) : unitDisk F :=
  ⟨a x, mem_closedBall_zero_iff.mpr ((a.norm_map _).le.trans x.le)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[fun_prop] lemma continuous_diskRotation (a : E ≃ₗᵢ[ℝ] F) : Continuous (diskRotation a) := by
  unfold diskRotation; fun_prop

def diskIsometry (a : E ≃ₗᵢ[ℝ] F) : unitDisk E ≃ₜ unitDisk F where
  toFun := diskRotation a
  invFun := diskRotation a.symm
  left_inv x := Subtype.ext (a.symm_apply_apply x.val)
  right_inv x := Subtype.ext (a.apply_symm_apply x.val)

def sphereHomeomorph (a : E ≃ₗᵢ[ℝ] F) : unitSphere E ≃ₜ unitSphere F where
  toFun := sphereIsometry a
  invFun := sphereIsometry a.symm
  left_inv x := sphereIsometry_symm a x
  right_inv x := symm_sphereIsometry a x
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).continuousAt

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

variable {D : Type} [Finite D] {k' h' : D → ℕ} {e : D ≃ I}

/-- Reindex the attaching family and change coordinates on each factor by an isometry. -/
def reframe (e : D ≃ I) (a : ∀ i, euclidean (k' i) ≃ₗᵢ[ℝ] euclidean (k (e i)))
    (b : ∀ i, euclidean (h' i) ≃ₗᵢ[ℝ] euclidean (h (e i)))
    (f : AttachingMaps k h X) : AttachingMaps k' h' X := fun i =>
  f (e i) ∘ Prod.map (sphereIsometry (a i)) (b i)

-- homeomorphisms in batch
variable (a : ∀ i, euclidean (k' i) ≃ₗᵢ[ℝ] euclidean (k (e i)))
         (b : ∀ i, euclidean (h' i) ≃ₗᵢ[ℝ] euclidean (h (e i)))

def reframeAttachments : attachingRegions k' h' ≃ₜ attachingRegions k h :=
  gluedHomeomorph e fun i => (sphereHomeomorph (a i)).prodCongr (diskIsometry (b i))

def reframeBlocks : handleBlocks k' h' ≃ₜ handleBlocks k h :=
  gluedHomeomorph e fun i => (diskIsometry (a i)).prodCongr (diskIsometry (b i))

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] in
lemma reframe_boundary (x : attachingRegions k' h') :
    attachingMap (reframe e a b f) x = attachingMap f (reframeAttachments a b x) := rfl

omit [CompactSpace X] [Finite I] in
lemma AdmissibleAttachingMaps.reframe (p : AdmissibleAttachingMaps f) :
    AdmissibleAttachingMaps (reframe e a b f) := by
  refine ⟨fun i z w => ?_, p.injective.comp (reframeAttachments a b).injective⟩
  exact (((inverseGerms_sphereIsometry (a i) z.1).localDiffeoAt).prodMap
    (LocalDiffeoAt.lin (b i).toContinuousLinearEquiv z.2)).join
      (p.localDiffeoAt (e i) (Prod.map (sphereIsometry (a i)) (b i) z)
        (((b i).norm_map _).le.trans w))

omit [CompactSpace X] [SmoothRetract X] in
lemma reframe_openExterior :
    openExterior (reframe e a b f) = openExterior f := by
  ext x
  refine mem_openExterior_iff (m := f) (f := reframe e a b f) (.refl X) (reframeAttachments a b) (reframe_boundary (f := f) a b) ?_ x
  intro z
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change z.2.2.val = 0 ↔ (b z.1) z.2.2.val = 0
  rw [← map_zero (b z.1), (b z.1).injective.eq_iff]

omit [Finite I] in
lemma reframe_mem_edge_iff (z : attachingRegions k h) :
    z ∈ range (attachingEdges k h) ↔ ‖z.2.2.val‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩; exact u.2.2.unit
  · intro d
    obtain ⟨i, x, y⟩ := z
    obtain ⟨t, rfl⟩ := (rim_sphereToDisk y).mpr d
    exact ⟨⟨_, x, t⟩, rfl⟩

omit [CompactSpace X] in
lemma reframe_closedExterior (p : AdmissibleAttachingMaps f) :
    closedExterior (reframe e a b f) = closedExterior f := by
  ext x
  exact mem_closedExterior_iff (p.reframe a b) p (.refl X) (reframeAttachments a b)
    (fun _ => rfl)
    (fun z => (reframe_mem_edge_iff z).trans ((reframe_mem_edge_iff _).trans
      (by exact iff_of_eq (congrArg (· = 1) ((b z.1).norm_map z.2.2.val)))).symm) x

omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.reframe (p : FramedSurgery f g c) :
    FramedSurgery (reframe e a b f) (reframe e b a g) c := by
  refine ⟨p.sourceAdmissible.reframe a b, p.targetAdmissible.reframe b a, ?_,?_,?_⟩
  · rw [reframe_openExterior]; exact p.diffeoOn
  · rw [reframe_openExterior, reframe_openExterior]; exact p.exteriorImage
  intro i x y r s
  simpa [Handles.reframe, radialCoordinates] using
    p.switchesRadialCoordinates (e i) (sphereIsometry (a i) x) (sphereIsometry (b i) y) s

lemma FramedSurgery.trace_reframe (p : FramedSurgery f g c) :
    (p.reframe a b).trace = p.trace := by
  symm
  have t := (p.reframe a b).relabel p (.refl _) (.refl _) (reframeBlocks a b)
    (reframeAttachments a b) (reframeAttachments b a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun z => by rw [reframe_closedExterior _ _ p.sourceAdmissible]; rfl) (fun _ _ => rfl)
  simpa using t

omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.reindex (p : FramedSurgery f g c) (q : D ≃ I) :
    FramedSurgery (k := k ∘ q) (h := h ∘ q) (fun i => f (q i)) (fun i => g (q i)) c :=
  p.reframe (e := q) (k' := k ∘ q) (h' := h ∘ q) (fun _ => .refl ..) (fun _ => .refl ..)

lemma FramedSurgery.reindex_trace (p : FramedSurgery f g c) (q : D ≃ I) :
    (p.reindex q).trace = p.trace :=
  p.trace_reframe (e := q) (k' := k ∘ q) (h' := h ∘ q) (fun _ => .refl ..) (fun _ => .refl ..)

end DifferentialTopology.Handles

end

end

end OAI
