module

public import OAI.DifferentialTopology.Handles.TransferSurgery

/-! A geometrically canceling pair in local normal form gives a trace induced by a diffeomorphism. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {p q : ℕ} {I : Type} [Unique I]
 {f : UniformAttachingMaps I (q+1) p M} {g : UniformAttachingMaps I (p+1) q M}
variable {fx : UniformAttachingMaps I p (q+1) X} {gy : UniformAttachingMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

variable {t : ℝ} {m : ℕ}

lemma agrees_on_model_overlap
    (P : OrthogonalSplit (euclidean m) (euclidean (q+1)) (euclidean p))
    (Q : OrthogonalSplit (euclidean m) (euclidean (p+1)) (euclidean q))
    (n : 1 < m)
    (r : t ∈ Ioc (0 : ℝ) 1) :
    ∃ e : unitEuclideanSphere m ≃ₜ unitEuclideanSphere m, IsDiffeomorphism ⇑e ∧
      MatchesOnOverlap (resized t (lowerAttachment I p q)) (resized t (upperAttachment I p q))
        (overlapCoordinates P) (overlapCoordinates Q ∘ Prod.swap) (.refl _) e := by
  have a := ((lower_model (I := I) P).resize r)
  have b := ((upper_model (I := I) Q).resize r)
  obtain ⟨e, v, g⟩ := exchange_overlap_coordinates P Q n (a.sourceAdmissible.closed.inter b.sourceAdmissible.closed).isCompact (I := I)
    (fun z w => by rw [← resized_openExterior t (f := lowerAttachment I p q),← resized_openExterior t (f := upperAttachment I p q)]; exact ⟨closedExterior_subset_openExterior _ w.1, closedExterior_subset_openExterior _ w.2⟩)
  exact ⟨e, v, fun z c d => g z ⟨c, d⟩⟩

abbrev lowerSplit (p q) : OrthogonalSplit (euclidean (p+q+1)) (euclidean (q+1)) (euclidean p) :=
  splitOfDim (by simp; omega)

abbrev upperSplit (p q) : OrthogonalSplit (euclidean (p+q+1)) (euclidean (p+1)) (euclidean q) :=
  splitOfDim (by simp; omega)

variable [Nonempty Y]
lemma cancels_model {S} {r}
    (u : CollarComparison (resized t (lowerAttachment I p q)) f S r)
    (v : CollarComparison (resized t (upperAttachment I p q)) g S r)
    (o : IsOpen S)
    {d : M → X} {z : M → Y}
    (a : FramedSurgery f fx d)
    (b : FramedSurgery g gy z)
    (n : 0 < p+q)
    (m : t ∈ Ioc (0 : ℝ) 1) :
    CompositeIsDiffeomorphism a.trace.withCylinder.reverse b.trace.withCylinder := by
  let P := lowerSplit p q
  let Q := upperSplit p q
  obtain ⟨e, i, h⟩ := agrees_on_model_overlap (I := I) P Q (by omega) m
  have : Nonempty (unitEuclideanSphere (q+1)) := ⟨pole q⟩
  have : Nonempty (unitEuclideanSphere (p+1)) := ⟨pole p⟩
  exact (model_framedNormalForm.rescale_to_normal_form m).composite_diffeomorphism u v o
    ((lower_model (I := I) P).resize m)
    ((upper_model (I := I) Q).resize m) a b i h m.1

/-- Smooth cancellation of a single geometrically cancelling pair. -/
lemma GeometricCancellation.cancels [Nonempty M] {l r}
    (h : GeometricCancellation f g (.refl _) l r)
    (n : 0 < p+q)
    (a : FramedSurgery f fx u)
    (b : FramedSurgery g gy v) :
    CompositeIsDiffeomorphism a.trace.withCylinder.reverse b.trace.withCylinder := by
  obtain ⟨f, g, F, fx, gy, u, v, c, d, ch, dh⟩ := h.normalize_pair a b
  obtain ⟨s, q, w⟩ := exists_scale F
  obtain ⟨t, m⟩ := nonempty_Ioo.mpr q.1
  have k : t ∈ Ioc (0 : ℝ) 1 := ⟨m.1, m.2.le.trans q.2⟩
  change FramedNormalForm f g s at w
  obtain ⟨_, _, o, F, G⟩ := w.exists_collar_comparison c.sourceAdmissible d.sourceAdmissible q.2 m
  have y := cancels_model F G o (c.resize k) (d.resize k) n k
  rwa [c.resize_withCylinder k, d.resize_withCylinder k, ch, dh] at y
end DifferentialTopology.Handles

end

end

end OAI
