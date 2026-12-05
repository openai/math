module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.SphereArcs

/-! Construction of framed Whitney neighborhoods from a pairing of intersection points. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma orientationSign_rebase {f : X → Y} {x : X}
 (u:Orientation X E)(v:Orientation Y E){A:F→L[ℝ] E}(i:A.IsInvertible)(p:LocalDiffeoAt f x) :
 orientationSign (u.rebase i) (v.rebase i) f x = orientationSign u v f x := by
 obtain ⟨B, L, t⟩ := (u.rebase i).exists_frame x
 rw [orientationSign_eq _ _ p t, orientationSign_eq u v p (t.rebase i.inverse)]
 rfl

end DifferentialTopology
namespace DifferentialTopology.Handles.WhitneyDisk

theorem nonempty_invertible_map : Nonempty ↥({L:complexTwoSpace→L[ℝ] planePair | L.IsInvertible}):=by
 let I:ℂ ≃ₗᵢ[ℝ] euclidean 2 := linearIsometryOfDim (by simp[Complex.finrank_real_complex])
 let R := iso_iso I.toContinuousLinearEquiv
 exact ⟨_, iso_product R R⟩

variable {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I N : Type} [Finite I] [DecidableEq I]
 {l p : FramedTwoSpheres I M} {D : I → M → twoSphere}
 {f g : N → I} {x y : intersectionIndex I N → twoSphere}
 {F G : N → ℂ → twoSphere}
    (m : AlgebraicallyDual l p D)
    (k : IntersectionPairing l p D f g x y)
    (b : Orientation M planePair)

include m k
omit [CompactSpace M] [Finite I] in
lemma exists_crossing_coordinates (U : DisjointCharts f x F) (V : DisjointCharts g y G)
  {L:complexTwoSpace→L[ℝ] planePair}(i:L.IsInvertible)
  (n : N) (s : Bool) :
  let P := Prod.map (F n) (G n)
  let z := (signedEndpoint s, signedEndpoint s)
  ∃ q : complexTwoSpace → M, LocalDiffeoAt q z ∧
      (∀ w, q (w, z.2) = embeddedArcs l f F n w) ∧
      (∀ w, q (z.1, w) = embeddedArcs p g G n w) ∧
      orientationSign standardOrientation (b.rebase i) q z =
        orientationSign standardOrientation (productOrientation.rebase i) P z * (attachmentSign b l (f n) * intersectionSign (I := I) (.inr (n, s))) := by

  intro P z
  obtain ⟨H, a, u, v, w⟩ := m.local_orientation_formula k b (.inr (n, s))
  have d : LocalDiffeoAt P z :=
     ((U.diffeoOn n).localDiffeoAt z.1 trivial).prodMap ((V.diffeoOn n).localDiffeoAt z.2 trivial)
  have e : P z = (x (.inr (n, s)), y (.inr (n, s))) :=
     Prod.ext (U.endpoints n s) (V.endpoints n s)

  have A : LocalDiffeoAt H (P z) := by rw [e]; exact a
  refine ⟨H ∘ P, d.join A, fun t =>?_, fun t =>?_,?_⟩
  · change H (_, G n (signedEndpoint s)) = _
    rw [V.endpoints, u]; rfl
  · change H (F n (signedEndpoint s), _) = _
    rw [U.endpoints, v]; rfl
  rw [orientationSign_join standardOrientation (productOrientation.rebase i) (b.rebase i) d A,
       orientationSign_rebase _ _ _ A, e, w]; rfl

include b
variable [Finite N]

omit [CompactSpace M] [Finite I] [Finite N] in
lemma boundaryFraming_of_placement (U : DisjointCharts f x F) (V : DisjointCharts g y G)
    (n : N) :
    ∃ j, BoundaryFraming (embeddedArcs l f F n) (embeddedArcs p g G n) j := by

 obtain ⟨⟨L, i⟩⟩ := nonempty_invertible_map
 choose q a d e u using exists_crossing_coordinates m k b U V (show L.IsInvertible from i) n
 obtain ⟨_, z⟩ := U.exists_arc_thickening m.leftAdmissible n; obtain ⟨_, t⟩ := V.exists_arc_thickening m.rightAdmissible n
 refine exists_boundaryFraming z t (fun s => ⟨a s, d s, e s⟩) (b.rebase i) ?_
 have h :∀ r ∈ univ, LocalDiffeoAt (Prod.map (F n) (G n)) r := fun _ _ =>
    ((U.diffeoOn _).localDiffeoAt _ trivial).prodMap ((V.diffeoOn _).localDiffeoAt _ trivial)
 rw [u true, u false,
    orientationSign_constant_on standardOrientation (productOrientation.rebase i) isPreconnected_univ h
      (mem_univ (signedEndpoint true, signedEndpoint true)) (mem_univ (signedEndpoint false, signedEndpoint false))]
 simp [intersectionSign]

abbrev distinguishedPoints {I M N : Type}[TopologicalSpace M][SmoothRetract M]
    (l : FramedTwoSpheres I M) (x : intersectionIndex I N → twoSphere) := distinguishedIntersections l (x ∘ Sum.inl)

omit m b [Finite N] [DecidableEq I] [Finite I] [CompactSpace M] in
lemma distinguishedPoints_eq : distinguishedPoints l x = distinguishedPoints p y := by
 unfold distinguishedPoints distinguishedIntersections
 rw [show (fun i => coreSphere l i ((x ∘ Sum.inl) i)) = (fun i => coreSphere p i ((y ∘ Sum.inl) i)) from
    funext fun i => k.intersection_eq (.inl i)]

omit [CompactSpace M] in
lemma exists_whitneyNeighborhood :∃ J : N → complexTwoSpace → M, WhitneyNeighborhood
    (coreImages l) (coreImages p) (distinguishedPoints l x) J := by
 have s : intersectionPoint l f x = intersectionPoint p g y := funext k.intersection_eq
 obtain ⟨G, V⟩ := exists_charts_of_injective (show Injective (intersectionPoint p g y) from k.injective)
 obtain ⟨F, U⟩ := exists_charts_of_injective (show Injective (intersectionPoint l f x) from s.symm ▸ k.injective)
 choose J a using boundaryFraming_of_placement m k b U V
 have h : coreImages l ∩ coreImages p ⊆ range (intersectionPoint l f x) := by rw[s]; exact k.exhaustive

 refine ⟨_, whitneyNeighborhood_of_arcs a m.leftAdmissible.isCompact_coreImages.isClosed m.rightAdmissible.isCompact_coreImages.isClosed (distinguishedIntersections_closed _ _)
    (U.family_of_embeddedArcs m.leftAdmissible h Subset.rfl)
    (V.family_of_embeddedArcs m.rightAdmissible ((inter_comm ..).le.trans k.exhaustive) (distinguishedPoints_eq k).le)
    (distinguished_or_endpoint U h)⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
