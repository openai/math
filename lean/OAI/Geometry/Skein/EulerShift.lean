import OAI.Geometry.Skein.BoundaryGerm
import OAI.Topology.LinkEuler

/-!
A ball operation shifts the quantum degree by minus the Euler characteristic of its exposed surface.
This shift is additive under insertion along a framed link.
-/

/-! ## Finiteness in the actual shift calculations -/

namespace OAI.Geometry.Skein.EulerShift

open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Function _root_.Manifold _root_.Topology ContDiff
noncomputable section

open OAI.Topology.AlexanderSpanier Skein Cut Manifold.PartialDiffeomorph
  OAI.Topology.NeighborhoodRetract Reparametrization
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace AmbientSpace X]
  [ChartedSpace (Euclidean 3) Y]
  {o : Manifold.ChartOrientation AmbientSpace X} {S : Separator X Y} {A : Set X} {w : Level} {k : ℕ}
    {l : Fin k → FramedLink} {M : FramedLink}

section
variable [MetrizableSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exteriorSurface_finiteCohomology {l : I → FramedLink} (p : I → EmbeddedBall o)
    (s : FramedSubmanifold AmbientSpace X 2)
    (k : ∀ i z, z ∈ closedDisk 4 → z ≠ 0 → ∀ᶠ w in 𝓝 z, (s.frame ((p i).chart w)).comp
        ((p i).chart.tangent w) = (l i).cone.frame w)
    (a : Pairwise (Disjoint on (fun i => (p i).body)))
    (b : ∀ i, (p i).body ⊆ interior A) [Finite I]
    (c : IsCompact (s.support ∩ (A \ ⋃ i, (p i).inside)))
    (e : ∀ x : s.support, x.val ∈ A → x.val ∉ ⋃ i, (p i).body → AdaptedAt (Subtype.val ⁻¹' A) x) :
    FiniteCohomology (s.support ∩ (A \ ⋃ i, (p i).inside) : Set X) := by
  apply finiteCohomology_surface (s := s) inter_subset_left c
  intro x hx
  have hm := fun i z (w : z ∈ unitSphere 4) => (k i z (Metric.sphere_subset_closedBall w) (by rintro rfl; simp [unitSphere] at w)).self_of_nhds
  exact (adaptedAt_puncture p l hm a b x (show _ ∧ _ from hx).2 (e x hx.2.1)).congr
    (Eventually.of_forall fun y => (and_iff_right y.prop).symm)

end

def ballSurface (D : BallDiagram l M) := (D.exteriorSurface ∩ closedDisk 4)

theorem ballSurface_finiteCohomology (D : BallDiagram l M) : FiniteCohomology (ballSurface D) := by
  have e : ballSurface D = D.surface.support ∩ (closedDisk 4 \ ⋃ i, (D.ball i).inside) := by
    change (_ ∩ ((⋃ i, (D.ball i).inside)ᶜ)) ∩ _ = _; grind
  have c := (show IsCompact (ballSurface D) from D.compact_exterior); rw [e] at *
  refine exteriorSurface_finiteCohomology _ _ D.collar D.disjoint_balls
    (fun i => (D.interior i).trans (interior_maximal Metric.ball_subset_closedBall isOpen_ball)) c
    (fun x hx h => ?_)
  by_cases v : x.val ∈ disk 4
  · exact Or.inl (continuous_subtype_val.continuousAt (mem_of_superset
          (isOpen_ball.mem_nhds v) Metric.ball_subset_closedBall))
  have hu : x.val ∈ unitSphere 4 := by
    by_contra w; exact ((show x.val ∈ disk 4 ∪ unitSphere 4 from by rw [disk, unitSphere, ball_union_sphere]; exact hx)).elim v w
  have p (w : AmbientSpace) (hw : w ∈ unitSphere 4) :
      (D.surface.frame (refl AmbientSpace AmbientSpace w)).comp ((refl AmbientSpace AmbientSpace).tangent w) = M.cone.frame w := by
    rw [tangent_refl, ContinuousLinearMap.comp_id]; exact (D.outer_collar w (fun m => ne_of_lt (show dist w 0 < 1 from m) hw)).self_of_nhds
  apply (adaptedAt_ball (refl AmbientSpace AmbientSpace) (by simp) x ⟨x.val, hu⟩ rfl p).2.congr
  exact Eventually.of_forall fun y => by change _ ∈ id '' _ ↔ _; rw [image_id]; rfl

end

end OAI.Geometry.Skein.EulerShift

/-! ## Exterior q shift -/

namespace OAI.Geometry.Skein.EulerShift

open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Function _root_.Manifold _root_.Topology ContDiff
noncomputable section

open OAI.Topology.AlexanderSpanier Skein Manifold.PartialDiffeomorph
  OAI.Topology.NeighborhoodRetract

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
  {o : Manifold.ChartOrientation AmbientSpace X} {k m : ℕ} {b : Fin k → FramedLink} {M : FramedLink}

def ballShift (D : BallDiagram b M) := -(χ (ballSurface D))

def exteriorShift {X : Type} [TopologicalSpace X] (A : Set X) := -(χ A)

lemma mem_ballSurface_iff (D : BallDiagram b M) (x : ThreeSphere) :
    x.val ∈ ballSurface D ↔ x ∈ M.sheet.support := by
  have e : x.val ∉ disk 4 := fun u => ne_of_lt (show dist x.val 0 < 1 from u) x.prop
  have h := (D.outer_collar x.val e).self_of_nhds
  have hz : x.val ∈ D.surface.support ↔ x ∈ M.sheet.support := by
    rw [← FramedSubmanifold.frame_ne, h, FramedSubmanifold.frame_ne, ← FramedLink.cone_radial M 0 x, RadialCoordinates.radial_apply]; simp
  refine ⟨fun ⟨⟨l, w⟩, r⟩ => hz.mp l, fun w => ⟨⟨hz.mpr w, ?_⟩,
        Metric.sphere_subset_closedBall x.prop⟩⟩
  exact fun hx => e (iUnion_subset (fun i => (D.ball i).inside_sub.trans (D.interior i)) hx)

variable [MetrizableSpace X]

theorem shift_substitution (B : EmbeddedBall o) (D : BallDiagram b M) {A C : Set X}
    (h : IsCompact A) (t : FiniteCohomology A)
    (u : Disjoint B.inside A) (e : ∀ x : ThreeSphere, B.chart x.val ∈ A ↔ x ∈ M.sheet.support)
    (q : C = A ∪ B.chart '' ballSurface D) : exteriorShift C = exteriorShift A + ballShift D := by
  let G : ThreeSphere → X := fun x => B.chart x.val
  let s : Set X := G '' M.sheet.support
  let w := ballSurface D; let K := B.chart '' w
  have he : w ⊆ B.chart.source := inter_subset_right.trans B.disk_subset_source
  have H : A ∩ K = s := by
    ext x; constructor
    · rintro ⟨hx, z, hz, rfl⟩
      have hq := fun (e : z ∈ disk 4) => Set.disjoint_left.mp u (mem_image_of_mem B.chart e) hx
      let p : ThreeSphere := ⟨z, le_antisymm hz.2 (not_lt.mp (show ¬ dist z 0 < 1 from hq))⟩
      exact ⟨p, (mem_ballSurface_iff D p).1 hz, rfl⟩
    rintro ⟨y, l, rfl⟩; exact ⟨(e y).2 l, mem_image_of_mem _ ((mem_ballSurface_iff D y).2 l)⟩
  have a : IsCompact K := D.compact_exterior.image_of_continuousOn ((continuousOn B.chart).mono he)
  have m (x : ThreeSphere) := B.disk_subset_source (Metric.sphere_subset_closedBall x.prop)
  have l : Continuous G :=
    continuous_iff_continuousAt.mpr (fun x => (B.chart.continuousAt (m x)).comp
        continuous_subtype_val.continuousAt)
  have v (x y : ThreeSphere) (e : G x = G y) : x = y :=
    Subtype.ext (B.chart.injOn_source (m _) (m _) e)
  have p : HasEuler (A ∩ K : Set X) 0 :=
    H ▸ hasEuler_image (l.isClosedEmbedding v).isEmbedding (euler_link M.sheet M.closed.isCompact)
  have cK :=
    hasEuler_homeomorph (B.chart.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource he
        (show B.chart '' w = K from rfl)) ⟨ballSurface_finiteCohomology D, rfl⟩
  have f := (hasEuler_union h a ⟨t, rfl⟩ cK p).2
  change χ (A∪B.chart '' ballSurface D : Set X) = χ A + χ (ballSurface D) - 0 at f
  rw [exteriorShift, q, f, sub_zero]; unfold exteriorShift ballShift; abel

omit [MetrizableSpace X] in
/-- Common rim identification for exteriors. -/
theorem mem_rim_support (B : EmbeddedBall o) (s : FramedSubmanifold AmbientSpace X 2)
    (a : ∀ z ∈ closedDisk 4, z ≠ 0 → ∀ᶠ w in 𝓝 z, (s.frame (B.chart w)).comp (B.chart.tangent w) =
        M.cone.frame w)
    (z : ThreeSphere) : B.chart z.val ∈ s.support ↔ z ∈ M.sheet.support := by
  rw [← FramedLink.cone_radial M 0 z, RadialCoordinates.radial_apply, Real.exp_zero, one_smul,
      ← FramedSubmanifold.frame_ne, ← FramedSubmanifold.frame_ne]
  have e :=
    (a z.val (Metric.sphere_subset_closedBall z.prop) (ne_zero_of_mem_unit_sphere z)).self_of_nhds
  rw [← e]
  refine ⟨fun h he => h ?_, fun h he => h (by rw [he, ContinuousLinearMap.zero_comp])⟩
  apply ContinuousLinearMap.ext; intro v; obtain ⟨u, rfl⟩ := (B.chart.tangentIso (B.disk_subset_source (Metric.sphere_subset_closedBall z.prop))).surjective v
  exact DFunLike.congr_fun he u

end

end OAI.Geometry.Skein.EulerShift

/-! ## Construction of grading measure on actual blocks -/

namespace OAI.Geometry.Skein.EulerShift

open Function Set _root_.Topology TopologicalSpace Filter Metric
open scoped Function _root_.Manifold _root_.Topology ContDiff
noncomputable section

open OAI.Topology.AlexanderSpanier Skein Cut Manifold.PartialDiffeomorph Reparametrization
  Reparametrization.BoundaryLink OAI.Topology.NeighborhoodRetract
variable {X Y I J K : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X] [TopologicalSpace Y]
  [ChartedSpace (Euclidean 3) Y]
    {H : BallOperations} {S : Separator X Y} {o : Manifold.ChartOrientation AmbientSpace X}
      {l : I → FramedLink} {b : J → FramedLink}
    {x y : OptionalLink S}

def HasEulerShift (H : BallOperations) :=
  ∀ {n l L} (D : BallDiagram (n := n) l L), H.qShift D = ballShift D

end

end OAI.Geometry.Skein.EulerShift
