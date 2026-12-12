import OAI.Geometry.Skein.DiskReading
import OAI.Geometry.Skein.Khovanov.Resolution

/-!
Chosen diagrams supply graded link labels and signed dot actions for the ball operations. The empty
link has a nonzero unit class.
-/

/-! ## Label choice and comparison for the geometric sectors -/

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open DiskReading DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection
  PlanarDiagram PlanarDiagram.ColumnSubdivision PlanarDiagram.ColumnSubdivision.Resolution
  PlanarDiagram.ColumnSubdivision.Resolution.Framing
open EulerShift

abbrev DiagramChoice := ∀ K : FramedLink, Khovanov.Diagram K

variable (F : DiagramChoice)
namespace DiagramChoice
variable {K : FramedLink}

def ordinaryGrade {n : ℕ} {l : Fin n→ FramedLink} {K : FramedLink} (D : BallDiagram l K)
    (j : Fin n→Bidegree) :=
  outputDegree j (ballShift D)

abbrev labelGroup (K : FramedLink) := (F K).normalizedCube.homology

/-- Ordered signed movie operations in the calculated bidegrees. -/
structure BallOperations (F : DiagramChoice) where
  enclose {n : ℕ} {l : Fin n→ FramedLink} {K : FramedLink} (D : BallDiagram l K) (j : Fin n→Bidegree) : MultilinearMap ℂ (fun i => F.labelGroup (l i) (j i)) (F.labelGroup K (ordinaryGrade D j))
  reparam {L R : FramedLink} (r : LinkEquiv L R) (j : Bidegree) : F.labelGroup L j→ₗ[ℂ] F.labelGroup R j
  reparam_refl (K : FramedLink) j : reparam (LinkEquiv.refl K) j = LinearMap.id

variable (G : DiagramChoice.BallOperations F)

def labels : Skein.BallOperations where
  group L j := ModuleCat.of ℂ (F.labelGroup L j)
  qShift D := ballShift D
  enclose := G.enclose
  reparam := G.reparam

lemma euler : HasEulerShift (F.labels G) := fun _ => rfl

lemma preservesIdentity : Reparametrization.PreservesIdentity (F.labels G) := G.reparam_refl

end DiagramChoice

namespace Diagram

variable {K : FramedLink} (c : Khovanov.Diagram K) {T : Set ThreeSphere} (x : ThreeSphere)
  (m : x ∈ K.sheet.support)

abbrev Component := LinkComponent c.projection

def componentSet (p : Component c) := c.chart.f '' LinkComponent.componentSet c.projection p

lemma componentSet_sub (p : c.Component) : componentSet c p ⊆ K.sheet.support := by
  rw [← c.chart.drawing_range]; exact image_mono (LinkComponent.componentSet_sub c.projection p)

lemma cont : Continuous c.chart.f :=
  continuous_iff_continuousAt.mpr (fun _x => c.chart.f.continuousAt (c.chart.mem_source' _))

lemma componentSet_compact (p : c.Component) : IsCompact (componentSet c p) :=
  (LinkComponent.componentSet_compact c.projection p).image c.cont

lemma componentSet_pre (p : c.Component) : IsPreconnected (componentSet c p) :=
  (LinkComponent.isPreconnected c.projection p).image _ c.cont.continuousOn

lemma componentSet_nonempty (p : c.Component) : (componentSet c p).Nonempty :=
  (LinkComponent.componentSet_exists c.projection p).image _

lemma same_componentSet {x : ThreeSphere} {p q : c.Component} (e : x ∈ componentSet c p)
    (i : x ∈ componentSet c q) :
    p = q := by
  obtain ⟨x, m, rfl⟩ := e; obtain ⟨y, u, d⟩ := i; exact LinkComponent.eq_of_intersection c.projection x m (c.chart.f.injOn_source (c.chart.mem_source' y) (c.chart.mem_source' x) d ▸ u)

lemma componentSet_all : K.sheet.support = ⋃ i : c.Component, componentSet c i := by
  refine Set.Subset.antisymm ?_ (iUnion_subset (componentSet_sub c)); rw [← c.chart.drawing_range]
  rintro _ ⟨x, m, rfl⟩; obtain ⟨i, v⟩ := LinkComponent.exists_component c.projection x m; exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ v⟩
include m

def componentAt (x : ThreeSphere) (m : x ∈ K.sheet.support) : c.Component :=
  (mem_iUnion.mp (show x ∈ _ from c.componentSet_all ▸ m)).choose

lemma componentAt_mem : x ∈ c.componentSet (c.componentAt x m) := by
  unfold componentAt; exact (mem_iUnion.mp (show x ∈ _ from c.componentSet_all ▸ m)).choose_spec

lemma preconnected_subset {T : Set ThreeSphere} (t : T ⊆ K.sheet.support) (e : x ∈ T)
    (a : IsPreconnected T) :
    ∀ y ∈ T, y ∈ c.componentSet (c.componentAt x m) := by
  let i := c.componentAt x m; let S := ⋃ (z : {j : Component c//j ≠ i}), c.componentSet z
  have h : IsClosed S := isClosed_iUnion_of_finite fun z => c.componentSet_compact z|>.isClosed
  refine Topology.OrientedCurve.ArcCover.subset_of_preconnected x e (c.componentAt_mem x m) a
    (fun y v w => ?_) (fun y v k => mem_nhdsWithin_of_mem_nhds
      ((componentSet_compact ..).isClosed.isOpen_compl.mem_nhds k))
  have j : y∈ Sᶜ := by intro t; obtain ⟨q,d⟩ := mem_iUnion.mp t; exact q.prop (c.same_componentSet d w)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (h.isOpen_compl.mem_nhds j)] with k v b
  obtain ⟨j', u⟩ := mem_iUnion.mp (show k ∈ _ from c.componentSet_all ▸ t v); exact of_not_not fun n => b (mem_iUnion.mpr ⟨⟨j', fun q => n (show k ∈ c.componentSet i from q ▸ u)⟩, u⟩)

end Diagram
namespace DiagramChoice
variable {K : FramedLink}

def representative (t : (F K).Component) : (F K).projection.Node := (Quotient.exists_rep t).choose

lemma orbit_representative (t : (F K).Component) :
    orbit (F K).projection.successor (representative F t) = t :=
  (Quotient.exists_rep t).choose_spec

abbrev ComponentSigns := ∀ K, (F K).Component→Bool

def sign (s : F.ComponentSigns) (t : (F K).Component) : ℂ := if s K t then 1 else -1

lemma sign_flip (s : F.ComponentSigns) (t : (F K).Component) : F.sign s t*F.sign s t = 1 := by
  cases m : s K t <;> simp [sign, m]

variable (G : DiagramChoice.BallOperations F) (s : F.ComponentSigns)

def castGrade {i k : Bidegree} (p : i = k) : F.labelGroup K i→ₗ[ℂ] F.labelGroup K k :=
  p ▸ LinearMap.id

lemma include_cast {i k : Bidegree} (p : i = k) (x : F.labelGroup K i) :
    DirectSum.lof ℂ _ (F.labelGroup K) k (castGrade F p x) = DirectSum.lof ℂ _ _ i x := by
  cases p; rfl

lemma dotDegree_eq (j : Bidegree) : dotDegree j = j+NormalizedCube.qDot :=
  Prod.ext (add_zero _).symm rfl

open Classical in
def signedDot (K : FramedLink) (x : ThreeSphere) (j : Bidegree) :
    F.labelGroup K j→ₗ[ℂ] F.labelGroup K (dotDegree j) :=
  if p : x ∈ K.sheet.support then (let v := (F K).componentAt x p;
    F.sign s v • (castGrade F (dotDegree_eq j).symm).comp ((F K).normalizedCube.dot (selectFlag (F K).projection (representative F v)) j) ) else 0

def gl₂Dot : DotAction (F.labels G) := ⟨F.signedDot s⟩

lemma totalDot_eq_signed {x : ThreeSphere} {j : (F K).Component} (p : x ∈ (F K).componentSet j) :
    (F.gl₂Dot G s).onTotal K x = sign F s j • (F K).normalizedCube.totalDot
      (selectFlag (F K).projection (representative F j)) := by
  classical
  have Q : x ∈ K.sheet.support := ((F K).componentSet_sub j) p
  apply DirectSum.linearMap_ext ℂ; intro c; apply LinearMap.ext; intro z
  change ((F.gl₂Dot G s).onTotal K x) (includeLabel (F.labels G) K c z) =
    F.sign s j • ((F K).normalizedCube.totalDot (selectFlag (F K).projection (representative F j))
      (DirectSum.lof ℂ _ (F.labelGroup K) c z))
  rw [DotAction.onTotal_includeLabel (F.gl₂Dot G s)]
  change DirectSum.lof ℂ _ (F.labelGroup K) (dotDegree c) (F.signedDot s K x c z) =
    F.sign s j • ((F K).normalizedCube.totalDot _ _)
  unfold signedDot; rw [dite_eq_left Q, (F K).same_componentSet ((F K).componentAt_mem x Q) p]
  dsimp only
  erw [LinearMap.smul_apply, LinearMap.comp_apply, _root_.map_smul, F.include_cast,
      NormalizedCube.totalDot, DirectSum.toModule_lof]
  rfl

end DiagramChoice

end

end OAI.Geometry.Skein.Khovanov

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open DiskReading DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection
  PlanarDiagram PlanarDiagram.ColumnSubdivision PlanarDiagram.ColumnSubdivision.Resolution
  PlanarDiagram.ColumnSubdivision.Resolution.Framing
open EulerShift

namespace EmptyLink
variable (c : Khovanov.Diagram FramedLink.empty)

lemma trivialDiagram : c.chart.TrivialDiagram := by
  have u (x : DiagramSpace) : x ∉ c.chart.drawing.support := fun h => (c.chart.drawing_mem x).1 h
  refine ⟨fun _ t _ _ _ => (u _ t).elim, c.chart.regular_of_injective
      (fun _ t _ _ _ => (u _ t).elim) (fun _ t => (u _ t).elim), ?_⟩
  exact fun a t p s k => (u s (t k)).elim

lemma crossingCount_zero : crossingCount c.projection = 0 := c.crossingCount_zero (trivialDiagram c)

local notation "T"=> c.normalizedCube
local notation "C" => cube c.projection
local notation "W" => (crossingCount_zero c)

lemma resolution_eq (r : Khovanov.Resolution (crossingCount c.projection)) : r=∅ := by
  let : IsEmpty (Fin (crossingCount c.projection)) :=
    (crossingCount_zero c).symm ▸ (inferInstance : IsEmpty (Fin 0))
  exact Subsingleton.elim _ _

lemma no_ports : IsEmpty (SelectedFlag c.projection) :=
  ⟨fun x => (c.chart.drawing_mem x.val.1.val).1 (c.projection.mem _)⟩

lemma no_orbits {r : Khovanov.Resolution (crossingCount c.projection)} : IsEmpty (Orbit ((cube c.projection).permutation r)) := by let := no_ports c; infer_instance

instance : Subsingleton (Cube.State (cube c.projection)) := by
  refine ⟨fun ⟨x, v⟩ ⟨y, h⟩ => ?_⟩
  have e : x = y := (resolution_eq c _).trans (resolution_eq c _).symm; subst y
  let : IsEmpty (Orbit (Cube.permutation C x)) := no_orbits c
  exact congrArg _ (Subsingleton.elim v h)

def emptyState : Cube.State C := ⟨∅, fun _ => false⟩

lemma grade (x) : c.normalizedCube.gr x = 0 := by
  let : IsEmpty (Orbit ((cube c.projection).permutation x.fst)) := no_orbits c
  rw [NormalizedCube.no_shifts T W (c.framingShift_zero (trivialDiagram c)), OrbitLabels.degree, Finset.sum_of_isEmpty]; rfl

private lemma no_h (j : Bidegree) (e : j ≠ 0) (v : NormalizedCube.homology T j) : v = 0 :=
  NormalizedCube.zero_off_support T
    (fun h => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h; exact e (grade ..)) v

lemma homology_subsingleton (j : Bidegree) (e : j ≠ 0) :
    Subsingleton ((Diagram.normalizedCube c).homology j) :=
  ⟨fun x y => (no_h c j e x).trans (no_h c j e y).symm⟩

def unitCycle : (c.normalizedCube.cycles 0) :=
  ⟨NormalizedCube.basis C (emptyState c), grade c (emptyState c) ▸ (NormalizedCube.basisCycle T W
        (emptyState c)).property⟩

def unitClass : c.normalizedCube.homology 0 := c.normalizedCube.toClass (unitCycle c)

lemma span (x : c.normalizedCube.homology 0) : ∃ m : ℂ, x = m • unitClass c := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; use x.val (emptyState c); suffices h : (x : c.normalizedCube.cycles 0) = (x.val (emptyState c)) • unitCycle c from (congrArg (NormalizedCube.boundaries T 0).mkQ h).trans (_root_.map_smul (NormalizedCube.boundaries T 0).mkQ _ (unitCycle c))
  apply Subtype.ext; ext r : 1; change _ = x.val _ * NormalizedCube.basis _ _ _; rw [show r = (emptyState c) from Subsingleton.elim _ _]; simp [NormalizedCube.basis]

end EmptyLink

end

end OAI.Geometry.Skein.Khovanov
