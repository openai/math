import OAI.Geometry.ExoticSphere.Lattice.DoubleCover
import OAI.Geometry.Manifold.TorusMatching

/-!
Removing the three moving disks and a disk at infinity gives a bundle of four-holed spheres. The
horizontal face lies over the three base cuffs and the vertical face consists of the fiber cuffs.
-/

/-! The family bundle is in the restricted product of the collared base P and the one-point
sphere `Manifold.Surface.RiemannSphere`. -/

namespace OAI.Geometry.ExoticSphere.Lattice

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters
noncomputable section

abbrev pantsBody := pants.collaredSurface

abbrev epsilon : ℝ := 1/1000000

abbrev punctureDisk := CollarWidth.round epsilon (by norm_num [epsilon])

abbrev infinityDisk := CollarWidth.round (1/16) (by norm_num)

def doubleDisks : Manifold.PuncturedBundle.DiskFamily collaredCover chartRadius :=
  RoundDisks.finiteFamily collaredCover (R := punctureDisk) (f := coverCenter)
    ⟨continuous_coverCenter, coverCenter_smooth_interior, coverCenter_collar⟩ (by
  intro y z h e
  apply Pants.RoundDisk.disjoint_affine
  change project y = project z at h
  rcases (project_eq_iff _ _).1 h with a|a; exact (e (coverCoord_closedEmbedding.injective a)).elim
  refine le_trans (b := PunctureCenters.gap) ?_ ?_; swap
  · change PunctureCenters.gap ≤ ‖doubleCenter (coverCoord y)-doubleCenter (coverCoord z)‖; rw [show coverCoord z = -coverCoord y from by rw [a, neg_neg]]
    exact (separated (coverCoord_overPants y)).2
  dsimp only [gap, punctureDisk, CollarWidth.round, epsilon, chartRadius]; norm_num)

def identityCover : CollaredCover pantsBody pantsBody := CollaredCover.id _

def singleDisk : Manifold.PuncturedBundle.DiskFamily identityCover chartRadius :=
  RoundDisks.finiteFamily identityCover (R := punctureDisk) (f := baseCenter)
    ⟨continuous_baseCenter, baseCenter_smooth_interior, baseCenter_collar⟩
    (fun _ _ h k => False.elim (k h))

def infinityFamily : Manifold.PuncturedBundle.DiskFamily identityCover chartRadius :=
  RoundDisks.infinityFamily infinityDisk pantsBody

lemma disjoint_infinity (p : ℂ) (k : ‖p‖ ≤ 6) :
    Disjoint (range (punctureDisk.affineChart p).map) (range infinityDisk.infinityChart.map) :=
  punctureDisk.disjoint_affine_infinity infinityDisk p (calc
    _ ≤ _ := add_le_add_left k _
    _ ≤ _ := by dsimp only [punctureDisk,infinityDisk,CollarWidth.round,chartRadius,epsilon]; norm_num)

lemma disjoint_single_infinity :
    Disjoint (range singleDisk.embedding) (range infinityFamily.embedding) := by
  apply disjoint_left.mpr; rintro x ⟨⟨a, b⟩, e⟩ ⟨⟨w, t⟩, rfl⟩
  exact disjoint_left.mp (disjoint_infinity (baseCenter a)
      (le_trans (norm_singleCenter_le (baseCoord_mem a)) (by norm_num)))
    (mem_range_self b) ⟨_, (congrArg Prod.snd e).symm⟩

lemma disjoint_double_single :
    Disjoint (range doubleDisks.embedding) (range singleDisk.embedding) := by
  apply disjoint_left.mpr; rintro x ⟨⟨a, b⟩, e⟩ ⟨⟨w, t⟩, rfl⟩
  obtain rfl : project a = w := congrArg Prod.fst e
  have k := punctureDisk.disjoint_affine punctureDisk (coverCenter a) (baseCenter (project a)) (by
    apply le_trans _ (show PunctureCenters.gap ≤ _ from ?_)
    · dsimp only [gap, punctureDisk, CollarWidth.round, epsilon, chartRadius]; norm_num
    rw [baseCenter, project_coord]; exact (separated (coverCoord_overPants a)).1)
  exact disjoint_left.mp k (mem_range_self b) ⟨_, (congrArg Prod.snd e).symm⟩

lemma disjoint_double_infinity :
    Disjoint (range doubleDisks.embedding) (range infinityFamily.embedding) := by
  apply disjoint_left.mpr; rintro x ⟨⟨a, b⟩, e⟩ ⟨⟨w, t⟩, rfl⟩
  exact disjoint_left.mp (disjoint_infinity _ (norm_doubleCenter_le (coverCoord_overPants a)))
    (mem_range_self b) ⟨_, (congrArg Prod.snd e).symm⟩

abbrev coveringBody := fourHoledSphere.collaredSurface.sum (pantsBody.sum pantsBody)

abbrev covering : CollaredCover pantsBody coveringBody :=
  collaredCover.sum (identityCover.sum identityCover)

lemma range_single_infinity :
    range (singleDisk.sum infinityFamily disjoint_single_infinity).embedding ⊆
      range singleDisk.embedding ∪ range infinityFamily.embedding := by
  rintro x ⟨⟨x|y,a⟩,rfl⟩
  · exact Or.inl ⟨(x, a), rfl⟩
  exact Or.inr ⟨(y, a), rfl⟩

def diskFamily : Manifold.PuncturedBundle.DiskFamily covering chartRadius :=
  doubleDisks.sum (singleDisk.sum infinityFamily disjoint_single_infinity)
    ((disjoint_union_right.2 ⟨disjoint_double_single, disjoint_double_infinity⟩).mono_right
      range_single_infinity)

abbrev CoveringSurface : Type := fourHoledSphere.complement ⊕ (pants.complement ⊕ pants.complement)

abbrev coveringBoundary := coverBoundary.sum (baseBoundary.sum baseBoundary)

abbrev ports := smoothCircle.prod coveringBoundary

instance : CompactSpace (DiskFamily.boundaryCircles (Fin 4)).X :=
  inferInstanceAs (CompactSpace (Fin 4 × Circle))

instance : CompactSpace (DiskFamily.boundaryCircles (Fin 3)).X :=
  inferInstanceAs (CompactSpace (Fin 3 × Circle))

instance : CompactSpace coveringBoundary.X :=
  inferInstanceAs (CompactSpace (coverBoundary.X ⊕ ((Fin 3 × Circle) ⊕ baseBoundary.X)))

instance : T2Space coveringBoundary.X :=
  inferInstanceAs (T2Space ((Fin 4 × Circle) ⊕ ((Fin 3×Circle) ⊕ (Fin 3×Circle))))

instance : T2Space baseBoundary.X := inferInstanceAs (T2Space (Fin 3 × Circle))

def vertical : CollaredManifold (Circle × CoveringSurface) ports :=
  coveringBody.prodLeft smoothCircle

def horizontal : CollaredManifold diskFamily.boundaryExterior ports := diskFamily.baseFace diskWidth

def corner : Corner diskFamily.exterior vertical horizontal := diskFamily.corner diskWidth

abbrev Exterior : Type := diskFamily.exterior

end

end OAI.Geometry.ExoticSphere.Lattice

/-!
## Physical coordinates

Using the actual fibres of the punctured disk family.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
noncomputable section
open Sum (inl inr)

abbrev Ambient := baseBoundary.X × RiemannSphere

abbrev ambientAtlas := baseBoundary.atlas.prod smoothStructure

abbrev CirclePlane := Circle × ℂ

abbrev circlePlaneAtlas := circleStructure.prod planeStructure

abbrev collarData : OneSidedRegion ports.X diskFamily.boundaryExterior :=
  DiskExterior.collarData diskWidth diskFamily.boundaryEmbedding diskFamily.boundary_openEmbedding

lemma bicollar_local : (ports.atlas.prod bandAtlas).LocalDiffeo ambientAtlas collarData.tube := by
  exact SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod (SmoothStructure.prodComm circleStructure coveringBoundary.atlas).isLocalDiffeomorph bandAtlas.id_local) (SmoothStructure.prodAssoc coveringBoundary.atlas circleStructure bandAtlas).isLocalDiffeomorph)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod coveringBoundary.atlas.id_local diskWidth.annulusChart_local) diskFamily.boundary_local)

theorem mem_exterior (x : pants.complement) (y : RiemannSphere) : (x, y) ∈ diskFamily.exterior ↔
    (∀ w, project w = x → y ∉ (punctureDisk.affineChart (coverCenter w)).openImage) ∧ y ∉
      (punctureDisk.affineChart (baseCenter x)).openImage ∧ y ∉
      infinityDisk.infinityChart.openImage := by
  constructor
  · intro h
    constructor
    · rintro w K ⟨z, i, e⟩; exact h ⟨(inl w, z), ⟨mem_univ _, i⟩, Prod.ext K e⟩
    constructor
    · rintro ⟨z, i, e⟩; exact h ⟨(inr (inl x), z), ⟨mem_univ _, i⟩, Prod.ext rfl e⟩
    rintro ⟨z, i, e⟩; exact h ⟨(inr (inr x), z), ⟨mem_univ _, i⟩, Prod.ext rfl e⟩
  rintro ⟨a, b, c⟩ ⟨⟨w, z⟩, ⟨-, H⟩, k⟩
  obtain ⟨k, l⟩ := Prod.mk.inj k
  rcases w with w|(w|w)
  · exact a w k ⟨_, H, l⟩
  · obtain rfl : w = x := k; exact b ⟨_, H, l⟩
  exact c ⟨_, H, l⟩

lemma infinity_notMem (x : pants.complement) : (x, infty) ∉ diskFamily.exterior :=
  fun k => ((mem_exterior ..).mp k).2.2 infinityDisk.infty_mem_openImage

lemma mem_exterior_plane (x : pants.complement) (v : ℂ) : (x, ofComplex v) ∈ diskFamily.exterior ↔
    (∀ w, project w = x → epsilon ≤ ‖v-coverCenter w‖) ∧ epsilon ≤ ‖v-baseCenter x‖ ∧ ‖v‖ ≤ 16 := by
  rw [mem_exterior]; simp_rw [Pants.RoundDisk.mem_affine_openImage, Pants.RoundDisk.mem_infinity_openImage, not_lt]; exact (show infinityDisk.scale⁻¹ = 16 by dsimp only [infinityDisk, CollarWidth.round]; norm_num) ▸ .rfl

-- Height over the slots.
abbrev Port := Fin 4 ⊕ (Fin 3 ⊕ Fin 3)

abbrev doublePort : Fin 4 → Port := Sum.inl

abbrev singlePort : Fin 3 → Port := inr ∘ inl

abbrev infinityPort : Fin 3 → Port := inr ∘ inr

def boundaryCircle (i : Port) (v : Circle) : coveringBoundary.X :=
  Sum.elim (fun i : Fin 4 => inl (i, v))
    (Sum.elim (fun i => inr (inl (i, v))) (fun i => inr (inr (i, v)))) i

lemma boundaryCircle_local (i : Port) :
    circleStructure.LocalDiffeo coveringBoundary.atlas (boundaryCircle i) := by
  cases i
  · exact SmoothStructure.LocalDiffeo.comp (DiscreteProduct.includeFiber_local circleStructure _)
      (SmoothStructure.localDiffeo_inl coverBoundary.atlas
        (baseBoundary.atlas.sum baseBoundary.atlas))
  rename_i i; cases i
  · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
        (DiscreteProduct.includeFiber_local circleStructure _)
        (SmoothStructure.localDiffeo_inl baseBoundary.atlas baseBoundary.atlas))
      (SmoothStructure.localDiffeo_inr coverBoundary.atlas (baseBoundary.atlas.sum baseBoundary.atlas))
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
      (DiscreteProduct.includeFiber_local circleStructure _)
      (SmoothStructure.localDiffeo_inr baseBoundary.atlas baseBoundary.atlas))
    (SmoothStructure.localDiffeo_inr coverBoundary.atlas (baseBoundary.atlas.sum baseBoundary.atlas))

private lemma boundaryCircle_injective {x y : Port} {v u : Circle}
    (h : boundaryCircle x v = boundaryCircle y u) :
    x = y ∧ v = u := by
  rcases x with x|(x|x) <;> rcases y with y|(y|y) <;> try contradiction
  all_goals change Sum.elim _ _ _ = Sum.elim _ _ _ at h
  all_goals first
    | solve | cases h
    | obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl_injective h); exact ⟨rfl,rfl⟩
    | obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl_injective (Sum.inr_injective h)); exact ⟨rfl,rfl⟩
    | obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr_injective (Sum.inr_injective h)); exact ⟨rfl,rfl⟩

-- First angular coordinate measured as meridian V.
def parametrization : Parametrization ports Port := by
  refine Parametrization.install (fun i w => (w.1, boundaryCircle i w.2))
    (fun i => SmoothStructure.LocalDiffeo.prod circleStructure.id_local (boundaryCircle_local i)) ?_
    ?_
  · intro i j x y k; obtain ⟨h, k⟩ := Prod.mk.inj k; obtain ⟨p, q⟩ := boundaryCircle_injective k; exact Prod.ext p (Prod.ext h q)
  rintro ⟨x,y⟩; rcases y with ⟨i,v⟩|(⟨i,v⟩|⟨i,v⟩)
  · exact ⟨inl i, (x, v), rfl⟩
  · exact ⟨inr (inl i), (x, v), rfl⟩
  exact ⟨inr (inr i), (x, v), rfl⟩

def baseIndex : Port → Fin 3 := Sum.elim boundaryIndex (Sum.elim id id)

def baseAngle (i : Port) (v : Manifold.TorusModel.Torus) : Circle :=
  (show Fin 3 × Circle from covering.boundaryMap (boundaryCircle i v.2)).2

def planeChart (i : Fin 3) (v : CirclePlane) : Ambient := ((i, v.1), ofComplex v.2)

lemma planeChart_openEmbedding (i : Fin 3) : IsOpenEmbedding (planeChart i) :=
  (DiscreteProduct.isOpenEmbedding_includeFiber i).prodMap isOpenEmbedding_ofComplex

lemma planeChart_local (i : Fin 3) : circlePlaneAtlas.LocalDiffeo ambientAtlas (planeChart i) :=
  SmoothStructure.LocalDiffeo.prod (DiscreteProduct.includeFiber_local circleStructure i)
    localDiffeomorph_ofComplex

def finiteCoord (x : ℂ) (v : Circle) (t : Band) := x + epsilon • thickness.outward (v, t)

def infinityCoord (v : Circle) (t : Band) := ((1/16 : ℝ) • thickness.outward (v, t))⁻¹

def portChart (i : Port) (v : Manifold.TorusModel.Torus) (t : Band) : CirclePlane := (baseAngle i v,
  Sum.elim (fun j => finiteCoord (coverCenter (coverCollar j v.2 0)) v.1 t)
   (Sum.elim (fun j => finiteCoord (baseCenter (baseCollar j v.2 0)) v.1 t) (fun (_ : Fin 3) => infinityCoord v.1 t)) i)

lemma bicollar_apply (i v t) :
    collarData.tube (parametrization.chart i v, t) = planeChart (baseIndex i)
      (portChart i v t) := by
  rcases i with i|(i|i); rfl; rfl
  change ((i, v.2), ofReciprocal (infinityDisk.affineEquiv 0 (thickness.outward (v.1, t)))) =
    ((i, v.2), ofComplex (infinityCoord v.1 t))
  have H :
      infinityDisk.affineEquiv 0 (thickness.outward (v.1, t)) = (1/16 : ℝ) • thickness.outward
        (v.1, t) := zero_add _
  rw [H, ofReciprocal_eq_ofComplex_inv]; rfl; exact smul_ne_zero (by norm_num) (logPolar_ne_zero _)

end

end OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

namespace OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
noncomputable section
open Sum (inl inr)
variable {i : Fin 3} {n : ℕ}

structure PortIndexing (i : Fin 3) (n : ℕ) where
  port : Fin n → Port
  injective : Injective port
  baseIndex_eq x : baseIndex (port x) = i
  surjective : ∀ x, baseIndex x = i → ∃ k, port k = x

def region (i : Fin 3) : Set CirclePlane := planeChart i ⁻¹' diskFamily.boundaryExterior

namespace PortIndexing
variable (P : PortIndexing i n)

def boundaryMap (x : Fin n × Manifold.TorusModel.Torus) := parametrization.chart (P.port x.1) x.2

def collarChart (x : (Fin n × Manifold.TorusModel.Torus) × Band) :=
  portChart (P.port x.1.1) x.1.2 x.2

lemma boundaryMap_local : (tori (Fin n)).atlas.LocalDiffeo ports.atlas P.boundaryMap :=
  DiscreteProduct.local_of_fibers torusAtlas ports.atlas (fun j => parametrization.chart_local
      (P.port j))

lemma realizes :
    (Parametrization.copies _).Realizes parametrization (ComponentMap.reindex P.port)
      P.boundaryMap := ⟨fun x t =>
  congrArg (parametrization.chart (P.port x)) (TorusMatrix.one_act t).symm⟩

lemma boundaryMap_openEmbedding : IsOpenEmbedding P.boundaryMap :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding P.boundaryMap_local (P.realizes.injective P.injective)

lemma planeChart_eq_iff {v w i j} : planeChart i v = planeChart j w ↔ i = j ∧ v = w := by
  constructor
  · intro h; obtain ⟨k, l⟩ := Prod.mk.inj h; obtain ⟨e, f⟩ := Prod.mk.inj k; exact ⟨e, Prod.ext f (isOpenEmbedding_ofComplex.injective l)⟩
  rintro ⟨rfl, rfl⟩; rfl

lemma pullbackCollar : collarData.Pullback (planeChart i) P.boundaryMap P.collarChart := by
  constructor
  · exact planeChart_openEmbedding i
  · exact P.boundaryMap_openEmbedding
  · intro w t; exact ((bicollar_apply (P.port w.1) w.2 t).trans (by rw [P.baseIndex_eq]; rfl)).symm
  · intro x k; obtain ⟨u, v, rfl⟩ := parametrization.chart_cover x; obtain ⟨w, k⟩ := k
    rw [bicollar_apply] at k; obtain ⟨j, rfl⟩ := P.surjective u (planeChart_eq_iff.mp k).1.symm; exact ⟨(j, v), rfl⟩

def body : CollaredManifold (region i) (tori (Fin n)) :=
  OneSidedRegion.manifold (T := tori (Fin n)) P.pullbackCollar.region circlePlaneAtlas
      (P.pullbackCollar.tube_local (planeChart_local _) P.boundaryMap_local bicollar_local)

def inclusion (x : region i) : diskFamily.boundaryExterior := P.pullbackCollar.project x

end PortIndexing

def portsA : PortIndexing A 3 := {
  port := ![doublePort portA, singlePort A, infinityPort A]
  injective := let f := ![doublePort portA, singlePort A, infinityPort A]; @fun i j => (show ∀ i j, f i = f j → i = j from by decide) i j
  baseIndex_eq := by decide
  surjective := by decide }

def portsB : PortIndexing B 3 := {
  port := ![doublePort portB, singlePort B, infinityPort B]
  injective := let f := ![doublePort portB, singlePort B, infinityPort B]; @fun i j => (show ∀ i j, f i = f j → i = j from by decide) i j
  baseIndex_eq := by decide
  surjective := by decide }

def portsC : PortIndexing C 4 := {
  port := ![doublePort portPlus, doublePort portMinus, singlePort C, infinityPort C]
  injective := let f := ![doublePort portPlus, doublePort portMinus, singlePort C, infinityPort C]; @fun i j => (show ∀ i j, f i = f j → i = j from by decide) i j
  baseIndex_eq := by decide
  surjective := by decide }

def component (x : Ambient) : Fin 3 := (show Fin 3 × Circle from x.1).1

lemma component_continuous : Continuous component :=
  continuous_fst.comp (continuous_fst (X := Fin 3 × Circle) (Y := RiemannSphere))

lemma fiber_ne_infinity (x : diskFamily.boundaryExterior) : x.val.2 ≠ infty := by
  have k := (diskFamily.collar_mem_iff (t := 0) (u := x.val.2) (p := x.val.1)).mpr x.2
  intro e; rw [e] at k; exact HorizontalFace.infinity_notMem _ k

lemma mem_range_planeChart (i : Fin 3) (x : diskFamily.boundaryExterior) :
    x.val ∈ range (planeChart i) ↔ component x.val = i := by
  constructor
  · intro k; obtain ⟨u, e⟩ := k; rw [← e]; rfl
  let z := (show Fin 3 × Circle from x.val.1)
  exact fun e => ⟨(z.2, affineCoord x.val.2), Prod.ext (Prod.ext e.symm rfl)
      (ofComplex_affineCoord (fiber_ne_infinity x))⟩

namespace PortIndexing
variable (P : PortIndexing i n)

lemma mem_range_inclusion (x) : x ∈ range P.inclusion ↔ component x.val = i :=
  (P.pullbackCollar.mem_range_project x).trans (mem_range_planeChart i x)

lemma inclusion_closedEmbedding : IsClosedEmbedding P.inclusion := by
  refine P.pullbackCollar.isClosedEmbedding_project ?_
  rw [show Subtype.val ⁻¹' range (planeChart i) = (component ∘ Subtype.val) ⁻¹'
      ({i} : Set (Fin 3)) from ext (mem_range_planeChart i)]
  exact isClosed_singleton.preimage (component_continuous.comp continuous_subtype_val)
include P
lemma compact : CompactSpace (region i) := P.inclusion_closedEmbedding.compactSpace

end PortIndexing

instance : CompactSpace (region i) := by
  fin_cases i
  · exact PortIndexing.compact portsB
  · exact PortIndexing.compact portsC
  exact PortIndexing.compact portsA

end

end OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

namespace OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
noncomputable section
variable (u v : Circle) (y : ℂ) (t : Band)

def centerA (u : Circle) := (4 : ℝ) • (↑(u⁻¹) : ℂ)

def centerB (u : Circle) := radiusB • (u : ℂ)

def centerQ (u : Circle) := 1 + radiusC • (u : ℂ)

def centerY (u : Circle) := 1 - radiusC • (u : ℂ)

def regionA : Set CirclePlane := {x | epsilon ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 16 ∧ ∀ u : Circle, circleSquare u = x.1 → epsilon ≤ ‖x.2-centerA u‖ }

def regionB : Set CirclePlane := {x | epsilon ≤ ‖x.2-1‖ ∧ ‖x.2‖ ≤ 16 ∧ ∀ u : Circle, circleSquare u = x.1 → epsilon ≤ ‖x.2-centerB u‖ }

def regionC : Set CirclePlane := {x | epsilon ≤ ‖x.2-centerY x.1‖ ∧ ‖x.2‖ ≤ 16 ∧ epsilon ≤ ‖x.2- (-1)‖ ∧ epsilon ≤ ‖x.2-centerQ x.1‖ }

private lemma mem_region (u v i) :
    (u, v) ∈ region i ↔ (epsilon ≤ ‖v-baseCenter (baseCollar i u 0)‖ ∧ ‖v‖ ≤ 16) ∧
    ∀ (j : Fin 4) (a : Circle), boundaryMap (j, a) = (i, u) → epsilon ≤ ‖v-coverCenter
      (coverCollar j a 0)‖ := by
  rw [show (u, v) ∈ region i ↔ (baseCollar i u 0, ofComplex v) ∈
      diskFamily.exterior from diskFamily.collar_mem_iff.symm, mem_exterior_plane, and_comm]
  apply and_congr_right
  intro h; constructor
  · intro P j a k; apply P _; exact (project_collar (j, a) 0).trans (congrArg pantsBody.collar.boundary k)
  intro P x f
  obtain ⟨⟨j, a⟩, e⟩ := preimage_collar _ (i, u) 0 f
  rw [e]; exact P j a (pantsBody.collar.isClosedEmbedding_boundary.injective ((project_collar (j, a) 0).symm.trans (by rw [← e]; exact f)))

theorem region_A : region A = regionA := by
  ext ⟨x, y⟩; rw [mem_region, baseCenter_A, sub_zero]
  change (_ ∧ _) ↔ _ ∧ _ ∧ _; rw [← and_assoc]; apply and_congr_right; intro h
  constructor
  · intro P u k; rw [show centerA u = _ from (coverCenter_A u 0).symm]; exact P portA u (Prod.ext rfl k)
  intro P i u k; fin_cases i
  · exact False.elim ((show B ≠ A by decide) (Prod.mk.inj k).1)
  · exact False.elim ((show C ≠ A by decide) (Prod.mk.inj k).1)
  · exact False.elim ((show C ≠ A by decide) (Prod.mk.inj k).1)
  exact (coverCenter_A u 0).symm ▸ (show epsilon ≤ ‖y-centerA u‖ from P u (Prod.mk.inj k).2)

theorem region_B : region B = regionB := by
  ext ⟨x, y⟩; rw [mem_region, baseCenter_B]; change (_ ∧ _) ↔ _ ∧ _ ∧ _; rw [← and_assoc]; apply and_congr_right; intro h
  constructor
  · intro P u k; rw [show centerB u = _ from (coverCenter_B u 0).symm]; exact P portB u (Prod.ext rfl k)
  intro P i u k; fin_cases i
  · exact (coverCenter_B u 0).symm ▸ (show epsilon ≤ ‖y-centerB u‖ from P u (Prod.mk.inj k).2)
  · exact False.elim ((show C ≠ B by decide) (Prod.mk.inj k).1)
  · exact False.elim ((show C ≠ B by decide) (Prod.mk.inj k).1)
  exact False.elim ((show A ≠ B by decide) (Prod.mk.inj k).1)

lemma region_C : region C = regionC := by
  ext ⟨x, y⟩; rw [mem_region, baseCenter_C]; change (_ ∧ _) ↔ _ ∧ _ ∧ _; rw [← and_assoc]; apply and_congr_right; intro h
  constructor
  · intro P; change epsilon ≤ ‖y- -1‖ ∧ epsilon ≤ ‖y-centerQ x‖
    refine ⟨?_, ?_⟩
    · rw [← coverCenter_neg x 0]; exact P portMinus x rfl
    rw [show centerQ x = _ from (coverCenter_pos x 0).symm]; exact P portPlus x rfl
  rintro ⟨I, J⟩ i u k; fin_cases i
  · exact False.elim ((show B ≠ C by decide) (Prod.mk.inj k).1)
  · obtain rfl : u = x := (Prod.mk.inj k).2; exact (coverCenter_pos u 0).symm ▸ J
  · exact (coverCenter_neg u 0).symm ▸ I
  exact False.elim ((show A ≠ C by decide) (Prod.mk.inj k).1)

lemma portChart_double (j : Fin 4) (x : Manifold.TorusModel.Torus) :
    portChart (doublePort j) x t = ((boundaryMap (j, x.2)).2,
        finiteCoord (coverCenter (coverCollar j x.2 0)) x.1 t) := rfl

lemma portChart_single (j : Fin 3) (x : Manifold.TorusModel.Torus) :
    portChart (singlePort j) x t = (x.2, finiteCoord (baseCenter (baseCollar j x.2 0)) x.1 t) := rfl

lemma collarA_double (x : Manifold.TorusModel.Torus) :
    portsA.collarChart ((0, x), t) = (circleSquare x.2, finiteCoord (centerA x.2) x.1 t) :=
  (portChart_double t portA x).trans (congrArg (fun a => (circleSquare x.2, finiteCoord a x.1 t))
      (coverCenter_A x.2 0))

lemma collarA_zero (x : Manifold.TorusModel.Torus) :
    portsA.collarChart ((1, x), t) = (x.2, finiteCoord 0 x.1 t) :=
  (portChart_single t _ x).trans (congrArg (fun a => (x.2, finiteCoord a x.1 t))
      (baseCenter_A x.2 0))

lemma collarA_infinity (x : Manifold.TorusModel.Torus) :
    portsA.collarChart ((2, x), t) = (x.2, infinityCoord x.1 t) := rfl

lemma collarB_double (x : Manifold.TorusModel.Torus) :
    portsB.collarChart ((0, x), t) = (circleSquare x.2, finiteCoord (centerB x.2) x.1 t) :=
  (portChart_double t portB x).trans (congrArg (fun a => (circleSquare x.2, finiteCoord a x.1 t))
      (coverCenter_B x.2 0))

lemma collarB_one (x : Manifold.TorusModel.Torus) :
    portsB.collarChart ((1, x), t) = (x.2, finiteCoord 1 x.1 t) :=
  (portChart_single t _ x).trans (congrArg (fun a => (x.2, finiteCoord a x.1 t))
      (baseCenter_B x.2 0))

lemma collarB_infinity (x : Manifold.TorusModel.Torus) :
    portsB.collarChart ((2, x), t) = (x.2, infinityCoord x.1 t) := rfl

lemma collarC_pos (x : Manifold.TorusModel.Torus) :
    portsC.collarChart ((0, x), t) = (x.2, finiteCoord (centerQ x.2) x.1 t) :=
  (portChart_double t portPlus x).trans (congrArg (fun a => (x.2, finiteCoord a x.1 t))
      (coverCenter_pos x.2 0))

lemma collarC_neg (x : Manifold.TorusModel.Torus) :
    portsC.collarChart ((1, x), t) = (x.2, finiteCoord (-1) x.1 t) :=
  (portChart_double t portMinus x).trans (congrArg (fun a => (x.2, finiteCoord a x.1 t))
      (coverCenter_neg x.2 0))

lemma collarC_single (x : Manifold.TorusModel.Torus) :
    portsC.collarChart ((2, x), t) = (x.2, finiteCoord (centerY x.2) x.1 t) :=
  (portChart_single t _ x).trans (congrArg (fun a => (x.2, finiteCoord a x.1 t))
      (baseCenter_C x.2 0))

lemma collarC_infinity (x : Manifold.TorusModel.Torus) :
    portsC.collarChart ((3, x), t) = (x.2, infinityCoord x.1 t) := rfl

end

end OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

namespace OAI.Geometry.ExoticSphere.Lattice.FaceDecomposition

open Set Function Metric _root_.Topology Filter TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace
open scoped ContDiff
noncomputable section
open Sum (inl inr)

abbrev horizontalBoundary := (tori (Fin 3)).sum ((tori (Fin 3)).sum (tori (Fin 4)))

abbrev HorizontalPort := Fin 3 ⊕ Fin 3 ⊕ Fin 4

def cuspBodies := portsA.body.sum (portsB.body.sum portsC.body)

def cuspCharts : Parametrization horizontalBoundary HorizontalPort :=
  (Parametrization.copies (Fin 3)).sum ((Parametrization.copies (Fin 3)).sum
      (Parametrization.copies (Fin 4)))

def portMap : ComponentMap HorizontalPort Port :=
  ComponentMap.reindex (Sum.elim portsA.port (Sum.elim portsB.port portsC.port))

lemma portMap_bijective : Bijective portMap.index := by
  constructor
  · intro x y; exact (show ∀ x y, portMap.index x = portMap.index y → x = y from by decide) x y
  unfold Surjective; decide

def portEquiv := cuspCharts.diffeomorph parametrization portMap portMap_bijective

lemma realizes_portEquiv : cuspCharts.Realizes parametrization portMap portEquiv :=
  cuspCharts.realizes_diffeomorph ..

abbrev Cusps := region A ⊕ region B ⊕ region C

def includeCusps : Cusps → diskFamily.boundaryExterior :=
  Sum.elim portsA.inclusion (Sum.elim portsB.inclusion portsC.inclusion)

private lemma distinct_cusps {i j n m} (P : PortIndexing i n) (R : PortIndexing j m) (x : region i)
    (y : region j) (h : i ≠ j) :
    P.inclusion x ≠ R.inclusion y :=
  fun e => h ((PortIndexing.planeChart_eq_iff.mp (congrArg Subtype.val e)).1)

lemma includeCusps_bijective : Bijective includeCusps := by
  constructor
  · rintro (x|(x|x)) (y|(y|y)) e
    exact congrArg inl (portsA.inclusion_closedEmbedding.injective e); exact (distinct_cusps portsA portsB x y (by decide) e).elim; exact (distinct_cusps portsA portsC x y (by decide) e).elim
    exact (distinct_cusps portsB portsA x y (by decide) e).elim; exact congrArg (inr ∘ inl) (portsB.inclusion_closedEmbedding.injective e)
    exact (distinct_cusps portsB portsC x y (by decide) e).elim; exact (distinct_cusps portsC portsA x y (by decide) e).elim
    exact (distinct_cusps portsC portsB x y (by decide) e).elim; exact congrArg (inr ∘ inr) (portsC.inclusion_closedEmbedding.injective e)
  intro y; generalize h : component y.val = k; fin_cases k
  · obtain ⟨u, rfl⟩ := (portsB.mem_range_inclusion y).2 h; exact ⟨inr (inl u), rfl⟩
  · obtain ⟨u, rfl⟩ := (portsC.mem_range_inclusion y).2 h; exact ⟨inr (inr u), rfl⟩
  obtain ⟨u, rfl⟩ := (portsA.mem_range_inclusion y).2 h; exact ⟨inl u, rfl⟩

def horizontalHomeomorph : Cusps ≃ₜ diskFamily.boundaryExterior :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ includeCusps_bijective)
    (portsA.inclusion_closedEmbedding.continuous.sumElim
      (portsB.inclusion_closedEmbedding.continuous.sumElim
        portsC.inclusion_closedEmbedding.continuous))

private lemma inclusion_collar {i n} (P : PortIndexing i n) (u : Fin n)
    (x : Manifold.TorusModel.Torus) (t : Half) :
    P.inclusion (P.body.collar.map ((u, x), t)) = horizontal.collar.map
      (parametrization.chart (P.port u) x, t) := P.pullbackCollar.map_halfTube ((u, x), t)

private theorem horizontalHomeomorph_collar (x) (t) :
    horizontalHomeomorph (cuspBodies.collar.map (x, t)) = horizontal.collar.map (portEquiv x,
        t) := by
  obtain ⟨i, u, rfl⟩ := cuspCharts.chart_cover x
  erw [realizes_portEquiv.map_chart]
  have k : portMap.matrix i = 1 := rfl
  erw [k, TorusMatrix.one_act]
  rcases i with i|(i|i)
  exact inclusion_collar portsA i u t; exact inclusion_collar portsB i u t; exact inclusion_collar portsC i u t

theorem horizontal_compatible :
    cuspBodies.PreservesCollar horizontal portEquiv horizontalHomeomorph := by
  let f :
      (portsA.body.inner.domain.X ⊕ portsB.body.inner.domain.X ⊕ portsC.body.inner.domain.X) →
        horizontal.inner.domain.X :=
    Sum.elim portsA.pullbackCollar.innerMap (Sum.elim portsB.pullbackCollar.innerMap portsC.pullbackCollar.innerMap)
  refine CollaredManifold.PreservesCollar.certify horizontalHomeomorph_collar (g := f) ?_
    (SmoothStructure.localDiffeo_of_sum _ _ _ (portsA.pullbackCollar.innerMap_local
        (planeChart_local A))
    (SmoothStructure.localDiffeo_of_sum _ _ _ (portsB.pullbackCollar.innerMap_local (planeChart_local B)) (portsC.pullbackCollar.innerMap_local (planeChart_local C))))
  rintro (x|(x|x)) <;> rfl

def horizontalEquiv : MarkedEquiv cuspBodies cuspCharts horizontal parametrization :=
  ⟨horizontalHomeomorph, portEquiv, portMap, horizontal_compatible, realizes_portEquiv⟩

private def prodDistrib {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] :
    (X × Y) ⊕ (X × Z) ≃ₜ X × (Y ⊕ Z) := Homeomorph.prodSumDistrib.symm

abbrev coverProduct := fourHoledSphere.collaredSurface.prodLeft smoothCircle

abbrev baseProduct := pantsBody.prodLeft smoothCircle

abbrev verticalPieces := coverProduct.sum (baseProduct.sum baseProduct)

abbrev verticalCharts :=
  (Parametrization.meridian (Fin 4)).sum ((Parametrization.meridian (Fin 3)).sum
      (Parametrization.meridian (Fin 3)))

abbrev VerticalSum :=
  (Circle × ↥fourHoledSphere.complement) ⊕ ((Circle × ↥pants.complement) ⊕
      (Circle × ↥pants.complement))

def verticalHomeomorph : VerticalSum ≃ₜ Circle × CoveringSurface :=
  ((Homeomorph.refl _).sumCongr prodDistrib).trans prodDistrib

def verticalBoundaryEquiv :=
  verticalCharts.diffeomorph parametrization (ComponentMap.id Port) ⟨injective_id, surjective_id⟩

lemma realizes_verticalBoundaryEquiv :
    verticalCharts.Realizes parametrization (ComponentMap.id _) verticalBoundaryEquiv :=
  verticalCharts.realizes_diffeomorph ..

theorem vertical_compatible :
    verticalPieces.PreservesCollar vertical verticalBoundaryEquiv verticalHomeomorph := by
  let f := ((Homeomorph.refl (Circle × fourHoledSphere.collaredSurface.inner.domain.X)).sumCongr
    (prodDistrib (X := Circle) (Y := pantsBody.inner.domain.X) (Z := pantsBody.inner.domain.X))).trans prodDistrib
  refine CollaredManifold.PreservesCollar.certify ?_ (g := (show verticalPieces.inner.domain.X →
        vertical.inner.domain.X from f)) ?_ ?_
  · intro x t; obtain ⟨i, x, rfl⟩ := verticalCharts.chart_cover x
    erw [(show verticalBoundaryEquiv (verticalCharts.chart i x) =
          _ from (show verticalBoundaryEquiv (verticalCharts.chart i x) =
            parametrization.chart i x from
          (realizes_verticalBoundaryEquiv.map_chart ..).trans (congrArg (parametrization.chart i) (TorusMatrix.one_act x))))]
    rcases i with x|(x|x) <;> rfl
  · rintro (x|(x|x)) <;> rfl
  let A := fourHoledSphere.collaredSurface.inner.domain.atlas; let B := pantsBody.inner.domain.atlas
  exact SmoothStructure.localDiffeo_of_sum (circleStructure.prod A) _
    (circleStructure.prod (A.sum (B.sum B)))
    (SmoothStructure.LocalDiffeo.prod circleStructure.id_local (SmoothStructure.localDiffeo_inl A _))
    (SmoothStructure.localDiffeo_of_sum (circleStructure.prod B) (circleStructure.prod B) _
      (SmoothStructure.LocalDiffeo.prod circleStructure.id_local (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl B B) (SmoothStructure.localDiffeo_inr A (B.sum B))))
      (SmoothStructure.LocalDiffeo.prod circleStructure.id_local (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr B B) (SmoothStructure.localDiffeo_inr A (B.sum B)))))

def verticalEquiv : MarkedEquiv verticalPieces verticalCharts vertical parametrization :=
  ⟨verticalHomeomorph, verticalBoundaryEquiv, ComponentMap.id Port, vertical_compatible,
      realizes_verticalBoundaryEquiv⟩

end

end OAI.Geometry.ExoticSphere.Lattice.FaceDecomposition
