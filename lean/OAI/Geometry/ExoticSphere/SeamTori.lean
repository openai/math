import OAI.Geometry.ExoticSphere.WesternCollar

/-!
Product charts identify the boundary corridors with the slots of the seam decomposition and
distinguish their source and target seams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function Classical
open Set Function Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
namespace SeamTori
open Skein Skein.SeparatingCut
section patch
variable {E F X Y : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E]
  [NormedSpace ℝ F] [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]

private lemma isOpen_image (f : X→Y) {A : Set X} (h : IsOpen A)
    (loc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f A) :
    IsOpen (f '' A) := by
  apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨x, g, rfl⟩
  obtain ⟨φ, q, e⟩ := loc ⟨x, g⟩
  refine mem_of_superset ((φ.isOpen_image (φ.open_source.inter h) inter_subset_left).mem_nhds
      (show f x ∈ φ '' (φ.source∩A) from ⟨x, ⟨q, g⟩, (e q).symm⟩)) ?_
  rintro y ⟨z, p, rfl⟩; exact ⟨z, p.2, e p.1⟩

def chartOfInjOn [Nonempty X] (f : X→Y) {A : Set X} (h : IsOpen A) (m : InjOn f A)
    (loc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f A) :
    Manifold.SmoothPartialEquiv E F X Y where
  toFun := f
  invFun := invFunOn f A
  source := A
  target := f '' A
  open_source := h
  open_target := SeamTori.isOpen_image f h loc
  map_source' x g := mem_image_of_mem _ g
  map_target' := by rintro _ ⟨x,t,rfl⟩; rw [m.leftInvOn_invFunOn t]; exact t
  left_inv' x t := m.leftInvOn_invFunOn t
  right_inv' := by rintro _ ⟨x,t,rfl⟩; rw [m.leftInvOn_invFunOn t]
  contMDiffOn_toFun := loc.contMDiffOn
  contMDiffOn_invFun := by
    rintro _ ⟨x, t, rfl⟩; let L := loc ⟨x, t⟩; let φ := L.localInverse
    have g : φ (f x) = x := L.localInverse_left_inv L.localInverse_mem_target
    apply (L.localInverse_contMDiffAt.congr_of_eventuallyEq _).contMDiffWithinAt
    filter_upwards [L.localInverse_contMDiffAt.continuousAt (h.mem_nhds (g.symm ▸ t)),
        L.localInverse_eventuallyEq_right] with y a b
    have i : f (φ y) = y := b; exact (congrArg (invFunOn f A) i.symm).trans (m.leftInvOn_invFunOn (show φ y ∈ A from a))

end patch
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Bars Bars.Attachment Manifold.TorusGluing BoundaryFraming
  BoundaryFraming.AlternatingStrips BoundaryFraming.BoundaryCycles
open Lattice.AttachingRegions CapGluing ExoticSphere
open WesternCollar Cap
open Skein.Isotopy Skein.Isotopy.ParallelTori
set_option synthInstance.maxSize 8192

set_option backward.isDefEq.respectTransparency false

abbrev NormalPlane := Skein.Euclidean 2

def chartDomain : Set NormalPlane :=
  Manifold.SupportedIsotopy.axes ⁻¹' (collarInterval ×ˢ Ioo (-1 : ℝ) 1)

lemma isOpen_chartDomain : IsOpen chartDomain :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage Manifold.SupportedIsotopy.axes.continuous

lemma mem_chartDomain (p : SeamTori.NormalPlane) :
    p ∈ chartDomain ↔ p 0 ∈ collarInterval ∧ p 1 ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

local notation "B'"=> (Manifold.Gluing.Band:Type)

variable (i : AttachingRegions.Slot)

def corridor (p : Torus×ClosedBand) : WesternCollar.Boundary :=
  (WestCorner.split West.attachment).j ((i, p.1), p.2)

lemma corridor_injective {i j : AttachingRegions.Slot} {x y} (p : corridor i x = corridor j y) :
    i = j ∧ x = y := by
  have k : ((i, x.1), x.2) = ((j, y.1), y.2) :=
    (WestCorner.split West.attachment).pushout.closed_right.injective p
  have l := Prod.mk.inj k; exact ⟨(Prod.mk.inj l.1).1, Prod.ext (Prod.mk.inj l.1).2 l.2⟩

private abbrev seamAtlas : SmoothStructure WesternCollar.Boundary 3 :=
  atlas.changeModel (𝓡 3) finrank_euclideanSpace_fin

lemma isLocalDiffeomorph_corridor :
    (torusAtlas.prod bandAtlas).LocalDiffeo seamAtlas (corridor i ∘
        Prod.map id ClosedBand.into) := by
  refine SmoothStructure.LocalDiffeo.comp (B := atlas) (C := seamAtlas) ?_
    (g:=↑WesternCollar.changeModel) WesternCollar.changeModel.isLocalDiffeomorph

  exact SmoothStructure.LocalDiffeo.comp (B := corridors.inner.domain.atlas)
    (SmoothStructure.LocalDiffeo.prod (DiscreteProduct.includeFiber_local torusAtlas i)
      bandAtlas.id_local) (WestCorner.compatibleAtlas West.attachment).blue

open Classical in
def toOpenInterval (x : ℝ) : B' := if h : x ∈ Ioo (-1 : ℝ) 1 then ⟨x, h⟩ else 0

lemma coe_toOpenInterval {x} (e : x ∈ Ioo (-1 : ℝ) 1) : (toOpenInterval x).val = x := by
  rw [toOpenInterval, dite_eq_left e]

private lemma isLocalDiffeomorphAt_toOpenInterval {x} (e : x ∈ Ioo (-1:ℝ) 1) : realLine.LocalDiffeoAt bandAtlas toOpenInterval x := SmoothStructure.cancel_left (localDiffeo_val _ _ _) Subtype.val_injective <| SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (realLine.id_local x) <|
  (isOpen_Ioo.eventually_mem e).mono fun _ i => (coe_toOpenInterval i).symm

private abbrev normalAtlas :=
  SmoothStructure.self (d := 2) SeamTori.NormalPlane
    (by simp [SeamTori.NormalPlane, Skein.Euclidean])
local instance : ChartedSpace torusAtlas.H Torus := torusAtlas.charts
local instance : ChartedSpace (torusAtlas.prod (normalAtlas)).H TorusTube := (torusAtlas.prod (normalAtlas)).charts
private def reorderCoordinates : TorusTube→ℝ×(Torus×ℝ) := fun p => (p.2 0, p.1, p.2 1)
local notation "PP"=> (SmoothStructure.prod torusAtlas realLine)
private lemma isLocalDiffeomorph_reorderCoordinates :
    (torusAtlas.prod (normalAtlas)).LocalDiffeo (realLine.prod (PP)) reorderCoordinates := by
  have t : (normalAtlas).LocalDiffeo (realLine.prod realLine) Manifold.SupportedIsotopy.axes := by
    intro x
    have e : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ×ℝ) ∞ Manifold.SupportedIsotopy.axes x :=
      Manifold.SupportedIsotopy.axes.toDiffeomorph.isLocalDiffeomorph _
    change IsLocalDiffeomorphAt (𝓡 2) ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ ℝ)) ∞
      _ _

    rw [← modelWithCornersSelf_prod]
    convert! e using 1; exact chartedSpaceSelf_prod
  let u := SmoothStructure.LocalDiffeo.prod torusAtlas.id_local t
  apply SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.comp u (SmoothStructure.prodAssoc torusAtlas realLine
          realLine).symm.isLocalDiffeomorph)
      (SmoothStructure.LocalDiffeo.prod (SmoothStructure.prodComm torusAtlas realLine).isLocalDiffeomorph realLine.id_local)) (SmoothStructure.prodAssoc realLine torusAtlas realLine).isLocalDiffeomorph

def collarPoint (i : AttachingRegions.Slot) (z : Torus) (t : ℝ) (s : ClosedBand) : CappedManifold :=
  collar (t, corridor i (z, s))

def chartMap (i : AttachingRegions.Slot) (p : TorusTube) :=
  collarPoint i p.1 (p.2 0) (ClosedBand.into (toOpenInterval (p.2 1)))

lemma height_collarPoint (t : ℝ) (ht : t ∈ collarInterval) (z s) :
    height (collarPoint i z t s) = t :=
  height_parametrize _ ht

lemma isLocalDiffeomorphOn_chartMap :
    IsLocalDiffeomorphOn 𝓘(ℝ, TubeModel) (𝓡 4) ∞ (chartMap i) (univ ×ˢ chartDomain) := by
  rintro ⟨⟨p, x⟩, _, (v : x ∈ chartDomain)⟩
  let f (a : TorusTube) := (a.2 0, corridor i (a.1, ClosedBand.into (toOpenInterval (a.2 1))))
  let Q := (realLine.prod seamAtlas)
  have l : (torusAtlas.prod (normalAtlas)).LocalDiffeoAt Q f (p, x) :=
    SmoothStructure.LocalDiffeoAt.comp (A:= torusAtlas.prod (normalAtlas)) (B:= realLine.prod (PP)) (isLocalDiffeomorph_reorderCoordinates (p,x)) <|
    SmoothStructure.LocalDiffeoAt.prod (realLine.id_local _) (SmoothStructure.LocalDiffeoAt.comp (SmoothStructure.LocalDiffeoAt.prod (torusAtlas.id_local _) (isLocalDiffeomorphAt_toOpenInterval (mem_chartDomain x|>.1 v).2)) (isLocalDiffeomorph_corridor i (p, toOpenInterval (x 1))))
  let h := collar

  have hc :
      (realLine.prod seamAtlas).LocalDiffeoAt (manifoldModel.changeModel
          (𝓡 4) finrank_euclideanSpace_fin) h (f (p, x)) := by
    change IsLocalDiffeomorphAt ((modelWithCornersSelf ℝ ℝ).prod (𝓡 3)) (𝓡 4) ∞ _ _
    rw [← modelWithCornersSelf_prod]; exact ⟨h, (mem_chartDomain _|>.1 v).1, fun _ _ => rfl⟩
  have hl :
      (torusAtlas.prod (normalAtlas)).LocalDiffeoAt (manifoldModel.changeModel
          (𝓡 4) finrank_euclideanSpace_fin) (chartMap i) (p, x) :=
    SmoothStructure.LocalDiffeoAt.comp l hc
  change IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 4) ∞ (chartMap i) (p, x) at hl
  rw [← modelWithCornersSelf_prod] at hl

  replace hl : IsLocalDiffeomorphAt (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓡 4) ∞ (chartMap i) (p, x) := hl
  rw [← modelWithCornersSelf_prod] at hl; exact hl

local instance : ChartedSpace (ℝ×Skein.Euclidean 3) (ℝ×WesternCollar.Boundary) := prodChartedSpace _ _ _ _
lemma chartMap_injective {i j : AttachingRegions.Slot} (x y : TorusTube)
    (hx : x ∈ univ ×ˢ chartDomain) (hy : y ∈ univ ×ˢ chartDomain)
    (p : chartMap i x = chartMap j y) :
    i = j ∧ x = y := by
  obtain ⟨a, k⟩ := mem_chartDomain x.2 |>.mp hx.2; obtain ⟨b, i'⟩ := mem_chartDomain y.2|>.mp hy.2
  have h :
      (x.2 0, corridor i (x.1, ClosedBand.into (toOpenInterval (x.2 1)))) =
        (y.2 0, corridor j (y.1, ClosedBand.into (toOpenInterval (y.2 1)))) :=
    collar.injOn_source a b p
  obtain ⟨t, v⟩ := Prod.mk.inj h; obtain ⟨r, u⟩ := corridor_injective v; obtain ⟨w, m⟩ := Prod.mk.inj u
  have e : x.2 1 = y.2 1 :=
    (coe_toOpenInterval k).symm.trans ((congrArg Subtype.val
          (ClosedBand.isOpenEmbedding_into.injective m)).trans (coe_toOpenInterval i'))
  exact ⟨r, Prod.ext w (Manifold.SupportedIsotopy.axes.injective (Prod.ext t e))⟩

/-- Genuine partial diffeo (all torus points). Keep depth first in normal. -/
def corridorChart : ParallelTori.TubeChart CappedManifold :=
  chartOfInjOn (chartMap i) (isOpen_univ.prod isOpen_chartDomain)
    (fun x hx y hy h => (chartMap_injective x y hx hy h).2) (isLocalDiffeomorphOn_chartMap i)

lemma pair_mem_chartDomain {x y : ℝ} :
    Manifold.SupportedIsotopy.axes.symm (x, y) ∈ chartDomain ↔ x ∈ collarInterval ∧ y ∈
      Ioo (-1 : ℝ) 1 := by
  rw [chartDomain, mem_preimage, Manifold.SupportedIsotopy.axes.apply_symm_apply]; rfl

lemma corridorChart_pair (y : B') (x z) :
    corridorChart i (z, Manifold.SupportedIsotopy.axes.symm (x, y.val)) = collarPoint i z x
      (ClosedBand.into y) := by
  change chartMap i _ = _; simp only [chartMap, Manifold.SupportedIsotopy.axes_symm_zero, Manifold.SupportedIsotopy.axes_symm_one]; rw [show toOpenInterval (y : ℝ) = y from Subtype.ext (coe_toOpenInterval y.prop)]

lemma height_corridorChart (x : TorusTube) (p : x ∈ univ ×ˢ chartDomain) :
    height (corridorChart i x) = x.2 0 :=
  height_collarPoint i _ ((mem_chartDomain _|>.1 p.2).1) _ _

open OAI.Algebra.BigradedComplex Incidence

def rowEquivCorridor : CycleIndex ≃ AttachingRegions.Slot :=
  _root_.Equiv.ofBijective pieceAssignment.index pieceAssignment_bijective

def rowEquivSlot : CycleIndex ≃ Incidence.Slot :=
  Equiv.ofBijective CycleSlots.slotIndex CycleSlots.slotIndex_bijective

def slotEquivCorridor : Incidence.Slot ≃ AttachingRegions.Slot := rowEquivSlot.symm.trans rowEquivCorridor

lemma slotEquivCorridor_row (k : CycleIndex) :
    slotEquivCorridor (rowEquivSlot k) = rowEquivCorridor k :=
  congrArg pieceAssignment.index (rowEquivSlot.symm_apply_apply _)

lemma slotEquivCorridor_marked : slotEquivCorridor 10 = 8 :=
  (slotEquivCorridor_row CapChart.Edge25.row).trans CapChart.Edge25.row_endpoints.1

open Sum (inl inr)

def seamOfPoint : Unfilled.FilledSpace → Seam :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 3))
    (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 2)) (Sum.elim (Sum.elim (fun _ => 4) (fun _ => 5))
          (Sum.elim (fun _ => 6) (fun _ => 7))))

theorem continuous_seamOfPoint : Continuous seamOfPoint := by unfold seamOfPoint; fun_prop

def seamOfFlag : Port→ Seam :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 3))
    (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 2)) (Sum.elim (Sum.elim (fun _ => 4) (fun _ => 5))
          (Sum.elim (fun _ => 6) (fun _ => 7))))

lemma seamOfPoint_rim (i : Port) (u : Torus) :
    seamOfPoint (body.collar.boundary (AttachingRegions.charts.chart i u)) = seamOfFlag i := by
  rcases i with (i|i)|((i|i)|((i|i)|(i|i))) <;> rfl

def sourceSeam (i : AttachingRegions.Slot) := seamOfFlag (AttachingRegions.source.index i)

def targetSeam (i : AttachingRegions.Slot) := seamOfFlag (target.index i)

lemma sourceSeam_ne_targetSeam : ∀ t, sourceSeam t ≠ targetSeam t := by decide

abbrev includeFront := (WestCorner.split West.attachment).i

abbrev sourcePoint (i : AttachingRegions.Slot) (x : Torus) : Unfilled.FilledSpace :=
  body.collar.boundary (AttachingRegions.gluing.left (i, x))

abbrev targetPoint (i : AttachingRegions.Slot) (x : Torus) : Unfilled.FilledSpace :=
  body.collar.boundary (AttachingRegions.gluing.right (i, x))

lemma seamOfPoint_sourcePoint (x : Torus) : seamOfPoint (sourcePoint i x) = sourceSeam i :=
  (congrArg (seamOfPoint ∘ body.collar.boundary) (AttachingRegions.realizes_gluing.src.map_chart i
        x)).trans (seamOfPoint_rim ..)

lemma seamOfPoint_targetPoint (x : Torus) : seamOfPoint (targetPoint i x) = targetSeam i :=
  (congrArg (seamOfPoint ∘ body.collar.boundary) (AttachingRegions.realizes_gluing.dest.map_chart i
        x)).trans (seamOfPoint_rim ..)

end SeamTori

end

end OAI.Geometry.ExoticSphere
