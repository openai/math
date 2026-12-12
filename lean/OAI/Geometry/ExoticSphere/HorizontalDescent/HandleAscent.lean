import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceComparison
import OAI.Geometry.ExoticSphere.HorizontalDescent.MarkedRestoration

/-!
Compatible factorizations at the handle vertices combine into marked factorizations on the aggregate
bands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
  BigradedTrace SlotAction
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open TileDiagram OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.DG.Ho

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}

lemma denotesClassicalComparison (p : ActionComparison t) : DenotesClassicalComparison p := by
  intro i
  have h := tensorPowerMap_denotes (Decomposition.IncidentSlots i) p.c
  have eq : CategoryTheory.HorizontalBar.rebase (asIso (p.classic.unpack (Joint.incidentSlots i)))
      (asIso (p.actual.unpack (Joint.incidentSlots i)))
      (ho (p.map.f.app (Joint.ctx i))) = tensorPowerMap (Decomposition.IncidentSlots i) (p.map.run .band) := by
    apply (cancel_epi (asIso (p.classic.unpack (Joint.incidentSlots i))).hom).mp
    rw [CategoryTheory.HorizontalBar.rebase.enter]
    exact (p.map.unpack (Joint.incidentSlots i)).symm
  rw [eq]
  exact h

end HorizontalDescent

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.HandleAscent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open BigradedTrace SlotAction TileDiagram OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

open SlotPartition Restoration.OmittedFactor

lemma lowerVertex_touches {i : Seam} (h : i ∈ lowerVertices) (s) :
    Incident i s ↔ lo s = i := by
  have n : hi s ≠ i :=
    Fin.ne_of_gt (Nat.lt_of_lt_of_le h (above s))
  exact ⟨fun p => p.resolve_right n, Or.inl⟩

lemma lowerVertex_slots {i : Seam} (h : i ∈ lowerVertices) (s) (e : lo s = i) :
    s ∈ centralSlots ∪ crossSlots := by
  subst i
  cases k : slotType s with
  | central => exact Or.inl k
  | cross => exact Or.inr k
  | upper => exact (not_lt_of_gt (upperSlot_lo s k) h).elim

lemma lowerVertices_allowed {i : Seam} (h : i ∈ lowerVertices) :
    i ∈ SlotTurns.identity.allows false IncidentTile.handleVertices := by
  refine ⟨handleSeam_lt_six ⟨i, h⟩, fun _ s k => ?_⟩
  rw [←(lowerVertex_touches h s).mp k, bridge_low]; rfl

lemma central_allowed :
    3 ∈ SlotTurns.mirror.allows false IncidentTile.handleVertices := by
  refine ⟨show (3 : Seam).val < 6 by decide, fun _ s k => ?_⟩
  rw [bridge, ite_eq_right (never s)]
  rfl

structure VertexLayout where
  left : Band
  right : Band
  tiles : ℕ → ℕ → Tile
  sheet : BimoduleLayout left right tiles
  sites (i j) : (tiles i j).vertices ⊆ lowerVertices

lemma VertexLayout.ext {x y : VertexLayout} (l : x.left = y.left) (r : x.right = y.right)
    (t : x.tiles = y.tiles) : x = y := by
  cases x; cases y; cases l; cases r; cases t; rfl

structure LayoutPartition (x y z : VertexLayout) : Prop where
  left : BandPartition x.left y.left z.left
  right : BandPartition x.right y.right z.right
  chop (i j) : Partition (x.tiles i j) (y.tiles i j) (z.tiles i j)

def lowerLayout : VertexLayout :=
  ⟨centralBand.flip, crossBand, lowerTile, lowerBimoduleLayout, fun _ _ => le_rfl⟩

namespace VertexLayout

def incidentSlots (S : Set Slot) (U : Set Seam) : Band :=
  .side {s | s ∈ S ∧ lo s ∈ U} false

lemma disjoint_central_cross_slots (U) :
    Disjoint (VertexLayout.incidentSlots centralSlots U).slots
      (VertexLayout.incidentSlots crossSlots U).slots :=
  Set.disjoint_left.mpr fun s h k =>
    (by decide : SlotPartition.SlotType.central ≠ .cross) ((show slotType s = .central from h.1).symm.trans k.1)

def row (U : Set Seam) (l r : ℕ) : Tile :=
  ⟨U, fun s => ((VertexLayout.incidentSlots centralSlots U).only l).width s +
      ((VertexLayout.incidentSlots crossSlots U).only r).width s⟩

lemma width (U l r s) :
    (VertexLayout.row U l r).width s = ((VertexLayout.incidentSlots centralSlots U).only l).width
      s +
      ((VertexLayout.incidentSlots crossSlots U).only r).width s := rfl

lemma row_sheet (U) :
    BimoduleLayout (VertexLayout.incidentSlots centralSlots U)
      (VertexLayout.incidentSlots crossSlots U) (VertexLayout.row U) where

  left r := {
    vertices := fun _ _ => rfl
    onBand := fun l _ h => by
      rw [VertexLayout.width, (VertexLayout.incidentSlots centralSlots U).only_onBand _ h,
        (VertexLayout.incidentSlots crossSlots U).only_offBand _ (Set.disjoint_left.mp (disjoint_central_cross_slots U) h), Nat.add_zero]
    offBand := fun _ _ _ h => by
      rw [VertexLayout.width, VertexLayout.width,
          (VertexLayout.incidentSlots centralSlots U).only_offBand _ h,
          (VertexLayout.incidentSlots centralSlots U).only_offBand _ h]
    near := fun _ _ h => h.2 }
  right l := {
    vertices := fun _ _ => rfl
    onBand := fun r _ h => by
      rw [VertexLayout.width, (VertexLayout.incidentSlots crossSlots U).only_onBand _ h,
        (VertexLayout.incidentSlots centralSlots U).only_offBand _ (Set.disjoint_left.mp (disjoint_central_cross_slots U).symm h), Nat.zero_add]
    offBand := fun _ _ _ h => by
      rw [VertexLayout.width, VertexLayout.width,
          (VertexLayout.incidentSlots crossSlots U).only_offBand _ h,
          (VertexLayout.incidentSlots crossSlots U).only_offBand _ h]
    near := fun _ _ h => h.2 }

variable {U V W : Set Seam}

def ofVertices (U : Set Seam) (h : U ⊆ lowerVertices) : VertexLayout :=
  ⟨_, _, _, row_sheet U, fun _ _ => h⟩

lemma ofVertices_eq (e : U = V) (h : U ⊆ lowerVertices) (k : V ⊆ lowerVertices) :
    ofVertices U h = ofVertices V k := by subst U; rfl

lemma incidentSlots_lowerVertices (S : Set Slot) (k : ∀ s ∈ S, lo s ∈ lowerVertices) :
    VertexLayout.incidentSlots S lowerVertices = Band.side S false :=
  congrArg (fun T => Band.side T false)
    (Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, k s h⟩⟩)

lemma ofVertices_lowerLayout : ofVertices lowerVertices le_rfl = lowerLayout := by
  apply VertexLayout.ext
  · exact incidentSlots_lowerVertices centralSlots centralSlot_lo
  · exact incidentSlots_lowerVertices crossSlots crossSlot_lo

  funext l r
  refine Tile.ext rfl (fun s => ?_)
  change (VertexLayout.row lowerVertices l r).width s = SlotPartition.row (slotType s) l r 0
  rw [VertexLayout.width, incidentSlots_lowerVertices centralSlots centralSlot_lo,
      incidentSlots_lowerVertices crossSlots crossSlot_lo]
  simp only [Band.only, Band.side, centralSlots, crossSlots, Set.mem_ofPred_eq]
  have : ∀ k : SlotType, k = .central ∨ k = .cross ∨ k = .upper := by intro k; cases k <;> simp
  rcases this (slotType s) with e|e|e <;> simp [e,SlotPartition.row]

lemma incidentSlots_zone (S) (e : V ∪ W = U) (d : Disjoint V W) :
    BandPartition (VertexLayout.incidentSlots S U) (VertexLayout.incidentSlots S V)
      (VertexLayout.incidentSlots S W) where
  slots := by
    subst U
    exact Set.ext fun _ => and_or_left
  disj := Set.disjoint_left.mpr (fun _ h k => Set.disjoint_left.mp d h.2 k.2)
  left := rfl
  right := rfl

lemma ofVertices_layoutPartition (e : V ∪ W = U) (d : Disjoint V W)
    (h : U ⊆ lowerVertices) (k : V ⊆ lowerVertices) (g : W ⊆ lowerVertices) :
    LayoutPartition (ofVertices U h) (ofVertices V k) (ofVertices W g) where
  left := incidentSlots_zone _ e d
  right := incidentSlots_zone _ e d
  chop i j := {
    vertices := e
    disj := d
    width s := by
      change (VertexLayout.row V i j).width s + (VertexLayout.row W i j).width s =
        (VertexLayout.row U i j).width s
      rw [VertexLayout.width, VertexLayout.width, VertexLayout.width, add_add_add_comm,
        ((incidentSlots_zone centralSlots e d).partition i).width s, ((incidentSlots_zone crossSlots e d).partition j).width s] }

end VertexLayout

def singleVertexLayout (i : HandleSeams) : VertexLayout :=
  VertexLayout.ofVertices {i.val} (Set.singleton_subset_iff.mpr i.property)

lemma lowerPartition (i : HandleSeams) :
    VertexPartition i.val (singleVertexLayout i).left (singleVertexLayout i).right where
  union := Set.ext fun s => by
    change ((s ∈ centralSlots ∧ lo s = i.val) ∨ (s ∈ crossSlots ∧ lo s = i.val)) ↔ Incident i.val s
    rw [←or_and_right, lowerVertex_touches i.property s]
    exact ⟨fun h => h.2, fun e => ⟨lowerVertex_slots i.property s e, e⟩⟩
  disj := VertexLayout.disjoint_central_cross_slots _
  left := fun h => h.2
  right := fun h => h.2

namespace LowerLayouts

def group (l : List HandleSeams) : Set Seam :=
  {i | ∃ j ∈ l, j.val = i}

def ofList (l : List HandleSeams) : VertexLayout :=
  VertexLayout.ofVertices (group l) (fun _ ⟨j, _, e⟩ => e ▸ j.property)

def ContainsVertices (b : VertexLayout) (l : List HandleSeams) : Prop :=
  ∀ (i : HandleSeams), i ∈ l → i.val ∈ (b.tiles 0 0).vertices

lemma containsVertices_ofList (l : List HandleSeams) : ContainsVertices (ofList l) l :=
  fun i h => ⟨i, h, rfl⟩

lemma single (i : HandleSeams) : ofList [i] = singleVertexLayout i :=
  VertexLayout.ofVertices_eq (by simp [group]) _ _

lemma total : ofList Finset.univ.toList = lowerLayout := by
  refine Eq.trans ?_ VertexLayout.ofVertices_lowerLayout
  apply VertexLayout.ofVertices_eq; ext i
  exact ⟨by rintro ⟨j, _, rfl⟩; exact j.property, fun h => ⟨⟨i, h⟩, by simp, rfl⟩⟩

lemma layoutPartition (i : HandleSeams) (l : List HandleSeams) (e : i ∉ l) :
    LayoutPartition (ofList (i::l)) (singleVertexLayout i) (ofList l) := by
  refine VertexLayout.ofVertices_layoutPartition ?_ ?_ _ _ _
  · ext j
    simp [group, eq_comm]
  · refine Set.disjoint_left.mpr ?_
    rintro _ rfl ⟨j, h, q⟩
    exact e ((Subtype.ext q) ▸ h)

end LowerLayouts

structure VertexChoice (i : Seam) where
  turns : SlotTurns
  allowed : i ∈ turns.allows false IncidentTile.handleVertices
  left : Band
  right : Band
  partition : VertexPartition i left right

def centralChoice : VertexChoice 3 :=
  ⟨.mirror, central_allowed, _, _, centralPartition⟩

def lowerChoice (i : HandleSeams) : VertexChoice i.val :=
  ⟨.identity, lowerVertices_allowed i.property, _, _, lowerPartition i⟩

def standardChoice (i : Seam) (hi : i.val < 6) : VertexChoice i :=
  ⟨.atVertex i, ⟨hi, fun _ _ _ => rfl⟩,
    .side {s | lo s = i} false,.side {s | Incidence.hi s = i} true,
    { union := rfl
      disj := Set.disjoint_left.mpr fun s h k =>
        (lo_lt s).ne ((show lo s = i from h).trans (show Incidence.hi s = i from k).symm)
      left h := h
      right h := h }⟩

def vertexChoice (i : Seam) (hi : i.val < 6) : VertexChoice i :=
  if e : i = 3 then e.symm ▸ centralChoice
  else if h : i.val < 3 then lowerChoice ⟨i, h⟩ else standardChoice i hi

lemma vertexChoice_centralChoice : vertexChoice 3 (by decide) = centralChoice := by
  rw [vertexChoice, dite_eq_left rfl]

lemma vertexChoice_lowerChoice (i : HandleSeams) :
    vertexChoice i.val (handleSeam_lt_six i) = lowerChoice i := by
  have n : i.val ≠ 3 := Fin.ne_of_lt i.property
  rw [vertexChoice, dite_eq_right n, dite_eq_left i.property]

open OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
open OAI.CategoryTheory.DG.DerivedBimodule

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}
variable (p : ActionComparison t)

variable [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

def handleFactorization (i : Incidence.Seam) (hi : i.val < 6) : HandleFactorization p i hi :=
  HorizontalDescent.handleFactorization p (denotesClassicalComparison p)
    (vertexChoice i hi).partition (vertexChoice i hi).allowed

lemma handleFactorization_spec (i : Incidence.Seam) (hi : i.val < 6) :
    FactorsAtVertex p (vertexChoice i hi).partition (vertexChoice i hi).allowed
      (HandleAscent.handleFactorization p i hi) :=
  handleFactorization_factorsThroughExtension p (denotesClassicalComparison p)
    (vertexChoice i hi).partition (vertexChoice i hi).allowed

lemma factorsAtVertexA :
    FactorsAtVertex p centralPartition central_allowed (HandleAscent.handleFactorization p 3
        (by decide)) := by
  have h := handleFactorization_spec p 3 (by decide)
  rw [vertexChoice_centralChoice] at h
  exact h

lemma factorsAtVertexH (i : HandleSeams) :
    FactorsAtVertex p (lowerPartition i) (lowerVertices_allowed i.property)
      (HandleAscent.handleFactorization p i (handleSeam_lt_six i)) := by
  have h := handleFactorization_spec p i (handleSeam_lt_six i)
  rw [vertexChoice_lowerChoice] at h
  exact h

def handleFactorizations : AxisComparisons s :=
  fun i h => (HandleAscent.handleFactorization p i h).factorization

def markedSquares : p.Saddles (handleFactorizations p) :=
  fun i h => (HandleAscent.handleFactorization p i h).markedFactorization

end HorizontalDescent.HandleAscent

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.HandleAscent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open BigradedTrace SlotAction TileDiagram OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

open Restoration.OmittedFactor SlotPartition LowerLayouts

structure LabeledEvaluation where
  sign : Bool
  vertices : Set Seam
  palette : VertexColor sign vertices → CategoryTheory.BigradedDG.Morita.DGAlgebra
  labeledDiagram : LabeledDiagram palette
  allows : lowerVertices ⊆ SlotTurns.identity.allows sign vertices

namespace LabeledEvaluation
variable (P : LabeledEvaluation) (x : VertexLayout)

def handleColors {A : HandleColors → CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (x : LabeledDiagram A) :
    LabeledEvaluation :=
  ⟨_, _, _, x, fun _ => lowerVertices_allowed⟩

def signedColors {A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (x : LabeledDiagram A) :
    LabeledEvaluation :=
  ⟨_, _, _, x, fun _ _ => slotTurns_admissible ..⟩

abbrev base (i : HandleSeams) : CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  P.palette (.vertex i (P.allows i.property).1)

abbrev evaluation := TileDiagram.evaluation P.labeledDiagram .identity

lemma admits : P.evaluation.admits x.tiles :=
  fun _ _ => (x.sites _ _).trans P.allows

abbrev bimodule := P.evaluation.bimodule x.sheet (P.admits x)

abbrev alg := (P.bimodule x).vertex

abbrev bimoduleClass := ofBimodule (P.bimodule x)

def enter (i : HandleSeams) (h : i.val ∈ (x.tiles 0 0).vertices) :
    DerivedHom (P.base i) (P.alg x) :=
  inv (P.labeledDiagram.label _) ≫ ho (P.evaluation.vertexInclusion (P.admits x 0 0) h)

def singleVertex (i : HandleSeams) :
    CategoryTheory.HorizontalBar.Marking (P.alg (singleVertexLayout i)) (P.base i) :=
  ((lowerPartition i).vertexMarking P.labeledDiagram (P.allows i.property)).symm

lemma singleVertex_bimoduleClass (i : HandleSeams) :
    (P.bimoduleClass (singleVertexLayout i)).rename (P.singleVertex i) =
      (lowerPartition i).vertexClass P.labeledDiagram (P.allows i.property) :=
  ((lowerPartition i).at_vertexClass ..).symm

lemma singleVertex_enter (i : HandleSeams) :
    P.enter (singleVertexLayout i) i rfl = (P.singleVertex i).inv := rfl

variable {x y z : VertexLayout} (p : LayoutPartition x y z)

def split : CategoryTheory.HorizontalBar.Marking (P.alg x) (P.alg y ⊗ P.alg z) :=
  (P.evaluation.splitMap_weakEq (p.chop 0 0) (P.admits x 0 0)).isoHo

lemma enter_split_left (i : HandleSeams) (h : i.val ∈ (y.tiles 0 0).vertices) :
    P.enter x i ((p.chop 0 0).left_vertices_sub h) ≫ (P.split p).hom =
      P.enter y i h ≫ CategoryTheory.HorizontalBar.derivedInLeft _ _ := by
  erw [enter, enter, assoc, ←ho_comp, P.evaluation.vertexInclusion_left, ho_comp,
      CategoryTheory.HorizontalBar.ho_inLeft, assoc]
  rfl

lemma enter_split_right (i : HandleSeams) (h : i.val ∈ (z.tiles 0 0).vertices) :
    P.enter x i ((p.chop 0 0).right_vertices_sub h) ≫ (P.split p).hom =
      P.enter z i h ≫ CategoryTheory.HorizontalBar.derivedInRight _ _ := by
  erw [enter, enter, assoc, ←ho_comp, P.evaluation.vertexInclusion_right, ho_comp,
      CategoryTheory.HorizontalBar.ho_inRight, assoc]
  rfl

lemma bimoduleClass_split [CategoryTheory.HorizontalBar.HasUniversalBars] :
    ((((P.bimoduleClass y).extTensor (P.bimoduleClass z)).pull
      (sectionAlgebraIso P.evaluation p.left).hom (sectionAlgebraIso P.evaluation p.right).hom)
      |>.rename (P.split p).symm) = P.bimoduleClass x := by
  have s : ((P.bimoduleClass y).extTensor (P.bimoduleClass z)).pull
      (sectionAlgebraIso P.evaluation p.left).hom (sectionAlgebraIso P.evaluation p.right).hom =
      (P.bimoduleClass x).rename (P.split p) := by
    erw [extTensor_ofBimodule]
    exact pull_weakEq
      (P.evaluation.panelSplit x.sheet y.sheet z.sheet p.left p.right p.chop
        (P.admits x) (P.admits y) (P.admits z))
      (P.evaluation.splitMap_weakEq (p.chop 0 0) (P.admits x 0 0))
  rw [s, rename_cancel]

abbrev RespectsVertexMarks {l : List HandleSeams} (h : LowerLayouts.ContainsVertices x l)
    (m : CategoryTheory.HorizontalBar.Marking (P.alg x) (CategoryTheory.BigradedDG.Morita.tensorList
          P.base l)) : Prop :=
  CategoryTheory.HorizontalBar.MarkedTensorFactors m (fun i e => P.enter x i (h i e))

lemma respectsVertexMarks_last {i : HandleSeams} (h : LowerLayouts.ContainsVertices
      (singleVertexLayout i) [i]) :
    P.RespectsVertexMarks h (P.singleVertex i).last :=
  CategoryTheory.HorizontalBar.MarkedTensorFactors.single (P.singleVertex_enter i)

lemma respectsVertexMarks_cons {l : List HandleSeams} {i : HandleSeams}
    {k : LowerLayouts.ContainsVertices z l} {m : CategoryTheory.HorizontalBar.Marking (P.alg z)
        (CategoryTheory.BigradedDG.Morita.tensorList P.base l)}
    (p : LayoutPartition x (singleVertexLayout i) z) (g : P.RespectsVertexMarks k m)
      (h : LowerLayouts.ContainsVertices x (i::l)) :
    P.RespectsVertexMarks h ((P.split p).trans ((P.singleVertex i).pair m)) :=
  CategoryTheory.HorizontalBar.MarkedTensorFactors.cons g (P.enter_split_left p i rfl)
    (fun j e => P.enter_split_right p j (k j e))

end LabeledEvaluation

variable [CategoryTheory.HorizontalBar.HasUniversalBars]

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.DerivedBimodule
section
variable (P Q : LabeledEvaluation) (a : BandMap P.evaluation Q.evaluation)
  (mid : HandleSeams → Morita.DGAlgebra)
    (rise : ∀ i, Morita.AlgebraMorphism (P.base i) (mid i))
    (hike : ∀ i, Morita.AlgebraMorphism (mid i) (Q.base i))

def VertexFactorizations :=
  ∀ i : HandleSeams,
    CategoryTheory.HorizontalBar.MarkedExtension (a.atBand (singleVertexLayout i).left)
      (a.atBand (singleVertexLayout i).right)
      (P.bimoduleClass (singleVertexLayout i)) (Q.bimoduleClass (singleVertexLayout i))
      (P.singleVertex i) (Q.singleVertex i) (rise i) (hike i)

structure MarkedVertexFactorization (x : VertexLayout) (l : List HandleSeams) where
  containsVertices : LowerLayouts.ContainsVertices x l
  sourceMark : CategoryTheory.HorizontalBar.Marking (P.alg x) (Morita.tensorList P.base l)
  targetMark : CategoryTheory.HorizontalBar.Marking (Q.alg x) (Morita.tensorList Q.base l)
  source : P.RespectsVertexMarks containsVertices sourceMark
  target : Q.RespectsVertexMarks containsVertices targetMark
  markedExtension : CategoryTheory.HorizontalBar.MarkedExtension (a.atBand x.left) (a.atBand x.right)
      (P.bimoduleClass x) (Q.bimoduleClass x) sourceMark targetMark
      (Morita.tensorMapList rise l) (Morita.tensorMapList hike l)

variable {P Q a mid rise hike}
variable (h : VertexFactorizations P Q a mid rise hike)

def VertexFactorizations.start (i : HandleSeams) :
    MarkedVertexFactorization P Q a mid rise hike (ofList [i]) [i] := by
  have k := containsVertices_ofList [i]
  rw [single i] at k ⊢
  exact ⟨k, _, _, P.respectsVertexMarks_last k, Q.respectsVertexMarks_last k, (h i).last⟩

variable [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

def VertexFactorizations.cons {x z : VertexLayout} {i : HandleSeams} {l : List HandleSeams}
    (p : LayoutPartition x (singleVertexLayout i) z) (k : LowerLayouts.ContainsVertices x (i::l))
    (d : MarkedVertexFactorization P Q a mid rise hike z l) :
    MarkedVertexFactorization P Q a mid rise hike x (i::l) := by
  obtain ⟨_, _, _, m, n, c⟩ := d
  have j := ((((h i).extTensor c).pull
    (sectionZigzagIso P.evaluation p.left) (sectionZigzagIso P.evaluation p.right)
    (sectionZigzagIso Q.evaluation p.left) (sectionZigzagIso Q.evaluation p.right)
    (a.split p.left).symm (a.split p.right).symm)).pre
    (P.split p) (Q.split p)
  rw [P.bimoduleClass_split, Q.bimoduleClass_split] at j
  exact ⟨k, _, _, P.respectsVertexMarks_cons p m k, Q.respectsVertexMarks_cons p n k, j⟩

def VertexFactorizations.many {l : List HandleSeams} (d : l.Nodup) (n : l ≠ []) :
    MarkedVertexFactorization P Q a mid rise hike (ofList l) l := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    if e : l = [] then
      subst l
      exact h.start i
    else
      obtain ⟨f, g⟩ := List.nodup_cons.mp d
      exact h.cons (layoutPartition i _ f) (containsVertices_ofList _) (ih g e)

def VertexFactorizations.total :
    MarkedVertexFactorization P Q a mid rise hike lowerLayout Finset.univ.toList := by
  rw [← LowerLayouts.total]
  refine h.many (Finset.nodup_toList _) ?_
  exact List.ne_nil_of_mem (a := (⟨0, by decide⟩ : HandleSeams)) (by simp)

end

open OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
open OAI.CategoryTheory.DG.DerivedBimodule

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}
variable (p : ActionComparison t)

open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

abbrev lowerBimodule :
    CategoryTheory.HorizontalBar.Bimodule (bandAlgebra p.classic .identity centralBand.flip)
      (bandAlgebra p.classic .identity crossBand) :=
  (LabeledEvaluation.handleColors p.classic).bimodule lowerLayout

abbrev includeLowerSource (i : HandleSeams) :
    DerivedHom (s.chart i (handleSeam_lt_six i)).coefficientRing (lowerBimodule p).vertex :=
  (LabeledEvaluation.handleColors p.classic).enter lowerLayout i i.property

abbrev includeLowerTarget (t : FurtherLocalization k s w) (i : HandleSeams) :
    DerivedHom (s.localizedVertex i).target (RestorationBars.lowerBimodule
        t.labeledDiagram).vertex :=
  RestorationBars.lowerVertexMap t.labeledDiagram i i.property

open IncidenceBars (compatibleFamily_enter)

omit [CategoryTheory.HorizontalBar.HasUniversalBars] in
lemma compatibleFamilyH :
    RestorationSquare.CompatibleFamily (fun i : HandleSeams => quasiFunctorClass
        (includeLowerSource p i)) := by
  let T := LabeledEvaluation.handleColors p.classic
  have h := compatibleFamily_enter p.classic
    ((lowerTile 0 0).context false (T.admits lowerLayout 0 0).vertices_sub)
  exact {
    preservesAdNilpotence := fun i => h.preservesAdNilpotence (.site i i.property)
    adj := fun i j d => h.adj (.site i i.property) (.site j j.property)
      (fun e => d (Subtype.ext (Cell.site.inj e))) }

variable [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

abbrev rangeBase (s : PantsLocalizations g d) (i : HandleSeams) :=
  (s.chart i (handleSeam_lt_six i)).coefficientRing

abbrev rangeTop (s : PantsLocalizations g d) (i : HandleSeams) := (s.localizedVertex i).target

abbrev rangeMid (i : HandleSeams) :=
  (handleFactorizations p i (handleSeam_lt_six i)).enhancedAlgebra

abbrev rangeExtensionMap (i : HandleSeams) :
    Morita.AlgebraMorphism (rangeBase s i) (rangeMid p i) :=
  (handleFactorizations p i (handleSeam_lt_six i)).enhance

abbrev rangeComparisonMap (i : HandleSeams) :
    Morita.AlgebraMorphism (rangeMid p i) (rangeTop s i) :=
  (handleFactorizations p i (handleSeam_lt_six i)).comparison

structure LowerFactorization where
  mid : Morita.DGAlgebra
  extensionMap : DerivedHom (lowerBimodule p).vertex mid
  comparisonMap : DerivedHom mid (RestorationBars.lowerBimodule t.labeledDiagram).vertex
  factorsThroughExtension : CategoryTheory.HorizontalBar.FactorsThroughExtension (bandMap p .identity centralBand.flip) (bandMap p .identity crossBand)
    (ofBimodule (lowerBimodule p)) (ofBimodule (RestorationBars.lowerBimodule t.labeledDiagram)) extensionMap comparisonMap
  bot : CategoryTheory.HorizontalBar.Marking (lowerBimodule p).vertex (Morita.tensorFamily (rangeBase s))
  middleMark : CategoryTheory.HorizontalBar.Marking mid (Morita.tensorFamily (rangeMid p))
  top : CategoryTheory.HorizontalBar.Marking (RestorationBars.lowerBimodule t.labeledDiagram).vertex (Morita.tensorFamily (rangeTop s))
  entrance : CategoryTheory.HorizontalBar.MarkedTensorFactors (l := Finset.univ.toList) bot (fun i _ => includeLowerSource p i)
  exit : CategoryTheory.HorizontalBar.MarkedTensorFactors (l := Finset.univ.toList) top (fun i _ => includeLowerTarget t i)
  first : CategoryTheory.HorizontalBar.DenotesUnder bot middleMark extensionMap (Morita.tensorMapFamily (rangeExtensionMap p))
  second : CategoryTheory.HorizontalBar.DenotesUnder middleMark top comparisonMap (Morita.tensorMapFamily (rangeComparisonMap p))

def lowerFactorizations :
    VertexFactorizations (LabeledEvaluation.handleColors p.classic)
      (LabeledEvaluation.signedColors t.labeledDiagram) (bandComparison p .identity)
      (rangeMid p) (rangeExtensionMap p) (rangeComparisonMap p) := by
  intro i
  apply CategoryTheory.HorizontalBar.MarkedExtension.raw (HandleAscent.handleFactorization p i
      (handleSeam_lt_six i)).denotes_extension (HandleAscent.handleFactorization p i
      (handleSeam_lt_six i)).denotes_comparison
  rw [LabeledEvaluation.singleVertex_bimoduleClass, LabeledEvaluation.singleVertex_bimoduleClass]
  exact (factorsAtVertexH p i).final p

def aggregateLower : LowerFactorization p := by
  obtain ⟨_, bot, top, i, e, ⟨mid, sharp, rise, hike, c, f, g⟩⟩ := (lowerFactorizations p).total
  exact ⟨mid, rise, hike, c, bot, sharp, top, i, e, f, g⟩

variable {p}

lemma LowerFactorization.denotes_comparison (n : LowerFactorization p) :
    CategoryTheory.HorizontalBar.HasMarkings n.comparisonMap (handleMap (handleFactorizations p)) :=
  n.second.via

lemma LowerFactorization.composite_eq (n : LowerFactorization p) (i : HandleSeams) :
    quasiFunctorClass (includeLowerSource p i) ≫ₜ quasiFunctorClass n.extensionMap ≫ₜ
      quasiFunctorClass n.comparisonMap =
      (s.chart i (handleSeam_lt_six i)).comparison.algebraClass ≫ₜ quasiFunctorClass
        (includeLowerTarget t i) :=
  (CategoryTheory.HorizontalBar.MarkedTensorFactors.flow n.entrance n.exit n.first n.second i).trans
    (congrArg (· ≫ₜ quasiFunctorClass (includeLowerTarget t i))
      ((OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp ..).symm.trans (ofMorphism_eq.mpr (handleFactorizations p i (handleSeam_lt_six i)).via)))

variable (p)

abbrev centralSource (s : PantsLocalizations g d) := (s.chart 3 (by decide)).coefficientRing

abbrev centralTarget (s : PantsLocalizations g d) := (s.localizedVertex 3).target

section
omit [CategoryTheory.HorizontalBar.HasUniversalBars] [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

def exterior :
    CategoryTheory.HorizontalBar.AlgebraIso (bandAlgebra t.labeledDiagram .identity emptyBand)
      (bandAlgebra p.classic .mirror emptyBand) :=
  (emptyBandAlgebraIso _ rfl).symm.trans (emptyBandAlgebraIso _ rfl)

lemma exterior_zigzagIso : CategoryTheory.HorizontalBar.ZigzagIso (exterior p) :=
  (emptyBandZigzagIso (TileDiagram.evaluation t.labeledDiagram .identity)
      (S := emptyBand) rfl).symm.trans (emptyBandZigzagIso _ rfl)

end

def centralClass :
    CategoryTheory.HorizontalBar.BimoduleClass (bandAlgebra t.labeledDiagram .identity emptyBand)
      (bandAlgebra p.classic .mirror centralBand) (centralSource s) :=
  (centralPartition.vertexClass p.classic central_allowed).restrictLeft (exterior p).hom

omit [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra] in
lemma centralClass_right :
    (centralClass p).right = (centralPartition.vertexClass p.classic central_allowed).right :=
  right_restrictLeft ..

omit [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra] in
lemma exterior_square :
    (exterior p).hom ≫ bandMap p .mirror emptyBand = 𝟙 _ := by
  rw [←cancel_epi (emptyBandAlgebraIso (TileDiagram.evaluation t.labeledDiagram .identity)
        (S := emptyBand) rfl).hom]
  exact CategoryTheory.HorizontalBar.InitialUnit.uniq ..

structure CentralFactorization where
  extensionMap : DerivedHom (centralSource s) (handleFactorizations p 3 (by decide)).enhancedAlgebra
  comparisonMap : DerivedHom (handleFactorizations p 3 (by decide)).enhancedAlgebra (centralTarget s)
  factorsThroughExtension : CategoryTheory.HorizontalBar.FactorsThroughExtension (𝟙 _) (bandMap p .mirror centralBand)
    (centralClass p) (RestorationBars.vertexClass t.labeledDiagram centralPartition) extensionMap comparisonMap
  first : Represents extensionMap (handleFactorizations p 3 (by decide)).enhance
  second : Represents comparisonMap (handleFactorizations p 3 (by decide)).comparison

def aggregateCentral : CentralFactorization p := by
  have h := ((factorsAtVertexA p).final p).pull
    (a' := 𝟙 _) (b' := bandMap p .mirror centralBand)
    (exterior_zigzagIso p) (.refl _) (.refl _) (.refl _)
    ((exterior_square p).trans (_root_.CategoryTheory.Category.id_comp _).symm)
    ((_root_.CategoryTheory.Category.id_comp _).trans (_root_.CategoryTheory.Category.comp_id _).symm)
  erw [CategoryTheory.HorizontalBar.BimoduleClass.pull_id, pull_left] at h
  exact ⟨_, _, h, (HandleAscent.handleFactorization p 3 (by decide)).denotes_extension,
      (HandleAscent.handleFactorization p 3 (by decide)).denotes_comparison⟩

variable {p}

lemma CentralFactorization.denotes_comparison (n : CentralFactorization p) :
    CategoryTheory.HorizontalBar.HasMarkings n.comparisonMap (handleFactorizations p 3
        (by decide)).comparison :=
  (CategoryTheory.HorizontalBar.DenotesUnder.direct n.second).via

lemma CentralFactorization.composite_eq (n : CentralFactorization p) :
    quasiFunctorClass n.extensionMap ≫ₜ quasiFunctorClass n.comparisonMap =
      (s.chart 3 (by decide)).comparison.algebraClass := by
  rw [←n.first,←n.second,←OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp]
  exact ofMorphism_eq.mpr (handleFactorizations p 3 (by decide)).via

end HorizontalDescent.HandleAscent

end

end OAI.Geometry.ExoticSphere
