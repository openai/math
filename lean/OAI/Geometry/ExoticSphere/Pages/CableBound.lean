import OAI.Geometry.ExoticSphere.Charge.CableCoefficient
import OAI.Geometry.ExoticSphere.Charge.TorusLines
import OAI.Geometry.ExoticSphere.Pages.CableLocalization
import OAI.Geometry.ExoticSphere.Pages.CableOverlap

/-!
The separating seam, torus lines and joint localization give the cofiber bound for the cable action.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.CableAction
open OAI.Algebra.BigradedComplex Incidence
open Excision.ChamberOverlap PageEstimates Skein.VacuumPlacement
open Skein.EnhancedSewing Decomposition Manifold.Collars.InteriorCuts AnnularWords Charge.Collar
  CableEvaluation

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {rail : CylinderOps} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd models R)
    ()}
    {r : HeightSplitting} {P : SeamDecomposition r} (F : CollarData H rail pin P)
    {t : Overlap.CableEmbedding P} (u : BoundaryAttachment t)
    (dock : ∀ i z w, u.ambientEmbedding.f (i, z, w) = (negativePortPiece P 7).body.innerCollar
      ((P.seamBoundary 7).chart (cableSlots i) z, scaledDepth w))

include dock in
lemma slot_placement_eq :
    Overlap.slots (negativePortPiece P 7) u.ambientEmbedding = Charge.Cable.cablePlacement F := by
  refine Placement.ext fun i => ?_
  unfold Overlap.slots Charge.Cable.cablePlacement
  dsimp only
  apply congrArg
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨z, w⟩
  change u.ambientEmbedding.f (i, z, w) = _
  apply (negativePortPiece P 7).interiorInclusion_embedding.injective
  obtain ⟨k, h, e⟩ := (F.v 7).chart (cableSlots i) z w
  rw [dock, Manifold.Collars.CollaredPiece.interiorInclusion_innerCollar, e]
  exact congrArg _ (Subtype.ext h.symm)

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

variable (C : AlgebraAction R .lifted) {L : PageResolution.PageSummands H R 2}
  {b : L.page.CornerData}
    (s : RearComparison pantsEnds.splitCylinder (diagonalSplitting b))

include dock in
lemma fill_eq_cableAction :
    (Overlap.overlap C s u).fill.algebraClass = Charge.Cable.raw F C := by
  rw [Overlap.fill_slotAction]
  unfold Overlap.slotAction
  rw [slot_placement_eq F u dock]
  rfl

def cableComparison (h : CentralDegreeZero (Charge.Cable.slotTrace F))
    (z : CategoryTheory.BigradedDG.Morita.FractionCalculus) (m : CableLocalization F) :
    CoefficientFactorization (Overlap.overlap C s u) (Charge.Cable.cableAction F C h z m) :=
  Charge.Cable.coefficientComparison F C h z m _ (fill_eq_cableAction F u dock C s)

end Pages.CableAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.VacuumPlacement Skein.EnhancedSewing Decomposition AnnularWords Charge.Collar
  CableEvaluation Manifold.Collars.InteriorCuts
open Annulus.BandDuality CuffActions

section
variable (R : PhasedCategories) (A B : Manifold.Collars.CollaredPiece 2)

lemma single_send (p : Manifold.Collars.OrientedEmbedding A.inside B.inside)
    (x : PhasedTangle (nil .lifted A)) :
    (pushforward R .lifted A B p).Represents x
      ((DisjointPlacements.single (A := A) (N := B) p).wire (fun _ => x)) := by
  unfold DisjointPlacements.wire
  rw [DisjointPlacements.single_op R.emptyBoundaryOps]
  exact pushforward_sends ..

lemma twin_send (p : Skein.TangleCategory.SplitPlace A.inside A.inside B.inside)
    (x : Bool → PhasedTangle (nil .lifted A)) :
    (binaryPushforward R .lifted A A B p).Represents (x false, x true)
      ((DisjointPlacements.binary (N := B) (fun _ => A) p).wire x) := by
  rw [DisjointPlacements.wire_binary R.emptyBoundaryOps]
  exact binaryPushforward_sends ..

end

def AnnularIndices : Bool → Type
  | false => Unit
  | true => Bool

instance (i : Bool) : Finite (AnnularIndices i) := by
  cases i <;> unfold AnnularIndices <;> infer_instance

def slotIndex : ∀ i, AnnularIndices i → Fin 3
  | false => fun _ => 0
  | true => fun | false => 1 | true => 2

lemma slotIndex_partition : Skein.PhasedTangle.InputPartition slotIndex := by
  constructor
  · rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ h <;> cases i <;> cases j <;> cases h <;> rfl
  · intro i
    fin_cases i
    · exact ⟨⟨false, ()⟩, rfl⟩
    · exact ⟨⟨true, false⟩, rfl⟩
    · exact ⟨⟨true, true⟩, rfl⟩

lemma identity : Skein.PhasedTangle.InputPartition (fun (_ : Unit) (i : Fin 3) => i) :=
  ⟨by rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ e; exact congrArg _ e, fun i => ⟨⟨(), i⟩, rfl⟩⟩

abbrev torusPlacement :
    DisjointPlacements (fun _ : Bool => torusModelCylinder) twoTorusBands.withoutBoundary :=
  .binary _ pairedInsertion

variable (t : AnnulusAttachments)

def annularPlacement : ∀ i, DisjointPlacements (fun _ : AnnularIndices i => annulusModelCylinder) torusModelCylinder
  | false => .single t.one.embedding
  | true => .binary _ (pairedInsertionMap t.two)

abbrev pageInclusion :
    DisjointPlacements (fun _ : Unit => cuffCylinder) twoTorusBands.withoutBoundary :=
  .single t.embedding

abbrev compositePlacement :
    DisjointPlacements (fun _ : Fin 3 => annulusModelCylinder) twoTorusBands.withoutBoundary :=
  (pageInclusion t).subst identity (fun _ => cuffPlacements)

lemma compositePlacement_e (i : Fin 3) :
    ((compositePlacement t).e i).f = t.embedding.f ∘ (cuffPlacements.e i).f :=
  congrArg Manifold.Collars.OrientedEmbedding.f ((pageInclusion t).e_subst identity
      (fun _ => cuffPlacements) () i)

lemma placements_eq :
    torusPlacement.subst (L := fun _ => annulusModelCylinder) slotIndex_partition (annularPlacement t) =
      compositePlacement t := by
  apply DisjointPlacements.subst_eq
  intro i j
  rw [compositePlacement_e]
  funext p
  obtain ⟨xy, w⟩ := p
  cases i with
  | false => exact (t.front xy w).symm
  | true =>
    cases j
    · change ((1 : Fin 2), t.two.embedding.f ((halves models.annulus).l.f (xy, w))) = _
      rw [halves_left]
      exact (t.mid xy w).symm
    · change ((1 : Fin 2), t.two.embedding.f ((halves models.annulus).r.f (xy, w))) = _
      rw [halves_right]
      exact (t.upper_apply xy w).symm

abbrev coreLabels := Fin 3 → PhasedTangle (nil .lifted annulusModelCylinder)

def torusLabel (x : coreLabels) (i : Bool) : PhasedTangle (nil .lifted torusModelCylinder) :=
  (annularPlacement t i).wire (fun j => x (slotIndex i j))

lemma placed_labels_eq (x : coreLabels) :
    torusPlacement.wire (torusLabel t x) = (pageInclusion t).wire
      (fun _ => cuffPlacements.wire x) := by
  calc
    _ = (torusPlacement.subst (L := fun _ => annulusModelCylinder) slotIndex_partition (annularPlacement t)).wire x :=
      (torusPlacement.wire_subst ..).symm
    _ = _ := by
      rw [placements_eq]
      exact (pageInclusion t).wire_subst ..

variable (R : PhasedCategories)

lemma pageInclusion_sends (x : coreLabels) :
    (pushforward R .lifted cuffCylinder twoTorusBands.withoutBoundary t.embedding).Represents
      (cuffPlacements.wire x) (torusPlacement.wire (torusLabel t x)) := by
  rw [placed_labels_eq]
  exact single_send R cuffCylinder twoTorusBands.withoutBoundary t.embedding _

lemma tensorEquiv_sends (x : coreLabels) :
    (tensorEquiv R).Represents (torusLabel t x false, torusLabel t x true)
      (torusPlacement.wire (torusLabel t x)) :=
  twin_send R torusModelCylinder twoTorusBands.withoutBoundary pairedInsertion _

variable {R} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {rail : CylinderOps}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd models R) ()}
    {S : AnnularAction H rail pin} {T : TorusLines S} {Z : AnnulusInTorus models}
    (D : CategoryAction R .lifted)

def annularLabels (k : AnnularModelAt R rail models .lifted) (w : Fin 3 → Word .lifted) :
    coreLabels :=
  fun i => k.words.obj (w i)

variable {k : AnnularModelAt R rail models .lifted}

include D

lemma exists_bounded_image (l : GeneratedByLines Z T k) (w : Fin 3 → Word .lifted) :
    ∃ y, (loc S).Represents (torusLabel t (annularLabels k w) false,
        torusLabel t (annularLabels k w) true) y ∧
      ((localizedHull S).tensor (localizedHull S)).GeneratedByBasepointAndOrthogonal y := by
  obtain ⟨u, s, f⟩ := l.bounded_inserted_core D t.one (w 0) (torusLabel t (annularLabels k w) false)
    (single_send R annulusModelCylinder torusModelCylinder t.one.embedding _)
  obtain ⟨v, r, g⟩ :=
    l.bounded_inserted_core D t.two ((w 1).append (w 2)) (torusLabel t (annularLabels k w) true)
    (pair_send D k t.two (w 1) (w 2) _
      (twin_send R annulusModelCylinder torusModelCylinder (pairedInsertionMap t.two) (fun j => annularLabels k w (slotIndex true j))))
  exact ⟨(u, v), PointedFunctor.represents_tensor s r, f.tensor g⟩

variable {r : HeightSplitting} {P : SeamDecomposition r} {p : Overlap.CableEmbedding P}

lemma exists_generator_image (l : GeneratedByLines Z T k) (u : BoundaryAttachment p)
    (w : Fin 3 → Word .lifted) :
    ∃ a x y, (Seam.includeWest R p).Represents (cuffPlacements.wire (annularLabels k w)) a ∧
      (pairedAction R u).Represents x a ∧ (loc S).Represents x y ∧
        ((localizedHull S).tensor (localizedHull S)).GeneratedByBasepointAndOrthogonal y := by
  obtain ⟨y, m, f⟩ := exists_bounded_image u.annulusAttachments D l w
  obtain ⟨a, s⟩ :=
    (pushforward R .lifted twoTorusBands.withoutBoundary p.W.withoutBoundary
        u.torusEmbedding).representable
    (torusPlacement.wire (torusLabel u.annulusAttachments (annularLabels k w)))
  refine ⟨a, _, y, ?_, PointedFunctor.represents_compose
      (tensorEquiv_sends u.annulusAttachments R _) s, m, f⟩
  rw [Seam.includeWest, pushforward_isotopic D _ _ u.isotopic]
  erw [pushforward_comp D cuffCylinder twoTorusBands.withoutBoundary p.W.withoutBoundary]
  exact PointedFunctor.represents_compose (pageInclusion_sends u.annulusAttachments R _) s

omit D

variable {F : Skein.TangleOperad.PerfectAction H R}

lemma panelHull_sends (B : F.action.OperadLaws) (w : Fin 3 → Word .lifted) :
    (Seam.panelHull H R).embed.Represents (cuffPlacements.wire (annularLabels k w))
      (wordObject F k w) :=
  (PointedFunctor.represents_pointedFunctor (cuffHull H R .lifted).inclusion emptyTangle
      _).change_right
    (cuffPlacements.actual B (annularLabels k w)).symm

variable {L : PageResolution.PageSummands H R 2} {B : F.action.OperadLaws}
    (g : CuffSimples pantsEnds F B k L)
    (d : DiagonalSplitting L.page) (c : F.Comparison B)

include D

lemma generatorBounds (l : GeneratedByLines Z T k) (u : BoundaryAttachment p) :
    GeneratorBounds (Seam.includeWest R p) (Seam.panelHull H R) (Seam.vacuumEquiv g d c).equiv
      (pairedAction R u) (loc S) := by
  intro i
  obtain ⟨w, ⟨e⟩⟩ := g.retract i
  obtain ⟨a, x, y, m⟩ := exists_generator_image D l u w
  exact ⟨_, _, _, a, x, y, Seam.vacuumEquiv_sends g d c i, e.retractOfCopies, panelHull_sends B w,
      m⟩

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap PageEstimates
  Skein.VacuumPlacement Skein.EnhancedSewing Decomposition AnnularWords Charge.Collar
  CableEvaluation Manifold.Collars.InteriorCuts CuffActions

variable {R : PhasedCategories} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {rail : CylinderOps} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd models R)
    ()}
    {r : HeightSplitting} {P : SeamDecomposition r} {p : Overlap.CableEmbedding P}
    {F : CollarData H rail pin P} {c : CableCoefficient F}
    {L : PageResolution.PageSummands H R 2}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma test_bounds {A : Morita.DGAlgebra} {I : Type} {B : Morita.IndexedCategory I} {j}
    (t : Morita.PointedBimodule A B () j)
    (h : t.kernelClass.PreservesEvaluation ∧ ∀ i, t.kernelClass.BoundedByBasepoint i) :
    (∀ N, Function.Bijective (t.pairRight N)) ∧
      ∀ (N : Morita.RightModule A) (g : Degree),
        (∀ z : N.cohomology () (), Morita.Homogeneous g z → z = 0) → ∀ i,
          ∀ x : (N ⊚ t.bimodule).cohomology () i, Morita.Homogeneous g x → x = 0 := by
  refine ⟨fun N => ?_, fun N d e i => (h.2 i).at_grade N d e⟩
  have c : Morita.Bimodule.RepresentsColumn t.point :=
    KernelClass.PreservesEvaluation.corep (X := atObject A ()) (Y := atObject B j) (P := t) h.1
  rw [funext (t.pairRight_eq N)]
  exact c.barPairing_bij N ()

private lemma of_class_eq {b : L.page.CornerData} {q : CableEmbedding b models P}
    (t : EvaluationFactorization q rail) (m : CoefficientFactorization q c)
    (h : (t.evaluation m).kernelClass.PreservesEvaluation ∧ ∀ i,
        (t.evaluation m).kernelClass.BoundedByBasepoint i) :
    t.EvaluationIso m :=
  ⟨(test_bounds _ h).1, (test_bounds _ h).2⟩

section
variable {b : L.page.CornerData}
    (s : RearComparison pantsEnds.splitCylinder (diagonalSplitting b))
    (g : Seam.VacuumEquiv b)
    (C : AlgebraAction R .lifted) (u : BoundaryAttachment p)
    (h : PageResolution.GeometricStacking R rail 2)
    (D : CategoryAction R .lifted) (w : FlankingBC R .lifted)
    (l : L.page.category.PositiveGenerators L.page.simple)
    (m : CoefficientFactorization (Overlap.overlap C s u) c)

lemma localized_class_eq :
    ((Seam.seamFactorization s g C u h D w l).evaluation m).kernelClass =
      ((factorMap F m.localization).pointed ()).rightAdjoint ≫ᶜ Seam.westernModule g C u := by
  rw [EvaluationFactorization.evaluation, KernelClass.comp_eq,
      PointedFunctor.rightAdjoint_pointedFunctor m.rightAdjoint]
  exact congrArg _ (Seam.westernModule_eq g C u)

lemma bound_of_generators (z : Morita.FractionCalculus)
    (t : GeneratorBounds (Seam.includeWest R p) (Seam.panelHull H R) g.equiv (pairedAction R u)
        (loc F.annular)) :
    (Seam.seamFactorization s g C u h D w l).EvaluationIso m := by
  apply of_class_eq (L := L)
  exact
    transport_bound (Seam.includeWest R p) (Seam.panelHull H R) g.equiv (Overlap.outerAction C u) ((factorMap F m.localization).pointed ())
      (pairedAction R u) (loc F.annular) t (cornerBaseChange F.annular z) (pairedAction_iso D u).fullyFaithful
      (tensorPair C).asPointedFunctor (pairIdentification C).iso (outerAction_eq C u) (factor F z (pairIdentification C) m.localization)
      (localized_class_eq s g C u h D w l m)

end

variable {Frost : Skein.TangleOperad.PerfectAction H R} {B : Frost.action.OperadLaws}
    {T : TorusLines F.annular} {Z : AnnulusInTorus models}
    {k : AnnularModelAt R rail models .lifted}

theorem localized_bound
    (z : Morita.FractionCalculus)
    (k₀ : GeneratedByLines Z T k)
    (g : CuffSimples pantsEnds Frost B k L)
    (d : DiagonalSplitting L.page) (e : Frost.Comparison B)
    (s : RearComparison pantsEnds.splitCylinder (diagonalSplitting (Cuffs.binding g d)))
    (C : AlgebraAction R .lifted) (u : BoundaryAttachment p)
    (h : PageResolution.GeometricStacking R rail 2)
    (D : CategoryAction R .lifted) (w : FlankingBC R .lifted)
    (l : L.page.category.PositiveGenerators L.page.simple)
    (m : CoefficientFactorization (Overlap.overlap C s u) c) :
    (Seam.seamFactorization s (Seam.vacuumEquiv g d e) C u h D w l).EvaluationIso m :=
  bound_of_generators s _ C u h D w l m z (generatorBounds D g d e k₀ u)

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.LocalizedCable
open Skein.EnhancedSewing Decomposition AnnularWords SlotActions

theorem generatedByLines {R : PhasedCategories} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    {F : Skein.TangleOperad.PerfectAction H R} {r : HeightSplitting}
    {P : SeamDecomposition r} {m : PlacementData models P} {b : CylinderOps} {d : PhaseErasure R}
    {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd models R) ()}
      {s : PhasedActions H b pin m (rawForgetPhase models P d)} {K : F.action.OperadLaws}
    (C : s.ChargedRepresentatives) (w : ActionComparison s K)
      (g : Annulus.MixedDiagrams.MixedEvaluation F.action)
    (palette : C.chargeLabels = s.bare.localizedLabels g)
    (Z : AnnulusInTorus models) (k : AnnularModelAt R b models .lifted) :
    GeneratedByLines Z C.tiles k :=
  C.localizedWord_occurs w g palette k Z

end Pages.LocalizedCable

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

def cableDecomposition :
    CableEvaluation.EvaluationFactorization cableOverlap Excision.bandAdjunctions.cylinderOps :=
  Seam.seamFactorization (P := Decomposition.Seams.decomposition) (L := Checkerboard.threeCuffPage)
    (b := cuffBinding .three) (r₀ := Excision.bandAdjunctions.cylinderOps)
    Cuffs.pairingIdentification (Seam.vacuumEquiv Cuffs.three_cuff_block Cuffs.threeCuffPairing
        Annulus.MixedDiagrams.fits)
    (Excision.Phase.algebraAction .lifted) Overlap.cableVertex.boundaryCharts
    (Checkerboard.slab_duality Manifold.PlanarMulticurve.oneToThree_two)
      (Excision.Phase.placementAction .lifted)
      (Annulus.ParallelCores.separated_overlap_base_change .lifted) (simple_lines .three)

end Pages

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

def cableAction : CableEvaluation.CoefficientFactorization cableOverlap Charge.cableCoefficient :=
  CableAction.cableComparison (L := Checkerboard.threeCuffPage) (b := cuffBinding .three)
    Charge.localizedCollars Overlap.cableVertex.boundaryCharts Overlap.cableVertex.agrees_on_cuffs
    (Excision.Phase.algebraAction .lifted) Cuffs.pairingIdentification
    Charge.Cable.trace_regular CategoryTheory.BigradedDG.moduleLocalization Charge.Cable.pairAlgebra

end Pages

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages

theorem LocalizedCable.core_generated_by_lines :
    LocalizedCable.GeneratedByLines Annulus.annularHolonomy.inclusion Charge.torusLines
      (Annulus.parallelCores.model .lifted) :=
  LocalizedCable.generatedByLines (s := Charge.Localization.collarSystem.localization)
    (F := Annulus.MixedDiagrams.diagramActions)
    Charge.TorusLines.classification Charge.Localization.collarSystem.actions
      Annulus.MixedDiagrams.mixedEvaluation rfl Annulus.annularHolonomy.inclusion
      (Annulus.parallelCores.model .lifted)

theorem localized_cable_bound : cableDecomposition.EvaluationIso cableAction :=
  LocalizedCable.localized_bound (F := Charge.localizedCollars) (c := Charge.cableCoefficient)
    CategoryTheory.BigradedDG.moduleLocalization LocalizedCable.core_generated_by_lines
    Cuffs.three_cuff_block Cuffs.threeCuffPairing Annulus.MixedDiagrams.fits
      Cuffs.pairingIdentification
    (Excision.Phase.algebraAction .lifted) Overlap.cableVertex.boundaryCharts
    (Checkerboard.slab_duality Manifold.PlanarMulticurve.oneToThree_two)
      (Excision.Phase.placementAction .lifted)
      (Annulus.ParallelCores.separated_overlap_base_change .lifted) (simple_lines .three)
    cableAction

end Pages

end

end OAI.Geometry.ExoticSphere
