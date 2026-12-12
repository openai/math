import OAI.CategoryTheory.HorizontalBar.MarkedComparison
import OAI.Geometry.ExoticSphere.HorizontalDescent.MarkedRestoration

/-!
The comparison on each slot admits a spanning decomposition in cohomology. Tensoring assembles the
individual bridges.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace HorizontalDescent
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds AxisComparison
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp
  Morita.AlgebraFactorization.factorMap
namespace BridgeSpanning

variable {J L R D : Morita.DGAlgebra} {l : Morita.AlgebraMorphism J L}
  {r : Morita.AlgebraMorphism J R} {f : Morita.AlgebraMorphism J D}
variable (u : Morita.AlgebraFactorization l f) (v : Morita.AlgebraFactorization r f)
  (P : Set (Morita.AlgebraCohomology R))
variable {M : Morita.RightModule J} {g : Degree}

def HomogeneousDifference (g : Degree) (x : Morita.Cohomology (f.extensionComplex M)) : Prop :=
  ∃ y z, Morita.Homogeneous g y ∧ Morita.Homogeneous g z ∧ Morita.FractionSpan l Set.univ y ∧
    Morita.FractionSpan r P z ∧
    u.cohomMap M y - v.cohomMap M z = x

lemma homogeneousDifference_zero : HomogeneousDifference u v P g (M := M) 0 :=
  ⟨0, 0, .zero, .zero, .zero, .zero, by rw [map_zero, map_zero, sub_zero]⟩

lemma homogeneousDifference_add {x y : Morita.Cohomology (f.extensionComplex M)}
    (hx : HomogeneousDifference u v P g x) (hy : HomogeneousDifference u v P g y) :
    HomogeneousDifference u v P g (x+y) := by
  obtain ⟨a, b, ga, gb, ra, rb, rfl⟩ := hx
  obtain ⟨c, d, gc, gd, rc, rd, rfl⟩ := hy
  exact ⟨_, _, ga.add gc, gb.add gd, ra.add rc,
      rb.add rd, by rw [map_add, map_add, add_sub_add_comm]⟩

lemma homogeneousDifference_left (L₀ : JetBounds.ExteriorBasis l) {x : Morita.Cohomology (l.extensionComplex M)}
    (hx : Morita.Homogeneous g x) :
    HomogeneousDifference u v P g (u.cohomMap M x) := by
  refine ⟨x, 0, hx, .zero, ?_, .zero, by rw [map_zero, sub_zero]⟩
  obtain ⟨s, a, -, rfl⟩ := L₀.freeBasis.basis.spans M g x hx
  exact Finset.sum_induction _ (Morita.FractionSpan l Set.univ) (fun _ _ => Morita.FractionSpan.add)
    Morita.FractionSpan.zero
    (fun i _ => .generator (a i) (L₀.basis i) trivial)

lemma exists_decomposition (x : M.cohomology () ()) (z : Morita.AlgebraCohomology D) :
    (u.factorMap M).cohomMap (u.factor.burst (l.pointedBimodule.pairRight M x) z) =
    f.burst x z := by
  change (u.factorMap M).cohomMap (l.pointedBimodule.pairRight M x ⋈ u.factor.mark () ◁ z.val) =
    x ⋈ f.mark () ◁ z.val
  rw [← Morita.barPairing_rightAction, Morita.Zigzag.rightAction]
  change u.cohomMap M (l.pointedBimodule.pairRight M x) ◁ z.val = _
  rw [u.map_point, Morita.PointedBimodule.pairRight_eq]
  exact Morita.barPairing_rightAction ..

lemma homogeneousDifference_right {j : Degree} {x : M.cohomology () ()}
    {z : Morita.AlgebraCohomology R} (hx : Morita.Homogeneous (g - j) x)
    (hz : Morita.Homogeneous j z.val) (mem : z ∈ P) :
    HomogeneousDifference u v P g (f.burst x (v.factor.ring z)) := by
  have neg : r.burst (-x) z = -r.burst x z :=
    map_neg (Morita.barPairing.flip (r.mark () ◁ z.val)) x
  refine ⟨0, _, .zero, ?_, .zero, .generator (-x) z mem, ?_⟩
  · rw [neg]
    apply Submodule.neg_mem
    have h := hx.barPairing ((r.degree_mark ()).rightAction hz)
    rw [zero_add, sub_add_cancel] at h
    exact h
  · rw [map_zero, neg, map_neg, sub_neg_eq_add, zero_add, v.map_generator]

variable (L₀ : JetBounds.ExteriorBasis l) (R₀ : JetBounds.ExteriorBasis r) {n : ℤ}
include L₀ R₀

omit L₀ R₀ in
lemma delta_coeff (g) (s) : totalDegree (g - exteriorDegree s) = totalDegree g - s.card := by
  rw [← delta_exteriorDegree]
  change g.1 - (exteriorDegree s).1 + (g.2 - (exteriorDegree s).2) = g.1 + g.2 -
    ((exteriorDegree s).1 + (exteriorDegree s).2)
  omega

lemma decompose_basisTerm (P₀ : ∀ i, R₀.basis {i} ∈ P) (m : M.VanishesBelow n)
    (low : totalDegree g ≤ n+1)
    (s : Finset ℕ) (y : Morita.Cohomology (l.extensionComplex M)) (hy : Morita.Homogeneous
        (g - exteriorDegree s) y) :
    HomogeneousDifference u v P g ((u.factorMap M).cohomMap
      (y ⋈ u.factor.mark () ◁ (v.factor.ring (R₀.basis s)).val)) := by
  rcases lt_trichotomy s.card 1 with h | h | h
  · have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [exteriorDegree, Finset.sum_empty, sub_zero] at hy
    rw [R₀.unit, map_one, show (1 : Morita.AlgebraCohomology D).val = D.one () from rfl,
        Morita.rightAction_one]
    exact homogeneousDifference_left u v P L₀ hy
  · have ok : totalDegree (g - exteriorDegree s) < n + 1 := by rw [delta_coeff]; omega
    obtain ⟨x, gx, rfl⟩ := (L₀.strict m).surj ok hy
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    change HomogeneousDifference u v P g ((u.factorMap M).cohomMap
        (u.factor.burst (l.pointedBimodule.pairRight M x) _))
    rw [exists_decomposition]
    exact homogeneousDifference_right u v P gx (R₀.freeBasis.degree {i}) (P₀ i)
  · have ok : totalDegree (g - exteriorDegree s) < n := by rw [delta_coeff]; omega
    rw [L₀.strict.relativeBound.apply_zero m () () ok hy, map_zero, LinearMap.zero_apply, map_zero]
    exact homogeneousDifference_zero ..

lemma homogeneousDifference_of_bounded (P₀ : ∀ i, R₀.basis {i} ∈ P) (m : M.VanishesBelow n)
    (low : totalDegree g ≤ n+1)
    (sq : Morita.BaseChangeSquare l r u.factor v.factor) (x : Morita.Cohomology (f.extensionComplex M))
      (hx : Morita.Homogeneous g x) :
    HomogeneousDifference u v P g x := by
  have swap : Morita.BaseChangeSquare r l v.factor u.factor :=
    ⟨⟨sq.commutes.some.symm⟩, sq.vertical, sq.horizontal⟩
  have e := RestorationSquare.extensionBasis_across swap R₀.freeBasis
  obtain ⟨y, rfl⟩ := ((u.factorMap M).bijective () ()).surjective x
  have gy := (u.factorMap M).cohomMap.reflects_degree ((u.factorMap M).bijective () ()).injective hx
  obtain ⟨s, a, ga, rfl⟩ := e.basis.spans (M ⊚ l.bimodule) g y gy
  rw [map_sum]
  exact Finset.sum_induction _ (HomogeneousDifference u v P g)
    (fun _ _ => homogeneousDifference_add u v P)
    (homogeneousDifference_zero ..) (fun i _ => decompose_basisTerm u v P L₀ R₀ P₀ m low i (a i) (ga i))

end BridgeSpanning

theorem bridge_spans {E : Morita.DGAlgebra} {r : SlotEstimate E} (w : TorusAction r) {s}
    (p : w.BaseChangeDiagramAt s) :
    LowDegreeSurjectivity p (generators r) := fun _ _ m _ low x hx =>
  BridgeSpanning.homogeneousDifference_of_bounded p.left p.right (generators r)
    r.exteriorBasis r.exteriorBasis (fun i => ⟨i, rfl⟩) m low p.baseChange x hx

end HorizontalDescent

end

end OAI.Geometry.ExoticSphere

/-! Orienting toward the high vertex. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open BigradedTrace SlotAction TileDiagram OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

namespace TileDiagram
variable {E F : Evaluation} {B I J : Band}

private def flipSection {A U V : CategoryTheory.HorizontalBar.BarAlgebra} (f : A ⟶ U ⊗ V) :
    A.rev ⟶ U.rev ⊗ V.rev :=
  CategoryTheory.HorizontalBar.BarAlgebra.reverse.map f

private lemma turn_split {A B U V W Z : CategoryTheory.HorizontalBar.BarAlgebra}
    {f : DerivedHom A B} {g : DerivedHom U W} {h : DerivedHom V Z}
    (i : A ⟶ U ⊗ V) (j : B ⟶ W ⊗ Z)
    (e : f ≫ ho j = ho i ≫ CategoryTheory.HorizontalBar.tensorAlgHom g h) :
    CategoryTheory.HorizontalBar.reverseMap f ≫ ho (flipSection j) =
      ho (flipSection i) ≫ CategoryTheory.HorizontalBar.tensorAlgHom
        (CategoryTheory.HorizontalBar.reverseMap g) (CategoryTheory.HorizontalBar.reverseMap
          h) := by
  have s := congrArg CategoryTheory.HorizontalBar.reverseMap e
  rw [CategoryTheory.HorizontalBar.reverseMap_comp, CategoryTheory.HorizontalBar.reverseMap_comp,
      CategoryTheory.HorizontalBar.reverseMap_ho, CategoryTheory.HorizontalBar.reverseMap_ho] at s
  exact s.trans (congrArg (ho (flipSection i) ≫ ·) (CategoryTheory.HorizontalBar.reverseMap_tensor g
        h))

def BandMap.turn (a : BandMap E F) : BandMap E F where
  atBand S := CategoryTheory.HorizontalBar.reverseMap (a.atBand S.flip)
  split k := turn_split (E.splitAlgebra k.flip) (F.splitAlgebra k.flip)
    (a.split k.flip)

variable {σ : Bool} {v : Set Seam} {A : VertexColor σ v →
    CategoryTheory.BigradedDG.Morita.DGAlgebra}

def upperBand (s : Slot) : Band :=
  Band.side {s} true

lemma slotInclusion_iso (x : LabeledDiagram A) (χ : SlotTurns) (s) :
    IsIso (slotInclusion x χ (D := upperBand s) s rfl) := by
  have u := (evaluation x χ).rowInclusion_iso ((upperBand s).admissible (evaluation x χ) 1)
    s rfl ((upperBand s).only_onBand _ (s := s) rfl)
      (fun _ k => (upperBand s).only_offBand _ k)
  have := (@WeakEq.iso _ _ _ _ _ _ u).isIso
  unfold slotInclusion
  infer_instance

def slotMarking (x : LabeledDiagram A) (χ : SlotTurns) (s) :
    CategoryTheory.HorizontalBar.Marking ((bandAlgebra x χ (upperBand s)).obj 1) (A .band) :=
  (@asIso _ _ _ _ _ (slotInclusion_iso x χ s)).symm

def sectionMarking (E : Evaluation) (k : BandPartition B I J) :
    CategoryTheory.HorizontalBar.Marking ((E.algebra B).obj 1) ((E.algebra I).obj 1 ⊗
        (E.algebra J).obj 1) :=
  CategoryTheory.HorizontalBar.evalOneIso (sectionAlgebraIso E k)

lemma sectionMarking_hom (E : Evaluation) (k : BandPartition B I J) :
    (sectionMarking E k).hom = ho (E.splitMap (k.partition 1) (B.admissible E 1)) :=
  CategoryTheory.HorizontalBar.evalOne_ho (E.splitAlgebra k)

lemma slotInclusion_split_left (x : LabeledDiagram A) (χ : SlotTurns) (k : BandPartition B I J)
    (s) (h : s ∈ I.slots) :
    slotInclusion x χ s (k.subL h) ≫ (sectionMarking (evaluation x χ) k).hom =
      slotInclusion x χ s h ≫ CategoryTheory.HorizontalBar.derivedInLeft _ _ := by

  erw [sectionMarking_hom, slotInclusion, slotInclusion, assoc, ←ho_comp,
    (evaluation x χ).rowInclusion_left (k.partition 1) (B.admissible (evaluation x χ) 1)
      (m := 0) rfl (onBand h) (onBand (k.subL h)), ho_comp, CategoryTheory.HorizontalBar.ho_inLeft, assoc]
  rfl

lemma slotInclusion_split_right (x : LabeledDiagram A) (χ : SlotTurns) (k : BandPartition B I J)
    (s) (h : s ∈ J.slots) :
    slotInclusion x χ s (k.subR h) ≫ (sectionMarking (evaluation x χ) k).hom =
      slotInclusion x χ s h ≫ CategoryTheory.HorizontalBar.derivedInRight _ _ := by
  have e : offset (!false) ((I.only 1).width s) + 0 = 0 := by
    rw [I.only_offBand _ (Set.disjoint_left.mp k.disj.symm h)]
    rfl
  erw [sectionMarking_hom, slotInclusion, slotInclusion, assoc, ←ho_comp,
    (evaluation x χ).rowInclusion_right (k.partition 1) (B.admissible (evaluation x χ) 1)
      e (onBand h) (onBand (k.subR h)), ho_comp, CategoryTheory.HorizontalBar.ho_inRight, assoc]
  rfl

end TileDiagram

namespace HandleAscent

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

abbrev north := bandComparison p .mirror

abbrev south := (bandComparison p .identity).turn

lemma from_south (B : Band) :
    CategoryTheory.HorizontalBar.reverseMap ((south p).atBand B) = bandMap p .identity B.flip :=
  CategoryTheory.HorizontalBar.reverseMap_twice (bandMap p .identity B.flip)

open OAI.CategoryTheory.BigradedDG.HorizontalTruncation

lemma south_factorsThroughIso (B : Band) : RepresentedUpToIso ((south p).atBand B) := by
  refine ⟨_, CategoryTheory.HorizontalBar.BarAlgebra.reverse.map
      (bandAlgebraMap p.map .identity B.flip),
    CategoryTheory.HorizontalBar.reverseMap ((evaluationEquiv p .identity).algebraIso B.flip).hom,by infer_instance,?_⟩
  erw [←CategoryTheory.HorizontalBar.reverseMap_ho, ←CategoryTheory.HorizontalBar.reverseMap_comp]
  rfl

variable {B : Band}

lemma low_slot (s) (h : s ∈ B.slots) :
    slotInclusion p.classic .identity s h ≫ CategoryTheory.HorizontalBar.evalOne
      (bandMap p .identity B) =
      p.map.run .band ≫ slotInclusion t.labeledDiagram .identity s h := by
  rw [bandMap_slot, SlotTurns.square, LabeledDiagram.turn_unit]
  erw [id_comp]

lemma south_slot (s) (h : s ∈ B.slots) :
    slotInclusion p.classic .identity s h ≫ CategoryTheory.HorizontalBar.evalOne
      ((south p).atBand B) =
      p.map.run .band ≫ slotInclusion t.labeledDiagram .identity s h := by
  rw [←CategoryTheory.HorizontalBar.evalOne_reverseMap, from_south]
  exact low_slot p (B := B.flip) s h

variable (slot : Slot)

abbrev slotMarkingNorth :
    CategoryTheory.HorizontalBar.Marking ((bandAlgebra p.classic .mirror (upperBand slot)).obj 1)
      d.estimate.classical :=
  slotMarking p.classic .mirror slot

abbrev slotMarkingSouth :
    CategoryTheory.HorizontalBar.Marking ((bandAlgebra p.classic .identity (upperBand slot)).obj 1)
      d.estimate.classical :=
  slotMarking p.classic .identity slot

abbrev slotMarkingLow (t : FurtherLocalization k s w) (slot : Slot) :
    CategoryTheory.HorizontalBar.Marking ((bandAlgebra t.labeledDiagram .identity
          (upperBand slot)).obj 1) d.localizedSlot.target :=
  slotMarking t.labeledDiagram .identity slot

def slotMarkingHigh (t : FurtherLocalization k s w) (slot : Slot) :
    CategoryTheory.HorizontalBar.Marking ((bandAlgebra t.labeledDiagram .identity
          (upperBand slot)).obj 1) d.localizedSlot.target :=
  (slotMarkingLow t slot).trans (asIso (t.labeledDiagram.turn (mirror slot)))

lemma south_low :
    CategoryTheory.HorizontalBar.rebase (slotMarkingSouth p slot) (slotMarkingLow t slot)
      (CategoryTheory.HorizontalBar.evalOne ((south p).atBand (upperBand slot))) =
        p.map.run .band := by
  unfold CategoryTheory.HorizontalBar.rebase
  rw [←assoc]
  erw [south_slot p slot (B := upperBand slot) rfl]
  change (_ ≫ (slotMarkingLow t slot).inv) ≫ _ = _
  rw [assoc, Iso.inv_hom_id, comp_id]

lemma south_high :
    CategoryTheory.HorizontalBar.rebase (slotMarkingSouth p slot) (slotMarkingHigh t slot)
      (CategoryTheory.HorizontalBar.evalOne ((south p).atBand (upperBand slot))) =
      p.map.run .band ≫ t.labeledDiagram.turn (mirror slot) := by
  rw [←south_low p slot]
  unfold slotMarkingHigh CategoryTheory.HorizontalBar.rebase
  rw [Iso.trans_hom, asIso_hom, assoc, assoc]

lemma north_high :
    CategoryTheory.HorizontalBar.rebase (slotMarkingNorth p slot) (slotMarkingHigh t slot)
      (CategoryTheory.HorizontalBar.evalOne ((north p).atBand (upperBand slot))) =
        p.map.run .band := by
  have e : SlotTurns.identity.turn slot * SlotTurns.mirror.turn slot = mirror slot :=
    Manifold.TorusGluing.TorusMatrix.left_one _
  rw [CategoryTheory.HorizontalBar.rebase, ←assoc, slotMarkingHigh]
  erw [bandMap_slot p .mirror (L := upperBand slot) slot rfl, e, Iso.trans_hom, asIso_hom]
  change (p.map.run .band ≫ t.labeledDiagram.turn (mirror slot) ≫ (slotMarkingLow t slot).inv) ≫
    (slotMarkingLow t slot).hom ≫ t.labeledDiagram.turn (mirror slot) = _
  erw [assoc (p.map.run .band), assoc (t.labeledDiagram.turn (mirror slot)),
    (slotMarkingLow t slot).inv_hom_id_assoc, ←LabeledDiagram.turn_comp, mirror_square, LabeledDiagram.turn_unit,
    comp_id (p.map.run .band)]

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

abbrev bridgeRealization (pnt : w.localized.BaseChangeDiagramAt slot) :=
  MarkedBridgeModel (slotMarkingNorth p slot) (slotMarkingSouth p slot) (slotMarkingHigh t slot)
    ((north p).atBand (upperBand slot)) ((south p).atBand (upperBand slot)) pnt

lemma marked_north :
    CategoryTheory.HorizontalBar.DenotesUnder (slotMarkingNorth p slot) (slotMarkingHigh t slot)
      (CategoryTheory.HorizontalBar.evalOne ((north p).atBand (upperBand slot)))
        d.estimate.comparison := by
  rw [CategoryTheory.HorizontalBar.DenotesUnder, north_high]
  exact p.c

lemma marked_south :
    CategoryTheory.HorizontalBar.DenotesUnder (slotMarkingSouth p slot) (slotMarkingLow t slot)
      (CategoryTheory.HorizontalBar.evalOne ((south p).atBand (upperBand slot)))
        d.estimate.comparison := by
  rw [CategoryTheory.HorizontalBar.DenotesUnder, south_low]
  exact p.c

lemma marked_turn :
    CategoryTheory.HorizontalBar.DenotesUnder (slotMarkingSouth p slot) (slotMarkingHigh t slot)
      (CategoryTheory.HorizontalBar.evalOne ((south p).atBand (upperBand slot)))
      (d.estimate.comparison.compose (w.localized.turn (mirror slot))) := by
  rw [CategoryTheory.HorizontalBar.DenotesUnder, south_high]
  exact p.c.comp (t.turn _)

variable [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

lemma exists_bridge :
    ∃ pnt : w.localized.BaseChangeDiagramAt slot, Nonempty (bridgeRealization p slot pnt) :=
  MarkedBridgeModel.exists_bridge _ _ _ _ _
    (marked_north p slot) (marked_turn p slot)
    (d.estimate.strict.comp ((w.localized.bare (mirror slot)).cofiberBound 1))
    (south_factorsThroughIso p _)

def bridges : w.localized.SlotBaseChange where
  atSlot s := (exists_bridge p s).choose
  surjectivity _ := bridge_spans _ _

def markedBridgeModel : bridgeRealization p slot ((bridges p).atSlot slot) :=
  (exists_bridge p slot).choose_spec.some

end HandleAscent
end HorizontalDescent

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.Geometry.ExoticSphere.Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open OAI.Geometry.ExoticSphere.BigradedTrace OAI.Geometry.ExoticSphere.SlotAction
  OAI.Geometry.ExoticSphere.HorizontalDescent.TileDiagram
  OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.includeLeft
  Morita.includeRight

namespace Geometry.ExoticSphere.HorizontalDescent.HandleAscent

open Restoration.OmittedFactor

section

def coversSlots (b : Band) (l : List OmittedSlots) : Prop :=
  ∀ i : OmittedSlots, i ∈ l → i.val ∈ b.slots

def upperBand (l : List OmittedSlots) : Band :=
  .side {s | ∃ i ∈ l, i.val = s} true

lemma oneUpperBand (i : OmittedSlots) :
    HandleAscent.upperBand [i] = TileDiagram.upperBand i.val := by
  unfold HandleAscent.upperBand TileDiagram.upperBand
  simp [eq_comm]

lemma allUpperBand : HandleAscent.upperBand Finset.univ.toList = SlotPartition.centralBand :=
  congrArg (fun S => Band.side S true)
    (Set.ext fun s => by
      simp only [Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_univ, true_and,
          SlotPartition.centralSlots_iff]
      exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨s,h⟩,rfl⟩⟩)

lemma divided (i : OmittedSlots) (l : List OmittedSlots) (h : i ∉ l) :
    BandPartition (HandleAscent.upperBand (i::l)) (TileDiagram.upperBand i.val)
      (HandleAscent.upperBand l) where
  slots := Set.ext fun s => by
    change (∃ j ∈ i::l, j.val = s) ↔ s = i.val ∨ ∃ j ∈ l, j.val = s
    simp [eq_comm]
  disj := Set.disjoint_left.mpr fun s k ⟨j, f, g⟩ => h
    ((show j = i from Subtype.ext (g.trans k)) ▸ f)
  left := rfl
  right := rfl

abbrev tensorPowerMap {X Y : Morita.DGAlgebra} (a : Morita.AlgebraMorphism X Y)
    (l : List OmittedSlots) :=
  Morita.tensorMapList (g := fun _ => X) (k := fun _ => Y) (fun _ => a) l

variable {σ : Bool} {v : Set Seam} {A : VertexColor σ v → Morita.DGAlgebra}
  {b d : Band} {l : List OmittedSlots} {i : OmittedSlots}

abbrev RespectsSlotMarks (x : LabeledDiagram A) (χ : SlotTurns) (h : coversSlots b l)
    (m : CategoryTheory.HorizontalBar.Marking ((bandAlgebra x χ b).obj 1)
        (Morita.tensorList (fun _ => A .band) l)) :=
  CategoryTheory.HorizontalBar.MarkedTensorFactors m (fun j e => slotInclusion x χ j.val (h j e))

lemma slotMarking_last (x : LabeledDiagram A) (χ : SlotTurns)
    (h : coversSlots (TileDiagram.upperBand i.val) [i]) :
    RespectsSlotMarks x χ h (CategoryTheory.HorizontalBar.Marking.last (slotMarking x χ i.val)) :=
  CategoryTheory.HorizontalBar.MarkedTensorFactors.single rfl

lemma respectsSlotMarks_pre {x : LabeledDiagram A} {χ : SlotTurns} {h : coversSlots b l}
    {m : CategoryTheory.HorizontalBar.Marking ((bandAlgebra x χ b).obj 1)
        (Morita.tensorList (fun _ => A .band) l)}
    (f : RespectsSlotMarks x χ h m)
    (k : BandPartition d (TileDiagram.upperBand i.val) b) (w : coversSlots d (i::l)) :
    RespectsSlotMarks x χ w ((sectionMarking (evaluation x χ) k).trans
        (CategoryTheory.HorizontalBar.Marking.pair (slotMarking x χ i.val) m)) :=
  CategoryTheory.HorizontalBar.MarkedTensorFactors.cons f (slotInclusion_split_left x χ k i.val rfl)
    (fun j e => slotInclusion_split_right x χ k j.val (h j e))

lemma coversSlots_one (i : OmittedSlots) : coversSlots (TileDiagram.upperBand i.val) [i] := by
  intro j e; obtain rfl := List.mem_singleton.mp e; rfl

lemma coversSlots_pre (h : coversSlots b l)
    (k : BandPartition d (TileDiagram.upperBand i.val) b) :
    coversSlots d (i::l) := by
  intro j e
  rcases List.mem_cons.mp e with rfl | t
  · exact k.subL rfl
  · exact k.subR (h j t)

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

variable [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

abbrev slotBridgeMap (i : OmittedSlots) :=
  ((bridges p).atSlot i).toTarget.factor

abbrev tensorBridgeMap (l : List OmittedSlots) :=
  Morita.tensorMapList (g := fun i : OmittedSlots => ((bridges p).atSlot i).D)
    (k := fun _ => d.localizedSlot.target) (slotBridgeMap p) l

open OAI.CategoryTheory.BigradedDG.HorizontalTruncation.Truncation

def slotComparison (i : OmittedSlots) :
    CategoryTheory.HorizontalBar.MarkedComparisonSquare ((north p).atBand
        (TileDiagram.upperBand i.val)) ((south p).atBand (TileDiagram.upperBand i.val))
      d.estimate.holonomy d.estimate.comparison (slotBridgeMap p i) where
  source := horizontalPart _
  left := derivedInclusion _
  right := (markedBridgeModel p i).rightMap
  compositeObj := _
  bimoduleClass := (markedBridgeModel p i).composite
  map := (markedBridgeModel p i).comparison
  comparisonSquare := (markedBridgeModel p i).comparisonSquare
  sourceMark := (markedBridgeModel p i).sourceMark
  leftMark := slotMarkingNorth p i
  rightMark := slotMarkingSouth p i
  upperMark := slotMarkingHigh t i
  lowerMark := slotMarkingLow t i
  compositeMark := .refl _
  denotes_left := (markedBridgeModel p i).leftMap_denotes
  denotes_right := (markedBridgeModel p i).rightMap_denotes
  denotes_north := marked_north p i
  denotes_south := marked_south p i
  denotes_comparison := by
    rw [CategoryTheory.HorizontalBar.DenotesUnder, CategoryTheory.HorizontalBar.rebase.source]
    exact (markedBridgeModel p i).comparison_denotes

structure BridgeFamily (B : Band) (l : List OmittedSlots) where
  comparison :
    CategoryTheory.HorizontalBar.MarkedComparisonSquare ((north p).atBand B) ((south p).atBand B)
      (HandleAscent.tensorPowerMap d.estimate.holonomy l) (HandleAscent.tensorPowerMap d.estimate.comparison l) (tensorBridgeMap p l)
  coversSlots : coversSlots B l
  left : RespectsSlotMarks p.classic .mirror coversSlots comparison.leftMark
  right : RespectsSlotMarks p.classic .identity coversSlots comparison.rightMark

def oneBridgeFamily (i : OmittedSlots) : BridgeFamily p (TileDiagram.upperBand i.val) [i] where
  comparison := (slotComparison p i).last
  coversSlots := coversSlots_one i
  left := slotMarking_last p.classic .mirror (coversSlots_one i)
  right := slotMarking_last p.classic .identity (coversSlots_one i)

variable {p}

def BridgeFamily.pre {i : OmittedSlots} {B S : Band} {l : List OmittedSlots}
    (f : BridgeFamily p B l)
    (z : BandPartition S (TileDiagram.upperBand i.val) B) :
    BridgeFamily p S (i::l) where
  comparison := ((slotComparison p i).extTensor f.comparison).pre
    (sectionZigzagIso (evaluation p.classic .mirror) z)
    (sectionZigzagIso (evaluation p.classic .identity) z)
    (sectionZigzagIso (evaluation t.labeledDiagram .identity) z)
    ((north p).split z).symm ((south p).split z).symm
  coversSlots := coversSlots_pre f.coversSlots z
  left := respectsSlotMarks_pre f.left z (coversSlots_pre f.coversSlots z)
  right := respectsSlotMarks_pre f.right z (coversSlots_pre f.coversSlots z)

variable (p)

def bridgeFamily (l : List OmittedSlots) :
    l.Nodup → l ≠ [] → BridgeFamily p (HandleAscent.upperBand l) l := by
  induction l with
  | nil => exact fun _ h => (h rfl).elim
  | cons i l ih =>
    intro h _
    obtain ⟨f, g⟩ := List.nodup_cons.mp h
    by_cases e : l = []
    · subst l
      rw [oneUpperBand]
      exact oneBridgeFamily p i
    · exact (ih g e).pre (divided i l f)

abbrev CentralBridgeFamily : Type _ :=
  BridgeFamily p SlotPartition.centralBand Finset.univ.toList

omit [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra] in
private lemma centralSlots_many : (Finset.univ.toList : List OmittedSlots) ≠ [] := by
  obtain ⟨s,h⟩ : ∃ s, Incident 3 s := by decide
  exact List.ne_nil_of_mem (a := (⟨s, h⟩ : OmittedSlots)) (by simp)

def centralBridgeFamily : CentralBridgeFamily p := by
  unfold CentralBridgeFamily
  rw [←allUpperBand]
  exact bridgeFamily p _ (Finset.nodup_toList _) centralSlots_many

namespace CentralBridgeFamily
variable {p} (f : CentralBridgeFamily p)

include f in
lemma denotes_tensorPower :
    CategoryTheory.HorizontalBar.HasMarkings (CategoryTheory.HorizontalBar.evalOne
        ((south p).atBand SlotPartition.centralBand)) (Morita.tensorPowerMap OmittedSlots
        d.estimate.comparison) :=
  f.comparison.denotes_south.via

lemma denotes_tensorBridge :
    CategoryTheory.HorizontalBar.HasMarkings f.comparison.map (slotMap (bridges p)) :=
  f.comparison.denotes_comparison.via

omit [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra] in
private lemma denotes_atSlot {J X A B : Morita.DGAlgebra} {u : DerivedHom J X}
    {j : CategoryTheory.HorizontalBar.Marking J (Morita.tensorPower A OmittedSlots)}
    {x : CategoryTheory.HorizontalBar.Marking X (Morita.tensorPower B OmittedSlots)}
      {key : Morita.AlgebraMorphism A B} {s : DerivedHom B X} {i : OmittedSlots}
    (h : CategoryTheory.HorizontalBar.DenotesUnder j x u (Morita.tensorPowerMap OmittedSlots key))
    (e : quasiFunctorClass s ≫ₜ quasiFunctorClass x.hom =
        (Morita.includePowerFactor B i).algebraClass) :
    (Morita.includePowerFactor A i).algebraClass ≫ₜ quasiFunctorClass (j.inv ≫ u) =
      key.algebraClass ≫ₜ quasiFunctorClass s := by
  apply (quasiFunctorClass_iso x.hom).cancel_right
  unfold CategoryTheory.HorizontalBar.DenotesUnder Represents at h
  rw [Morita.AlgebraMorphismClass.assoc, Morita.AlgebraMorphismClass.assoc, e,
      ←quasiFunctorClass_comp, _root_.CategoryTheory.Category.assoc,
      ←OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.tensorPower_var, h]
  rfl

lemma in_left (i : OmittedSlots) (h : i.val ∈ SlotPartition.centralBand.slots) :
    (Morita.includePowerFactor d.estimate.parameters i).algebraClass ≫ₜ quasiFunctorClass
      (f.comparison.sourceMark.inv ≫ CategoryTheory.HorizontalBar.evalOne f.comparison.left) =
      d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass
        (slotInclusion p.classic .mirror i.val h) :=
  denotes_atSlot f.comparison.denotes_left (CategoryTheory.HorizontalBar.MarkedTensorFactors.full
      f.left i)

lemma in_right (i : OmittedSlots) (h : i.val ∈ SlotPartition.centralBand.slots) :
    (Morita.includePowerFactor d.estimate.parameters i).algebraClass ≫ₜ quasiFunctorClass
      (f.comparison.sourceMark.inv ≫ CategoryTheory.HorizontalBar.evalOne f.comparison.right) =
      d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass
        (slotInclusion p.classic .identity i.val h) :=
  denotes_atSlot f.comparison.denotes_right (CategoryTheory.HorizontalBar.MarkedTensorFactors.full
      f.right i)

end CentralBridgeFamily
end Geometry.ExoticSphere.HorizontalDescent.HandleAscent

end

end OAI
