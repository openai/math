import OAI.CategoryTheory.DG.BimoduleGraph.Duality
import OAI.Geometry.Skein.CupCap.Duality
import OAI.Geometry.Skein.DiskComposition

/-!
A reversal of ordinary tangles lifts to the differential graded composition system.
-/

/-! Transfer the physical bends to the pairing graph at the point. -/

namespace OAI.Geometry.Skein.DiskEnhancement

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie TangleCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor
open Skein CylinderReparam

namespace ReversalComparison

private lemma squareBij {X Y Z W : Type} {f : X → Y} {g : X → Z} {k : Y → W} {l : Z → W}
    (F : Function.Bijective f) (G : Function.Bijective g) (K : Function.Bijective k)
    (e : ∀ x, k (f x) = l (g x)) : Function.Bijective l := by
  apply (Function.Bijective.of_comp_iff _ G).mp
  rw [show l ∘ g = k ∘ f from (funext e).symm]
  exact K.comp F

open Function (Bijective)
open OAI.CategoryTheory.DG.MarkedDG DGModel

section

variable {X Y : CohomologyCat}

private def relabel (f : X ⟶ Y) (l : X.Obj → Y.Obj) (h : f.obj = l) {i j} :
    Morita.CohomologyMap (X.dg.homComplex i j) (Y.dg.homComplex (l i) (l j)) :=
  h ▸ f.map

private def exactLabel (f : X ⟶ Y) (l : X.Obj → Y.Obj) (h : f.obj = l) :
    X ⟶ Y where
  obj := l
  map := ReversalComparison.relabel f l h
  map_one := by subst l; exact f.map_one
  map_mul := by subst l; exact f.map_mul

variable (A : DGModel X)

def onCohomology : X ⟶ A.cat.cohomologyObj :=
  exactLabel A.link.inv id A.label_inv

lemma onCohomology_eq : ReversalComparison.onCohomology A = A.link.inv := by
  refine show exactLabel .. = _ from clearLaw ..
where
  clearLaw {X Y : CohomologyCat} (f : X ⟶ Y) (l : X.Obj → Y.Obj) (h : f.obj = l) :
      exactLabel f l h = f := by subst l; rfl

lemma color_onCohomology {i j} (v : Morita.CohomologyIso X.dg i j) :
    ArrowUnit.ofIso ((ReversalComparison.onCohomology A).onIso v) =
      A.link.inv.arrowUnit (ArrowUnit.ofIso v) := by
  rw [← CohomologyCat.Hom.arrowUnit_ofIso, onCohomology_eq]

lemma bij_onCohomology : CohomologyCat.QuasiFullyFaithful (ReversalComparison.onCohomology A) :=
  onCohomology_eq A ▸ CohomologyCat.qff_of_iso _

lemma op_over (B : DGModel Y) (f : A.cat ⟶ opp.obj B.cat)
    (φ : X ⟶ CohomologyCat.opp.obj Y) :
    Over A B.op f φ ↔
      ReversalComparison.onCohomology A ≫ f.cohomology = φ ≫ CohomologyCat.opp.map
        (ReversalComparison.onCohomology B) := by
  rw [onCohomology_eq, onCohomology_eq, over_iff]
  change f.cohomology = _ ↔ A.link.inv ≫ f.cohomology = φ ≫ B.op.link.inv
  refine Iff.trans ?_ (cancel_epi A.link.hom)
  rw [A.link.hom_inv_id_assoc]
  rfl

variable {Z : CohomologyCat} (B : DGModel Y) (D : DGModel Z)
  {f : A.cat ⊗ B.cat ⟶ D.cat} {φ : X ⊗ Y ⟶ Z}

lemma stack_onCohomology (h : DGModel.Over (A.box B) D f φ) :
    φ ≫ ReversalComparison.onCohomology D = (ReversalComparison.onCohomology A ⊗ₘ
        ReversalComparison.onCohomology B) ≫ f.cohomology := by
  rw [onCohomology_eq, onCohomology_eq, onCohomology_eq]
  change φ ≫ D.link.inv = (A.box B).link.inv ≫ f.cohomology
  rw [h.mat, DGModel.onCohomology, Iso.inv_hom_id_assoc]

lemma pair_onCohomology (h : DGModel.Over (A.box B) D f φ)
    {i j u v} (a : X.dg.cohomHom i j) (b : Y.dg.cohomHom u v) :
    ArrowMonoid.tag ((ReversalComparison.onCohomology D).map (φ.map (CohomologyCat.both a b))) =
      ArrowMonoid.tag (f.map (MarkedDG.pair ((ReversalComparison.onCohomology A).map a)
            ((ReversalComparison.onCohomology B).map b))) := by
  have e :=
    congrArg (fun g => ArrowMonoid.tag (g.map (CohomologyCat.both a b)))
      (stack_onCohomology A B D h)
  rw [CohomologyCat.comp_map, CohomologyCat.comp_map, CohomologyCat.tensorHom_both] at e
  exact e

end

variable [IntervalOperations] {C : CylinderAlgebra .bare}
  (A : (DiskEnhancement.point C).Lift)
  {x y z w : FrameRow}

private def mulRep (x y z) :
    Morita.QuasiFunctor (A.cat x y ⊗ A.cat y z).dg (A.cat x z).dg
      ((DiskEnhancement.point C).mul x y z).obj :=
  Classical.choose (representative (A.mul x y z) _ (A.mul_over x y z).obj)

def orderedComposition : BimoduleGraph.HorizontalComposition FrameRow where
  homCat := A.cat
  compose x y z := (mulRep A x y z).markedMap
  unit := DiskEnhancement.idle

lemma stack_eq (x y z) : (orderedComposition A).compose x y z = A.mul x y z :=
  Classical.choose_spec (representative (A.mul x y z) _ (A.mul_over x y z).obj)

local notation "D" x:arg y:arg => ReversalComparison.onCohomology (A.cell x y)

local infixl:69 " &ᵥ " => BimoduleGraph.HorizontalComposition.horizontalComp (orderedComposition A)

lemma onCohomology_join {a a' : DiskEnhancement.Tangle x y} {b b' : DiskEnhancement.Tangle y z}
    (f : C.Hom a a') (g : C.Hom b b') :
    (D x z).map (C.span f g rfl .half) = ((D x y).map f &ᵥ (D y z).map g) := by
  have h :
      DGModel.Over ((A.cell x y).box (A.cell y z)) (A.cell x z)
        ((orderedComposition A).compose x y z)
      ((DiskEnhancement.point C).mul x y z) := by
    rw [stack_eq]
    exact A.mul_over ..
  rw [← compose_both C f g]
  exact ArrowMonoid.tag_inj (pair_onCohomology _ _ _ h f g)

variable (s : A.Associative) (h : A.Unital (pointUnits C))

def compositionData (s : A.Associative) (h : A.Unital (pointUnits C)) :
    BimoduleGraph.CompositionConstraints (orderedComposition A) where
  assoc {x y z w} a b c :=
    (D x w).onIso (C.link (e := boundaryPair x y) a b c rfl rfl)
  right {x y} a := (D x y).onIso (C.rightUnit (e := boundaryPair x y) a)
  assocComparison x y z w := by
    rewrite [stack_eq, stack_eq, stack_eq, stack_eq]
    exact (MarkedDG.Comparison.congr (s x y z w)) fun i =>
      (color_onCohomology (A.cell x w) (C.link (e := boundaryPair x y) (d := boundaryPair y z) (c := boundaryPair z w)
        i.1.1 i.1.2 i.2 rfl rfl)).symm
  rightComparison x y := by
    rewrite [stack_eq]
    exact (MarkedDG.Comparison.congr (h.right x y)) fun i =>
      (color_onCohomology (A.cell x y) (C.rightUnit (e := boundaryPair x y) i)).symm

def Agrees (x y) {a b : DiskEnhancement.Tangle x y} (f : C.Hom a b)
    (g : (orderedComposition A).hom a b) :
    Prop :=
  (D x y).map f = g

namespace Agrees
variable {A} {a b c : DiskEnhancement.Tangle x y}

lemma mul {f : C.Hom b c} {g : C.Hom a b} {f' : (orderedComposition A).hom b c}
    {g' : (orderedComposition A).hom a b}
    (i : Agrees A x y f f') (j : Agrees A x y g g') :
    Agrees A x y (f ⋄ g) (f' ⋄ g') :=
  i ▸ j ▸ (D x y).map_mul f g

lemma join {d e : DiskEnhancement.Tangle y z} {f : C.Hom a b} {g : C.Hom d e}
    {f' : (orderedComposition A).hom a b} {g' : (orderedComposition A).hom d e}
    (i : Agrees A x y f f') (j : Agrees A y z g g') :
    Agrees A x z (C.span f g rfl .half) (f' &ᵥ g') :=
  i ▸ j ▸ onCohomology_join A f g

variable (A)

lemma act (x y) {a b : DiskEnhancement.Tangle x y} (f : C.Hom a b) :
    Agrees A x y f ((D x y).map f) := rfl

lemma one (x y) (a : DiskEnhancement.Tangle x y) :
    Agrees A x y (C.one a) ((orderedComposition A).one a) :=
  (D x y).map_one a

lemma right (x y) (a : DiskEnhancement.Tangle x y) :
    Agrees A x y (C.rightUnit a).inv ((compositionData A s h).right a).inv := rfl

lemma assoc_inv (x y z w) (a : DiskEnhancement.Tangle x y) (b : DiskEnhancement.Tangle y z)
    (c : DiskEnhancement.Tangle z w) :
    Agrees A x w (C.link a b c rfl rfl).inv ((compositionData A s h).assoc a b c).inv := rfl

lemma assoc (x y z w) (a : DiskEnhancement.Tangle x y) (b : DiskEnhancement.Tangle y z)
    (c : DiskEnhancement.Tangle z w) :
    Agrees A x w (C.link a b c rfl rfl).val ((compositionData A s h).assoc a b c).val := rfl

variable {A}

lemma trans {f g : C.Hom a b} {f' g' : (orderedComposition A).hom a b}
    (i : Agrees A x y f f') (j : Agrees A x y g g') (e : f = g) : f' = g' := by
  subst g
  exact Eq.trans (Eq.symm i) j

lemma tag_eq {f : C.Hom a b} {g : C.Hom a c} {f' : (orderedComposition A).hom a b}
    {g' : (orderedComposition A).hom a c}
    (i : Agrees A x y f f') (j : Agrees A x y g g') (e : c = b)
    (w : f = castHom rfl e g) : ArrowMonoid.tag f' = ArrowMonoid.tag g' := by
  subst c
  exact congrArg _ (i.trans j w)

end Agrees

open CupCap

variable [HasMovieOperations] {K : BallOperations} (H : AdjunctionLaws)
  (v : MovieRepresentation K C)

def u (a : DiskEnhancement.Tangle x y) := (D x x).map (v.cupMap a .half)

lemma realizes (x y) (a : DiskEnhancement.Tangle x y) :
    Agrees A x x (v.cupMap a .half) (u A v a) := rfl

include H in
lemma universal (a : DiskEnhancement.Tangle x y) (b : DiskEnhancement.Tangle y x) :
    Bijective (fun f : (orderedComposition A).hom a.mirror b =>
      ((orderedComposition A).one a &ᵥ f) ⋄ u A v a) := by
  refine squareBij (H.right v a b .half)
    (bij_onCohomology (A.cell y x) a.mirror b)
    (bij_onCohomology (A.cell x x) (DiskEnhancement.idle x) (CylinderReparam.concat a b rfl .half)) ?_
  intro g
  exact ((Agrees.one A x y a).join (Agrees.act A y x g)).mul (realizes A v x y a)

def reversalData (H : AdjunctionLaws) : BimoduleGraph.Duality (compositionData A s h) where
  dualObj {x y} := DecoratedTangle.mirror (e := boundaryPair x y)
  degree x y := degreeShift (boundaryPair x y)
  degree_add x y z := (degreeShift_seq (boundaryPair x y) (boundaryPair y z) rfl).symm
  coevaluation {x y} := u A v (x := x) (y := y)
  unit_degree {x y} a := (D x x).map.map_degree (H.gr v (e := boundaryPair x y) a .half)
  universal {x y} := universal A H v (x := x) (y := y)
  dualObj_comp {x y z} a b :=
    mirror_halves (e := boundaryPair x y) (d := boundaryPair y z) a b rfl
  unit_comp {x y z} a b := by
    change DiskEnhancement.Tangle x y at a
    change DiskEnhancement.Tangle y z at b
    have ab := realizes A v x z (CylinderReparam.concat a b rfl .half)
    have id' := Agrees.one A y x a.mirror
    have lift := ((Agrees.right A s h x y a).join id').mul (realizes A v x y a)
    have mid := (((Agrees.one A x y a).join (realizes A v y z b)).join id').mul lift
    have last := ((Agrees.assoc_inv A s h x y z y a b b.mirror).join id').mul mid
    have e := (Agrees.assoc A s h x z y x (CylinderReparam.concat a b rfl .half)
      b.mirror a.mirror).mul last
    refine ab.tag_eq e (congrArg (fun c : DiskEnhancement.Tangle z x =>
      CylinderReparam.concat (CylinderReparam.concat a b rfl .half) c rfl .half)
        (mirror_halves a b rfl).symm) ?_
    refine (H.nest v a b).trans ?_

    unfold nesting
    iterate 5
      apply congr
      · rfl
    rfl

def Matches (g : Reflection C) : Prop :=
  ∀ {x y} {a b : DiskEnhancement.Tangle x y} (f : C.Hom a b),
    C.span f (C.one a.mirror) rfl .half ⋄ v.cupMap a .half =
      C.span (C.one b) (reflect g f) rfl .half ⋄ v.cupMap b .half

variable (g : Reflection C) (m : Matches v g)

omit [IntervalOperations] [HasMovieOperations] in
lemma reflection_map (x y) {a b : DiskEnhancement.Tangle x y} (f : C.Hom a b) :
    (DiskEnhancement.reflection g x y).map f = Morita.opposite (C.cat (boundaryPair y x).signature)
      (reflect g f) := by
  unfold DiskEnhancement.reflection
  exact g.cell_map (boundaryPair x y) f

omit [IntervalOperations] [HasMovieOperations] in
private lemma finalSide {X Y Z : Type} {f : X → Z} {k : Y → Z}
    (F : Bijective f) (K : Bijective k) (l : X → Y)
    (e : ∀ x, f x = k (l x)) : Bijective l := by
  exact (Function.Bijective.of_comp_iff' K l).mp ((show f = k ∘ l from funext e) ▸ F)

include H m

lemma reflections_iso (x y : FrameRow) : IsIso (DiskEnhancement.reflection g x y) := by
  apply CohomologyCat.QuasiFullyFaithful.isIso
  · intro a b
    change DiskEnhancement.Tangle x y at a b
    refine finalSide (H.left v a b .half) (H.right v b a.mirror .half) _ ?_
    intro f
    rw [reflection_map]
    exact m f
  · exact Function.bijective_iff_has_inverse.mpr ⟨DecoratedTangle.mirror, mirror_mirror,
        mirror_mirror⟩

lemma reflection_over (x y : FrameRow) :
    DGModel.Over (A.cell x y) (A.cell y x).op
      ((reversalData A s h v H).dualMap x y) (DiskEnhancement.reflection g x y) := by
  rw [op_over]
  refine CohomologyCat.ext (fun _ => rfl) ?_
  intro a b f
  rw [CohomologyCat.comp_map, CohomologyCat.comp_map]
  change DiskEnhancement.Tangle x y at a b
  change C.Hom a b at f
  erw [reflection_map g x y f, CohomologyCat.opp_map]
  have lhs := ((Agrees.act A x y f).join (Agrees.one A y x a.mirror)).mul (realizes A v x y a)
  have rhs := ((Agrees.one A x y b).join (Agrees.act A y x (reflect g f))).mul (realizes A v x y b)
  have e := (reversalData A s h v H).dualMap_map (x := x) (y := y) (a := a) (b := b)
    ((D x y).map f) ((D y x).map (reflect g (e := boundaryPair x y) f))
    (lhs.trans rhs (m f))
  exact congrArg ArrowMonoid.tag e

omit H m in
def make (H : AdjunctionLaws) (v : MovieRepresentation K C) (g : Reflection C) (m : Matches v g) :
    ReversalLift g A where
  turn := (reversalData A s h v H).dualMap
  «over» := reflection_over A s h H v g m
  iso x y := by
    have := reflections_iso H v g m x y
    exact (reflection_over A s h H v g m x y).iso
  square x y z := by
    have e := (reversalData A s h v H).square x y z
    unfold BimoduleGraph.HorizontalComposition.reverseComp at e
    rw [stack_eq, stack_eq] at e
    exact e

end ReversalComparison

def reversalLift [HasMovieOperations] [IntervalOperations] {K : BallOperations}
    (H : CupCap.AdjunctionLaws)
    (k : CylinderModels K)
    (A : (point (k.obj .bare)).Lift)
    (s : A.Associative) (h : A.Unital (pointUnits _)) :
    ReversalLift (k.reflection .bare) A :=
  ReversalComparison.make A s h H (CupCap.MovieRepresentation.ofStandard
      (k.skeinPresentation .bare)) (k.reflection .bare)
    (fun {x y} _ _ f => H.mate k (e := boundaryPair x y) f .half)

end

end OAI.Geometry.Skein.DiskEnhancement
