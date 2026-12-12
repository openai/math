import OAI.CategoryTheory.DG.GrothendieckMorphisms
import OAI.Geometry.ExoticSphere.MeridianTrace.CentralDots

/-!
Cup-cap duality data produce a central family of endomorphisms on the diagonal category.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

section
variable {A A' B B' : DGCat} {a a' : A.Obj} {b b' : B.Obj}

lemma unit_composition (x : A.homComplex a a') : A.unit a' ◦ x = x :=
  A.comp_id x

lemma composition_unit (x : A.homComplex a a') : x ◦ A.unit a = x :=
  A.id_comp x

lemma W_tm (b : B.Obj) (x : A.homComplex a a') :
    W b x = tensorVec x (B.unit b) := by
  rw [we, show E a (B.unit b) = (A ⊗ B).unit _ from (Grassmann.alongB a B).map_unit b,
      composition_unit]

lemma E_tm (a : A.Obj) (y : B.homComplex b b') :
    E a y = tensorVec (A.unit a) y := by
  rw [we, show W b' (A.unit a) = (A ⊗ B).unit _ from (Grassmann.alongA A b').map_unit a,
      unit_composition]

variable (f : A ⟶ A') (g : B ⟶ B')

lemma map_tm (x : A.homComplex a a') (y : B.homComplex b b') :
    (f ⊗ₘ g).map (a, b) (a', b') (tensorVec x y) =
      tensorVec (f.map _ _ x) (g.map _ _ y) :=
  Tensor.map_prod (f.map _ _) (g.map _ _) x y

lemma map_W (b : B.Obj) (x : A.homComplex a a') :
    (f ⊗ₘ g).map (a, b) (a', b) (W b x) =
      W (g.obj b) (f.map _ _ x) := by
  rw [W_tm, map_tm, g.map_unit, W_tm]

lemma map_E (a : A.Obj) (y : B.homComplex b b') :
    (f ⊗ₘ g).map (a, b) (a, b') (E a y) =
      E (f.obj a) (g.map _ _ y) := by
  rw [E_tm, map_tm, f.map_unit, E_tm]

end

open OAI.Algebra.Graded.KoszulDuality CupCap CupCap.Diagram

variable {S : Morita.BundledCategory}

abbrev markedCohomology (x : Multiplicity → S) :=
  cohomologyCategory (S.underlying.restrict (diagramObj x)).toCategory

abbrev tensorSquare (x : Multiplicity → S) := markedCohomology x ⊗ markedCohomology x

section
variable {K : Type} {A : PositiveCategory K} {i j : K}

abbrev toHom {X : Cochain} (d : HomBasis A i j X) :
    Hom (A.dg.homComplex j i) X.coh where
  map := d.realize
  preservesDegree := by
    intro g y hy
    rw [← extend_id y, extend_post]
    exact DiagonalResolution.roll_mem _ fun u h => BasedComplex.mem_grade.mp hy u h ▸ d.homogeneous
      u
  comm x := by rw [DiagonalResolution.diff_eq_zero,map_zero]; rfl

variable {D : DGCat}
/-- If a family agrees as maps, the chain map is a quasi-iso. -/
lemma quasi_bij {X Y : Cochain} (f : Hom X Y) (h : Function.Bijective f) :
    f.QuasiIso := by
  let g : X ⟶ Y := f
  have : IsIso g := (Chains.iso_iff _).mpr h
  exact WeakEq.iso g

lemma ket_bilin {I J U V Z W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
    (p : Coefficients I →ₗ[ℂ] Coefficients J →ₗ[ℂ] Z)
    (q : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (f : Coefficients I →ₗ[ℂ] U) (g : Coefficients J →ₗ[ℂ] V) (k : Z →ₗ[ℂ] W)
    (h : ∀ x y, k (p ⌜x⌝ ⌜y⌝) = q (f ⌜x⌝) (g ⌜y⌝))
    (x y) : k (p x y) = q (f x) (g y) :=
  DiagonalResolution.ket_ext (k.comp (p.flip y)) ((q.flip (g y)).comp f) x fun i =>
    DiagonalResolution.ket_ext (k.comp (p ⌜i⌝)) ((q (f ⌜i⌝)).comp g) y (h i)

end

variable {x : Multiplicity → S} {m : TensorLaw x} (o : DualityBases m)
namespace DiagonalCategory

abbrev forward : o.arrows.dg.toCategory ⟶ markedCohomology x where
  obj i := i
  map i j := toHom (o.reversed j i)
  map_unit i := o.reversed_id i
  map_comp := by
    intro i j k u v
    refine ket_bilin (o.arrows.dg.toCategory.comp i j k).e ((markedCohomology x).comp i j k).e
      (o.reversed k j).realize (o.reversed j i).realize (o.reversed k i).realize ?_ u v
    intro a b
    erw [DiagonalResolution.coef]
    exact o.reversed_comp ..

abbrev backward : opp.obj o.arrows.dg.toCategory ⟶ markedCohomology x where
  obj i := i
  map i j := toHom (o.forward i j)
  map_unit i := o.forward_id i
  map_comp := by
    intro i j k u v
    refine ket_bilin ((opp.obj o.arrows.dg.toCategory).comp i j k).e
      ((markedCohomology x).comp i j k).e
      (o.forward j k).realize (o.forward i j).realize (o.forward i k).realize ?_ u v
    intro a b
    have h :=
      onc (A := o.arrows.dg.toCategory) (concentratedHoms_positiveCategory o.arrows) (a := k) (b := j)
        (c := i) ⌜b⌝ ⌜a⌝
    unfold composition at h
    erw [h, DiagonalResolution.coef]
    exact o.forward_comp ..

abbrev tensorActions : Enveloping o.arrows ⟶ tensorSquare x :=
  forward o ⊗ₘ backward o

lemma plant_morita : MoritaEquivalence (tensorActions o) := by
  have h : QuasiFullyFaithful (forward o) := fun i j => quasi_bij _ (o.reversed j i).bijective
  have k : QuasiFullyFaithful (backward o) := fun i j => quasi_bij _ (o.forward i j).bijective
  exact ⟨h.tensor k, (show MoritaEquivalence (𝟙 (tensorSquare x)) from WeakEq.id
        (tensorSquare x)).2⟩

variable {a a' b b' : Diagram}

abbrev west (b : Diagram) : Hom
    ((markedCohomology x).homComplex a a') ((tensorSquare x).homComplex (a, b) (a', b)) :=
  W (A := markedCohomology x) (B := markedCohomology x) (a := a) (a' := a') b

abbrev east (a : Diagram) : Hom
    ((markedCohomology x).homComplex b b') ((tensorSquare x).homComplex (a, b) (a, b')) :=
  E (A := markedCohomology x) (B := markedCohomology x) (b := b) (b' := b') a

lemma plant_L (u : o.arrows.dg.toCategory.homComplex a a') (b : Diagram) :
    (tensorActions o).map (a, b) (a', b) (L (A := o.arrows.dg.toCategory) (a := a) (a' := a') b u) =
      west (x := x) (a := a) (a' := a') b ((o.reversed a' a).realize u) :=
  @map_W o.arrows.dg.toCategory (markedCohomology x) (opp.obj o.arrows.dg.toCategory)
    (markedCohomology x) a a' (forward o) (backward o) b u

lemma plant_R (u : o.arrows.dg.toCategory.homComplex b' b) (a : Diagram) :
    (tensorActions o).map (a, b) (a, b') (R (A := o.arrows.dg.toCategory) (b := b) (b' := b') a u) =
      east (x := x) (b := b) (b' := b') a ((o.forward b b').realize u) :=
  @map_E o.arrows.dg.toCategory (markedCohomology x) (opp.obj o.arrows.dg.toCategory)
    (markedCohomology x) b b' (forward o) (backward o) a u

abbrev dot := (o.reversed through through).realize ⌜o.dot through⌝

lemma dot_gr : Morita.Homogeneous DotAction.weight (dot o) :=
  by
    have g := (o.reversed through through).homogeneous (o.dot through)
    rw [o.dot_degree] at g
    exact g

lemma commute (m : TensorLaw x) (d : S.cohomology (x .zero) (x .zero))
    (u : S.cohomology (diagramObj x a) (diagramObj x b)) :
    m.leftAction b d ⋄ u = u ⋄ m.leftAction a d := by
  unfold TensorLaw.leftAction
  rw [← m.left_unit u]
  refine (m.tensor_comp (a := through) (a' := through) (a'' := through) (b := a) (b' := b)
      (b'' := b)
    (S.one _) d u (S.one _)).symm.trans ?_
  refine Eq.trans ?_ (m.tensor_comp (a := through) (a' := through) (a'' := through) (b := a)
      (b' := a) (b'' := b)
    d (S.one _) (S.one _) u)
  simp [Morita.BundledCategory.one]

abbrev centralDots : CentralDots o.arrows where
  dot := o.dot
  degree_two := o.dot_degree
  central := by
    intro i j u
    apply (o.reversed i j).bijective.1
    rw [o.reversed_comp, o.reversed_comp, o.dot_left i, o.dot_left j]
    exact DiagonalCategory.commute (a := j) (b := i) m _ _

variable (m)

def dotDifference (d : S.cohomology (x .zero) (x .zero)) (ab : (tensorSquare x).Obj) :
    (tensorSquare x).homComplex ab ab :=
  west (x := x) (a := ab.1) (a' := ab.1) ab.2 (m.leftAction ab.1 d) -
    east (x := x) (b := ab.2) (b' := ab.2) ab.1 (m.rightAction ab.2 d)

variable {m}

lemma plant_dotDifference (ab : (Enveloping o.arrows).Obj) :
    (tensorActions o).map ab ab ((centralDots o).difference.value ab) = dotDifference m
      (dot o) ab := by
  obtain ⟨a, b⟩ := ab
  change (tensorActions o).map (a, b) (a, b)
    (L (A := o.arrows.dg.toCategory) (a := a) (a' := a) b ⌜o.dot a⌝ -
     R (A := o.arrows.dg.toCategory) (b := b) (b' := b) a ⌜o.dot b⌝) = _
  rw [CochainMap.map_sub, plant_L, plant_R, o.dot_left a, o.dot_right b]
  rfl

end DiagonalCategory
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.Algebra.Graded.KoszulDuality CupCap CupCap.Diagram DiagonalCategory

variable {S : Morita.BundledCategory} {x : Multiplicity → S}

structure DiagonalRealization (m : TensorLaw x) (Y : DGModule (tensorSquare x)) where
  openingMap (a b) : Hom (S.homComplex (x .zero) (x (pairMultiplicity a b))).coh (Y.C (a, b))
  bij (a b) : Function.Bijective (openingMap a b)
  l (a b c) (u : S.cohomology (diagramObj x a) (diagramObj x b)) (v) :
    action Y (west (x := x) (a := a) (a' := b) c u) (openingMap a c v) =
      openingMap b c (m.tensor a b c c u (S.one _) ⋄ v)
  r (a b c) (u : S.cohomology (diagramObj x b) (diagramObj x c)) (v) :
    action Y (east (x := x) (b := b) (b' := c) a u) (openingMap a b v) =
      openingMap a c (m.tensor a a b c (S.one _) u ⋄ v)

structure OppositeRealization (m : TensorLaw x) (N : DGModule (opp.obj (tensorSquare x))) where
  closingMap (a b) : Hom (S.homComplex (x (pairMultiplicity b a)) (x .zero)).coh (N.C (a, b))
  bij (a b) : Function.Bijective (closingMap a b)
  l (a b c) (u : S.cohomology (diagramObj x a) (diagramObj x b)) (v) :
    actOnModule N (west (x := x) (a := a) (a' := b) c u) (closingMap b c v) =
      closingMap a c (v ⋄ m.tensor c c a b (S.one _) u)
  r (a b c) (u : S.cohomology (diagramObj x b) (diagramObj x c)) (v) :
    actOnModule N (east (x := x) (b := b) (b' := c) a u) (closingMap a c v) =
      closingMap a b (v ⋄ m.tensor b c a a u (S.one _))

variable {m : TensorLaw x} {Y : DGModule (tensorSquare x)} {N : DGModule (opp.obj (tensorSquare x))}

open HochschildChains OAI.CategoryTheory.DG.DGModule

namespace DiagonalRealization
variable (s : DiagonalRealization m Y) (o : DualityBases m)

abbrev evalOpening (a b) :=
  (s.openingMap a b).comp (toHom (o.coevaluation a b))

lemma eval_comp_left (a b c : Diagram) (u : o.arrows.dg.homComplex a b) (v : o.arrows.dg.homComplex c a) :
    s.evalOpening o b c (composition (A := o.arrows.dg.toCategory) u v) =
      DotAction.action Y (west (x := x) (a := a) (a' := b) c ((o.reversed b a).realize u))
        (s.evalOpening o a c v) := by
  refine ket_bilin (o.arrows.dg.compPair c a b).e (DotAction.action (i := (a, c)) (j := (b, c)) Y)
    ((west (x := x) (a := a) (a' := b) c).map.comp (o.reversed b a).realize)
    (s.evalOpening o a c).map (s.evalOpening o b c).map ?_ u v
  intro i j
  refine Eq.trans ?_ (s.l a b c ((o.reversed b a).realize ⌜i⌝)
      ((o.coevaluation a c).realize ⌜j⌝)).symm
  erw [DiagonalResolution.coef]
  exact congrArg (s.openingMap b c) (o.coevaluation_left b a c i j)

lemma eval_comp_right (a b c : Diagram) (v : o.arrows.dg.homComplex b a) (u : o.arrows.dg.homComplex c b) :
    s.evalOpening o a c (composition (A := o.arrows.dg.toCategory) v u) =
      DotAction.action Y (east (x := x) (b := b) (b' := c) a ((o.forward b c).realize u))
        (s.evalOpening o a b v) := by
  refine ket_bilin (o.arrows.dg.compPair c b a).e (DotAction.action (i := (a, b))
      (j := (a, c)) Y).flip
    (s.evalOpening o a b).map ((east (x := x) (b := b) (b' := c) a).map.comp (o.forward b c).realize)
    (s.evalOpening o a c).map ?_ v u
  intro i j
  refine Eq.trans ?_ (s.r a b c ((o.forward b c).realize ⌜j⌝)
      ((o.coevaluation a b).realize ⌜i⌝)).symm
  erw [DiagonalResolution.coef]
  exact congrArg (s.openingMap a c) (o.coevaluation_right a b c i j)

def comparisonMap : diagonalModule o.arrows.dg.toCategory ⟶ restrict (tensorActions o) Y where
  app ab := s.evalOpening o ab.1 ab.2
  linear z v := by
    refine linear_of_tensorFactors (diagonalModule o.arrows.dg.toCategory)
      (restrict (tensorActions o) Y)
      (fun ab => (s.evalOpening o ab.1 ab.2).map) ?_ ?_ z v
    · intro a b c u v
      rw [show W c u = L (A := o.arrows.dg.toCategory) c u from rfl, skin_L]
      change _ = DotAction.action Y ((tensorActions o).map _ _
          (L (A := o.arrows.dg.toCategory) c u)) _
      rw [plant_L]
      exact eval_comp_left ..
    · intro a b c u v
      rw [show E a u = R a u from rfl, skin_R (concentratedHoms_positiveCategory _)]
      change _ = DotAction.action Y ((tensorActions o).map _ _ (R a u)) _
      rw [plant_R]
      exact eval_comp_right ..

lemma launch_we : WeakEq (s.comparisonMap o) :=
  fun z => quasi_bij _ ((s.bij z.1 z.2).comp (o.coevaluation z.1 z.2).bijective)

end DiagonalRealization

namespace OppositeRealization
variable (s : OppositeRealization m N) (o : DualityBases m)

abbrev evalClosing (a b) :=
  (s.closingMap a b).comp (toHom (o.evaluation b a))

lemma eval_comp_left (a b c : Diagram) (v : o.arrows.dg.homComplex b c) (u : o.arrows.dg.homComplex a b) :
    s.evalClosing o a c (composition (A := o.arrows.dg.toCategory) v u) =
      actOnModule N (west (x := x) (a := a) (a' := b) c ((o.reversed b a).realize u))
        (s.evalClosing o b c v) := by
  refine ket_bilin (o.arrows.dg.compPair a b c).e (actOnModule (i := (a, c)) (j := (b, c)) N).flip
    (s.evalClosing o b c).map ((west (x := x) (a := a) (a' := b) c).map.comp (o.reversed b a).realize)
    (s.evalClosing o a c).map ?_ v u
  intro i j
  refine Eq.trans ?_ (s.l a b c ((o.reversed b a).realize ⌜j⌝)
      ((o.evaluation c b).realize ⌜i⌝)).symm
  erw [DiagonalResolution.coef]
  exact congrArg (s.closingMap a c) (o.evaluation_right c b a i j)

lemma eval_comp_right (a b c : Diagram) (u : o.arrows.dg.homComplex c b) (v : o.arrows.dg.homComplex a c) :
    s.evalClosing o a b (composition (A := o.arrows.dg.toCategory) u v) =
      actOnModule N (east (x := x) (b := b) (b' := c) a ((o.forward b c).realize u))
        (s.evalClosing o a c v) := by
  refine ket_bilin (o.arrows.dg.compPair a c b).e (actOnModule (i := (a, b)) (j := (a, c)) N)
    ((east (x := x) (b := b) (b' := c) a).map.comp (o.forward b c).realize)
    (s.evalClosing o a c).map (s.evalClosing o a b).map ?_ u v
  intro i j
  refine Eq.trans ?_ (s.r a b c ((o.forward b c).realize ⌜i⌝) ((o.evaluation c a).realize ⌜j⌝)).symm
  erw [DiagonalResolution.coef]
  exact congrArg (s.closingMap a b) (o.evaluation_left b c a i j)

def comparisonMap : revDiag o.arrows.dg.toCategory ⟶ restrict (opp.map (tensorActions o)) N where
  app ab := s.evalClosing o ab.1 ab.2
  linear z v := by
    refine linear_grain' (concentratedHoms_enveloping _) (revDiag o.arrows.dg.toCategory)
      (restrict (opp.map (tensorActions o)) N)
      (fun ab => (s.evalClosing o ab.1 ab.2).map) ?_ ?_ z v
    · intro a b c u v
      rw [show W c u = L (A := o.arrows.dg.toCategory) c u from rfl,
          reverse_L (concentratedHoms_positiveCategory _)]
      change _ = actOnModule N ((tensorActions o).map _ _ (L (A := o.arrows.dg.toCategory) c u)) _
      rw [plant_L]
      exact eval_comp_left ..
    · intro a b c u v
      rw [show E a u = R a u from rfl, reverse_R]
      change _ = actOnModule N ((tensorActions o).map _ _ (R a u)) _
      rw [plant_R]
      exact eval_comp_right ..

lemma launch_we : WeakEq (s.comparisonMap o) :=
  fun z => quasi_bij _ ((s.bij z.1 z.2).comp (o.evaluation z.2 z.1).bijective)

end OppositeRealization

variable {G B : DGCat}

structure DotDifferenceLift (m : TensorLaw x) (i : tensorSquare x ⟶ G) (s t : G ⟶ B) (b : B.Obj)
    (d : S.cohomology (x .zero) (x .zero)) where
  element : CentralElement G
  liftsDifference (p) : i.map p p (dotDifference m d p) = element.value (i.obj p)
  annihilates : element.Annihilates (pullRepresentable s b)
  mapsToZero (g) : t.map g g (element.value g) = 0

theorem sky {T : Morita.DGAlgebra} {i : tensorSquare x ⟶ G} {s t : G ⟶ B} {b : B.Obj}
    (dry : ConcentratedHoms G) (warm : AdmitsComparison T i s t b)
    (o : DualityBases m)
    (am : DiagonalRealization m (PullRepresentable i s b))
    (pm : OppositeRealization m (PullCorepresentable i t b))
    (z : DotDifferenceLift m i s t b (dot o)) :
    Nonempty (Massey.NonzeroTriple T) := by
  have w : AdmitsComparison T (tensorActions o ≫ i) s t b :=
    (admitsComparison_D (plant_morita o) i s t).mpr warm
  have test :=
    ((centralDots o).admitsOperatorLift o.nonzeroSecondaryClass).map (am.launch_we o)
      (pm.launch_we o)
  refine w.exists_nonzeroTriple _ _ _ dry ?_ z.annihilates z.mapsToZero test
  intro p
  exact (congrArg (i.map _ _) (plant_dotDifference o p)).trans (z.liftsDifference p)

end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

section
open _root_.CategoryTheory.Limits OAI.CategoryTheory.DG.Descent
variable {I : Type} (X : I → Cochain)
open scoped Classical

private def projectSummand (i : I) : ∐ X ⟶ X i :=
  Sigma.desc (fun j => if h : j = i then eqToHom (congrArg X h) else 0)

private lemma pinch_self (i : I) (x : X i) :
    chainHom (projectSummand X i) (chainHom (Sigma.ι X i) x) = x := by
  have h : Sigma.ι X i ≫ projectSummand X i = 𝟙 _ := by simp [projectSummand]
  exact congrArg (fun f => chainHom f x) h

private lemma pinch_else {i j : I} (h : i ≠ j) (x : X i) :
    chainHom (projectSummand X j) (chainHom (Sigma.ι X i) x) = 0 := by
  have k : Sigma.ι X i ≫ projectSummand X j = 0 := by simp [projectSummand,h]
  exact congrArg (fun f => chainHom f x) k

private lemma deck_sum (x : (∐ X).V) :
    ∃ s : Finset I, ∀ t, s ⊆ t →
      (∑ i ∈ t, chainHom (Sigma.ι X i) (chainHom (projectSummand X i) x)) = x := by
  induction x using sum_induction
  case zero => exact ⟨∅,by simp⟩
  case add x y h k =>
    obtain ⟨s, h⟩ := h
    obtain ⟨r, k⟩ := k
    refine ⟨s ∪ r, fun t l => ?_⟩
    simp only [CochainMap.map_add, Finset.sum_add_distrib]
    exact congrArg₂ _ (h t (Finset.subset_union_left.trans l))
      (k t (Finset.subset_union_right.trans l))
  case atom i x =>
    refine ⟨{i}, fun t l => ?_⟩
    rw [Finset.sum_eq_single_of_mem i (l (Finset.mem_singleton_self i))]
    · exact congrArg _ (pinch_self X i x)
    · intro j _ h
      erw [pinch_else X (Ne.symm h) x, CochainMap.map_zero]

private lemma deck_ind (p : Morita.Cohomology (∐ X) → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (x : Morita.Cohomology (∐ X)) (atom : ∀ i, p (cohomologyMap (Sigma.ι X i)
          (cohomologyMap (projectSummand X i) x))) :
    p x := by
  obtain ⟨m, cm, rfl⟩ := (∐ X).surj x
  obtain ⟨s, h⟩ := deck_sum X m
  let q (x : (∐ X).V) := ∃ c, p ((∐ X).cl x c)
  suffices u : q m from Exists.choose_spec u
  rw [← h s (by rfl)]
  refine Finset.sum_induction _ q ?_ ?_ (fun i _ => ?_)
  · rintro x y ⟨h, u⟩ ⟨k, v⟩
    refine ⟨by rw [_root_.map_add, h, k, zero_add], ?_⟩
    rw [Cochain.cl_add _ h k]
    exact add _ _ u v
  · exact ⟨map_zero _, by rwa [Cochain.cl_zero]⟩
  · exact ⟨map_closed _ (map_closed _ cm), atom i⟩

lemma concentratedInZero_coprod (w : ∀ i, ConcentratedInZero (X i).coh) :
    ConcentratedInZero (∐ X).coh := by
  intro g h x hx
  refine deck_ind X (· = 0) rfl (by rintro _ _ rfl rfl; exact add_zero _) x ?_
  intro i
  rw [w i h ((cohomologyMap (projectSummand X i)).map_degree hx)]
  exact map_zero _

end

variable {I : Type} [SmallCategory I] (X : I ⥤ DGCat)

lemma air_reed (w : ∀ i, CohomologyInZero (X.obj i)) :
    CohomologyInZero (DGGrothendieck X) :=
  fun x y => concentratedInZero_coprod (DGGrothendieck.homSummand X x y) (fun _ => w _ _ _)

open OAI.CategoryTheory.DG.Descent
variable {i j : I} {x : (X.obj i).Obj} {y : (X.obj j).Obj}

private lemma bijective_inclusion [Subsingleton (i ⟶ j)] {a : i ⟶ j}
    {s : (X.obj j).Obj} (h : ObjEq (X.map a) x s) :
    Function.Bijective (DGGrothendieck.incl X h y) := by
  subst s
  refine ⟨Function.LeftInverse.injective
    (pinch_self (DGGrothendieck.homSummand X ⟨i, x⟩ ⟨j, y⟩) a), fun t => ?_⟩
  induction t using DGGrothendieck.ind_homSum
  case zero => exact ⟨0,CochainMap.map_zero _⟩
  case add t u h k =>
    obtain ⟨w, e⟩ := h
    obtain ⟨r, f⟩ := k
    exact ⟨w+r, (CochainMap.map_add ..).trans (congrArg₂ _ e f)⟩
  case atom b z =>
    cases Subsingleton.elim a b
    exact ⟨z, rfl⟩

lemma enter_ff (i : I) [Subsingleton (i ⟶ i)] : QuasiFullyFaithful (DGGrothendieck.fiberIncl X i) :=
  fun _ _ => quasi_bij _ (bijective_inclusion X _)

abbrev inducedHomologyMap {A B : DGCat} (f : A ⟶ B) :
    cohomologyCategory A ⟶ cohomologyCategory B where
  obj := f.obj
  map := (mapCohomology f).map
  map_comp := (mapCohomology f).map_comp
  map_unit := (mapCohomology f).map_unit

def transitionClass (a : i ⟶ j) (x : (X.obj i).Obj) :
    (cohomologyCategory (DGGrothendieck X)).homComplex ⟨i, x⟩ ⟨j, (X.map a).obj x⟩ :=
  ((DGGrothendieck X).homComplex _ _).cl (DGGrothendieck.transition X (refl (X.map a) x))
    (DGGrothendieck.transition_closed X _).2

abbrev cohomologyInclusion (i : I) := inducedHomologyMap (DGGrothendieck.fiberIncl X i)

lemma transitionClass_natural (a : i ⟶ j) (p : (cohomologyCategory (X.obj i)).homComplex x x) :
    transitionClass X a x ◦ (cohomologyInclusion X i).map _ _ p =
      (cohomologyInclusion X j).map _ _ ((inducedHomologyMap (X.map a)).map _ _ p) ◦ transitionClass
        X a x := by
  obtain ⟨v, cv, rfl⟩ := ((X.obj i).homComplex x x).surj p
  exact Cochain.cl_congr ((DGGrothendieck X).homComplex _ _)
    (DGGrothendieck.transition_natural X (refl (X.map a) x) (refl (X.map a) x) v)

lemma reed_ind (p : (cohomologyCategory (DGGrothendieck X)).homComplex ⟨i, x⟩ ⟨j, y⟩ → Prop)
    (zero : p 0) (add : ∀ u v, p u → p v → p (u+v))
    (rope : ∀ (a : i ⟶ j) (v : (cohomologyCategory (X.obj j)).homComplex ((X.map a).obj x) y),
      p ((cohomologyInclusion X j).map _ _ v ◦ transitionClass X a x))
    (z) : p z := by
  let W := DGGrothendieck.homSummand X ⟨i, x⟩ ⟨j, y⟩
  refine deck_ind W p zero add z (fun a => ?_)
  obtain ⟨v, c, e⟩ := (W a).surj (cohomologyMap (projectSummand W a) z)
  rw [← e]
  refine Eq.mp (congrArg p ?_) (rope a ((W a).cl v c))
  exact Cochain.cl_congr ((DGGrothendieck X).homComplex _ _) (DGGrothendieck.transition_fiberIncl X
      (refl (X.map a) x) v)

lemma composition_map {A B : DGCat} (f : A ⟶ B) {a b c} (x : A.homComplex b c)
    (y : A.homComplex a b) :
    f.map _ _ (x ◦ y) = f.map _ _ x ◦ f.map _ _ y := f.map_comp ..

structure CentralFamily where
  element (i : I) : CentralElement (cohomologyCategory (X.obj i))
  compatible {i j : I} (a : i ⟶ j) :
    (element i).PreservesDot (inducedHomologyMap (X.map a)) (element j)

namespace CentralFamily

variable {X} (s : CentralFamily X)

lemma along (a : i ⟶ j) (v : (cohomologyCategory (X.obj j)).homComplex ((X.map a).obj x) y) :
    (cohomologyInclusion X j).map _ _ ((s.element j).value y) ◦
      ((cohomologyInclusion X j).map _ _ v ◦ transitionClass X a x) =
    ((cohomologyInclusion X j).map _ _ v ◦ transitionClass X a x) ◦
      (cohomologyInclusion X i).map _ _ ((s.element i).value x) := by
  rw [composition_assoc, transitionClass_natural, s.compatible a x]
  rw [← composition_assoc, ← composition_map, ← composition_assoc, ← composition_map]
  exact congrArg
    (fun z => (cohomologyInclusion X j).map _ _ z ◦ transitionClass X a x)
    ((s.element j).central v)

def centralElement : CentralElement (cohomologyCategory (DGGrothendieck X)) where
  value x := (cohomologyInclusion X x.1).map _ _ ((s.element x.1).value _)
  homogeneous x := ((cohomologyInclusion X x.1).map _ _).preservesDegree ((s.element x.1).homogeneous _)
  central := by
    rintro ⟨i, x⟩ ⟨j, y⟩ z
    refine reed_ind X (fun z => _ ◦ z = z ◦ _) ?_ ?_ (fun a v => s.along a v) z
    · simp
    · intros; simp [*]

end CentralFamily
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
