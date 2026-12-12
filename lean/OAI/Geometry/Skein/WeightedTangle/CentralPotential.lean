import OAI.CategoryTheory.BigradedDG.TensorTwists
import OAI.Geometry.Skein.WeightedTangle.OppositeLabels
import OAI.Geometry.Skein.WeightedTangle.OppositeTransport

/-!
A central graded potential specifies the twist at each site. Integral maps and retractions compare
its reductions and localizations.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open OAI.CategoryTheory.BigradedDG.Curved OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory

/-- A curved enhancement of ordinary categories. -/
structure PotentialModel (A : OrdinaryTheory) where
  ambient {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : DGCat
  enter {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : (A.interpretation.category s.forgetWeights).dgCategory ⟶ ambient s
  ff {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x y : A.interpretation.category s.forgetWeights) :
    ((enter s).map x y).QuasiIso
  es {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x : (ambient s).Obj) :
    ∃ y, (ambient s).bundled.Isomorphic ((enter s).obj y) x
  potential {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : Potential (ambient s)
  zero_of_noPorts {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (no : s.count = 0) : (potential s).IsZero

variable {A B : OrdinaryTheory} {s : WeightedTangle.Site M}

structure TwistModel (A : OrdinaryTheory) extends PotentialModel A where
  labels : Labels
  forgetfulLabels : ForgetfulLabels labels A.labels
  twist {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s) :
    TwistingCochain (ambient s) ((enter s).obj (A.interpretation.eval (forgetfulLabels.closedTerm x)))
  solves {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm labels True s) :
    (twist x).curvatureDefect (potential s) = 0

namespace TwistModel
variable (R : TwistModel A)

abbrev value (x : ClosedTerm R.labels True s) : TwistedObject (R.potential s) :=
  ⟨_, R.twist x, R.solves x⟩

def interpretation (l : Bool) : Interpretation R.labels where
  category s := ((R.potential s).twisted l).bundled
  eval := R.value

abbrev integral : Interpretation R.labels := R.interpretation false

abbrev laurent : Interpretation R.labels := R.interpretation true

/-- w^{-n}, assuming admissible. -/
abbrev inversePower {l : Bool} (x : ClosedTerm R.labels True s) (n : ℤ) (hn : l = false → n ≤ 0) :
    (R.interpretation l).homology x x :=
  parameterClass (R.value x) n hn

end TwistModel

variable {C E : DGCat}

abbrev mapOnHomology (f : C ⟶ E) {x y : C.Obj} :
    Morita.CohomologyMap (C.bundled.homComplex x y) (E.bundled.homComplex (f.obj x) (f.obj y)) :=
  Morita.CohomologyMap.ofMap (f.map x y)

lemma mapOnHomology_one (f : C ⟶ E) (x) :
    mapOnHomology f (C.bundled.one x) = E.bundled.one (f.obj x) :=
  Cochain.cl_congr _ (f.map_unit _)

lemma mapOnHomology_mul (f : C ⟶ E) {x y z} (u : C.bundled.cohomology y z)
    (v : C.bundled.cohomology x y) :
    mapOnHomology f (u ⋄ v) = mapOnHomology f u ⋄ mapOnHomology f v := by
  obtain ⟨u, hu, rfl⟩ := Cochain.surj _ u
  obtain ⟨v, hv, rfl⟩ := Cochain.surj _ v
  rw [Morita.IndexedCategory.mul, Pairing.H_cl]
  change mapH _ _ = Morita.IndexedCategory.mul _ (mapH _ _) (mapH _ _)
  rw [Morita.IndexedCategory.mul, mapH_cl, mapH_cl, mapH_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (f.map_comp ..)

lemma PotentialModel.enter_bij (R : PotentialModel A) (s : WeightedTangle.Site M)
    (x y : A.interpretation.category s.forgetWeights) :
    Bijective (mapOnHomology (R.enter s) (x := x) (y := y)) :=
  mapH_bijective _ (R.ff _ _ _)

namespace TwistModel
variable (R : TwistModel A) {x y : ClosedTerm R.labels True s}

def reduceHom :
    Morita.CohomologyMap (R.integral.complex x y) (A.interpretation.complex
        (R.forgetfulLabels.closedTerm x) (R.forgetfulLabels.closedTerm y)) :=
  ((mapOnHomology (R.enter s)).inv (R.enter_bij ..)).comp specializeH

lemma enter_reduceHom (u : R.integral.homology x y) :
    mapOnHomology (R.enter s) (R.reduceHom u) = specialize u :=
  Morita.CohomologyMap.apply_inv _ (R.enter_bij ..) _

lemma reduceHom_one (x : ClosedTerm R.labels True s) :
    R.reduceHom (R.integral.one x) = A.interpretation.one _ := by
  apply (R.enter_bij s _ _).injective
  exact (R.enter_reduceHom _).trans ((mapOnHomology_one (R.potential s).specialize _).trans
    (mapOnHomology_one (R.enter s) _).symm)

lemma reduceHom_mul {z} (u : R.integral.homology y z) (v : R.integral.homology x y) :
    R.reduceHom (u ⋄ v) = R.reduceHom u ⋄ R.reduceHom v := by
  apply (R.enter_bij s _ _).injective
  refine (R.enter_reduceHom _).trans ((mapOnHomology_mul (R.potential s).specialize u v).trans ?_)
  exact ((mapOnHomology_mul (R.enter s) (R.reduceHom u) (R.reduceHom v)).trans
    (congrArg₂ (fun a b => a ⋄ b) (R.enter_reduceHom u) (R.enter_reduceHom v))).symm

def reduction : InterpretationMap R.integral A.interpretation R.forgetfulLabels.termMap where
  map := R.reduceHom
  map_one := R.reduceHom_one
  map_mul := R.reduceHom_mul

def localization : InterpretationMap R.integral R.laurent (.id R.labels True) where
  map {_ s x y} := mapOnHomology (R.potential s).toLaurent (x := R.value x) (y := R.value y)
  map_one {_ s} x := mapOnHomology_one (R.potential s).toLaurent (R.value x)
  map_mul {_ s _ _ _} u v := mapOnHomology_mul (R.potential s).toLaurent u v

def twistSystem : TwistSystem A where
  labels := R.labels
  forgetfulLabels := R.forgetfulLabels
  interpretations := R.interpretation
  reduction := R.reduction
  localization := R.localization
  inversePower _ := R.inversePower
  grade _ _ _ _ _ h := parameterClass_gr _ h
  zero _ _ _ _ := rfl
  add _ _ _ _ _ _ _ _ := parameterClass_add _ _ _
  comm _ _ _ _ _ u _ h := parameterClass_comm u h
  positivePower_reduces x _ hn := by
    apply (R.enter_bij _ _ _).injective
    exact (R.enter_reduceHom _).trans ((specialize_parameterClass _ hn).trans (map_zero _).symm)
  localizesPower _ _ _ := rfl

end TwistModel

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

structure CentralPotential (A : OrdinaryTheory) where
  component {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x : A.interpretation.category s.forgetWeights) : (A.interpretation.category s.forgetWeights).cohomology x x
  grade {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x : A.interpretation.category s.forgetWeights) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (0, 2) (component s x)
  comm {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) {x y : A.interpretation.category s.forgetWeights}
      (u : (A.interpretation.category s.forgetWeights).cohomology x y) :
    component s y ⋄ u = u ⋄ component s x

variable {A : OrdinaryTheory}

def CentralPotential.Represents (z : CentralPotential A) (R : PotentialModel A) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M)
    (x : A.interpretation.category s.forgetWeights),
    mapOnHomology (R.enter s) (z.component s x) = (R.potential s).cls _

def CentralPotential.FromModel (z : CentralPotential A) (T : TwistSystem A) : Prop :=
  ∃ R : TwistModel A, T = R.twistSystem ∧ z.Represents R.toPotentialModel

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

structure CentralPotential.LiftCriterion (z : CentralPotential A) (T : TwistSystem A) : Prop where
  vanishes {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x : ClosedTerm T.labels True s) :
    z.component s (A.interpretation.eval (T.forgetfulLabels.closedTerm x)) = 0
  hit {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) (x : A.interpretation.category s.forgetWeights)
    (g : z.component s x = 0)
    (h : ∀ d : Degree, d.1 < 0 → VanishesIn (A.interpretation.category s.forgetWeights).underlying x x d) :
    ∃ y, (A.interpretation.category s.forgetWeights).Isomorphic x (A.interpretation.eval (T.forgetfulLabels.closedTerm y))

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily
open OAI.CategoryTheory.BigradedDG.Curved OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG _root_.CategoryTheory MonoidalCategory Function

variable {M : Manifold.Collars.CollaredPiece 2} {A : OrdinaryTheory}

structure TensorContext (X : Labels) (M : Manifold.Collars.CollaredPiece 2) where
  regularOp : RegularOp (fun _ : Bool => vac M) (vac M)
  clean : regularOp.profile = 0
  leg : ClosedTerm X True (vac M)

abbrev TensorContext.partialContext {X} (c : TensorContext X M) : Context X True (vac M) (vac M) :=
  (Term.pure X c.regularOp).high c.leg

abbrev TensorContext.tensor {X} (c : TensorContext X M) (y : ClosedTerm X True (vac M)) :
    ClosedTerm X True (vac M) :=
  c.partialContext.fill y

private def transportHom {X} {C : Interpretation X} {s : Site M}
    {x y x' y' : ClosedTerm X True s} (hx : x' = x) (hy : y' = y) (a : C.homology x y) :
    C.homology x' y' := hx.symm ▸ hy.symm ▸ a

private lemma transportHom_line {X} {C : Interpretation X} {s : Site M}
    {x y x' y' : ClosedTerm X True s} (hx : x' = x) (hy : y' = y) (a : C.homology x y) :
    C.arrow x' y' (transportHom hx hy a) = C.arrow x y a := by
  cases hx; cases hy; rfl

namespace TwistSystem
variable (T : TwistSystem A)

abbrev emptyBoundaryTerms (M) := ClosedTerm T.labels True (vac M)

abbrev forgetAtEmpty (x : T.emptyBoundaryTerms M) : ClosedTerm A.labels True (vac M) :=
  T.forgetfulLabels.closedTerm x

abbrev underlyingHom (x y : T.emptyBoundaryTerms M) :=
  A.interpretation.homology (T.forgetAtEmpty x) (T.forgetAtEmpty y)

/-- Whiskering on reduction. -/
def tensorHom (c : TensorContext T.labels M) {x y} (a : T.underlyingHom x y) :
    T.underlyingHom (c.tensor x) (c.tensor y) :=
  transportHom (ForgetfulLabels.fill T.forgetfulLabels c.partialContext x)
    (ForgetfulLabels.fill T.forgetfulLabels c.partialContext y)
    (A.action.act (T.forgetfulLabels.term c.partialContext) a)

lemma tensorHom_eq (c : TensorContext T.labels M) {x y} (a : T.underlyingHom x y) :
    A.interpretation.arrow (T.forgetAtEmpty (c.tensor x)) (T.forgetAtEmpty (c.tensor y))
      (T.tensorHom c a) =
      A.action.applyContext (T.forgetfulLabels.term c.partialContext)
        (A.interpretation.arrow (T.forgetAtEmpty x) (T.forgetAtEmpty y) a) :=
  transportHom_line (ForgetfulLabels.fill T.forgetfulLabels c.partialContext x)
    (ForgetfulLabels.fill T.forgetfulLabels c.partialContext y)
    (A.action.act (T.forgetfulLabels.term c.partialContext) a)

end TwistSystem

structure TensorLifting (T : TwistSystem A) : Prop where
  essentiallySurjective {M : Manifold.Collars.CollaredPiece 2} (x : A.interpretation.category (vac M)) :
    ∃ z, (A.interpretation.category (vac M)).Isomorphic x (A.interpretation.eval (T.forgetAtEmpty z))
  fromSource {M : Manifold.Collars.CollaredPiece 2} (c : TensorContext T.labels M) (y w : T.emptyBoundaryTerms M)
    (a : T.underlyingHom w (c.tensor y)) (g : Morita.Homogeneous 0 a)
    (bij : Bijective (fun u : T.underlyingHom y y => T.tensorHom c u ⋄ a)) :
    ∃ y', ∃ e : A.interpretation.iso (T.forgetAtEmpty y) (T.forgetAtEmpty y'),
      ∃ b : T.integral.homology w (c.tensor y'), Morita.Homogeneous 0 b ∧ T.reduceHom b = T.tensorHom c e.val ⋄ a
  toTarget {M : Manifold.Collars.CollaredPiece 2} (c : TensorContext T.labels M) (y w : T.emptyBoundaryTerms M)
    (a : T.underlyingHom (c.tensor y) w) (g : Morita.Homogeneous 0 a)
    (bij : Bijective (fun u : T.underlyingHom y y => a ⋄ T.tensorHom c u)) :
    ∃ y', ∃ e : A.interpretation.iso (T.forgetAtEmpty y') (T.forgetAtEmpty y),
      ∃ b : T.integral.homology (c.tensor y') w, Morita.Homogeneous 0 b ∧ T.reduceHom b = a ⋄ T.tensorHom c e.val

namespace TwistModel
variable (R : TwistModel A)

abbrev ambientVacuum (M) := R.ambient (vac M)

abbrev vacuumPotential (M) := R.potential (vac M)

abbrev tensorPotential (M) := (R.vacuumPotential M).externalTensor (R.vacuumPotential M)

abbrev underlyingMap (x y : R.twistSystem.emptyBoundaryTerms M)
    (a : R.twistSystem.underlyingHom x y) :
    (R.ambientVacuum M).bundled.cohomology (R.value x).obj (R.value y).obj :=
  mapOnHomology (R.enter (vac M)) a

end TwistModel

structure TensorSpan (R : TwistModel A) (c : TensorContext R.labels M) where
  source : DGCat
  potential : Potential source
  l : source ⟶ R.ambientVacuum M ⊗ R.ambientVacuum M
  r : source ⟶ R.ambientVacuum M
  preservesTensorPotential : PreservesPotential potential (R.tensorPotential M) l
  preservesPotential : PreservesPotential potential (R.vacuumPotential M) r
  ff (x y) : Bijective (mapOnHomology l (x := x) (y := y))
  liftObj (y : R.twistSystem.emptyBoundaryTerms M) : TwistedObject potential
  left (y) : (((R.tensorPotential M).twisted false).bundled).Iso
    (preservesTensorPotential.give (liftObj y)) ((R.value c.leg).externalTensor (R.value y))
  right (y) : R.integral.category (vac M) |>.Iso
    (preservesPotential.give (liftObj y)) (R.value (c.tensor y))

  compatibleOnHom (x y) (u : R.twistSystem.underlyingHom x y)
    (f : source.bundled.cohomology (liftObj x).obj (liftObj y).obj)
    (h : specialize (left y).val ⋄ mapOnHomology l f =
      mapOnHomology (includeRight (R.value c.leg).obj (R.ambientVacuum M)) (R.underlyingMap x y u) ⋄ specialize (left x).val) :
    specialize (right y).val ⋄ mapOnHomology r f =
      R.underlyingMap _ _ (R.twistSystem.tensorHom c u) ⋄ specialize (right x).val

structure TensorPresentation (R : TwistModel A) : Prop where
  hit : LabelSurjective R.integral
  span {M : Manifold.Collars.CollaredPiece 2} (c : TensorContext R.labels M) : Nonempty (TensorSpan R c)

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

variable {A : OrdinaryTheory} {T : TwistedTheory A} {s : WeightedTangle.Site M}

structure Reversal (T : TwistedTheory A) where
  minus : OppositeLabels T.labels T.labels
  map {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm T.labels True s} :
    CategoryTheory.BigradedDG.Morita.CohomologyMap (T.laurent.complex x y) (T.laurent.complex (minus.closedTerm y) (minus.closedTerm x))

def Reversal.over (R : Reversal T) (u : Arrow T.laurent s) :
    Arrow T.laurent s.minus :=
  T.laurent.arrow _ _ (R.map u.val)

structure ReflectionEquivalence (T : TwistedTheory A) extends Reversal T where
  ff {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x y : ClosedTerm T.labels True s) :
    Bijective (map (x := x) (y := y))
  one {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm T.labels True s) :
    map (T.laurent.one x) = T.laurent.one _
  laurentPower {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm T.labels True s) (n : ℤ) :
    map (T.laurentPower x n) = T.laurentPower _ n
  mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y z : ClosedTerm T.labels True s}
      {u : T.laurent.homology y z} {v : T.laurent.homology x y} {d e} (gu : CategoryTheory.BigradedDG.Morita.Homogeneous d u) (gv : CategoryTheory.BigradedDG.Morita.Homogeneous e v) :
    map (u ⋄ v) = CategoryTheory.BigradedDG.koszulSign d e • (map v ⋄ map u)
  action {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} (P : Context T.labels True t s)
      (u : Arrow T.laurent t) :
    toReversal.over ((T.action true).applyContext P u) =
      (T.action true).applyContext (minus.term P) (toReversal.over u)
  move {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M} {p q : P}
      (x y : ClosedPath T.labels True s p q) (u : T.laurent.homology x.lo y.lo) :
    map ((T.transport true).move x y u) =
      (T.transport true).move ((minus.termMap True).closedPath y) ((minus.termMap True).closedPath x)
        (map (x := x.lo) (y := y.lo) u)

namespace ReflectionEquivalence
variable (F : ReflectionEquivalence T)

private lemma transportArrow_back {X : Labels} {C : Interpretation X} {W : FunctorialAction C}
    (D : Transport W True) {p q : P}
    (a : ClosedPath X True (fun _ => s) p q) :
    D.move a (TermPath.const p q a.lo) (C.one a.lo) = D.transportArrow a.symm := by
  have h := D.transportArrow_any a (TermPath.const p q a.lo) (C.one a.lo)
  rw [D.transportArrow_const] at h
  conv_lhs =>
    rw [← CategoryTheory.BigradedDG.Morita.cohomComp_id (D.move a _ _)]
    erw [← show D.transportArrow a ⋄ D.transportArrow a.symm =
        (C.category s).underlying.one _ from D.transportArrow_cancel a.symm]
  erw [← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, ← h]
  exact (CategoryTheory.BigradedDG.Morita.cohomComp_assoc ..).trans
    ((CategoryTheory.BigradedDG.Morita.id_cohomComp _).trans
      (CategoryTheory.BigradedDG.Morita.id_cohomComp _))

lemma transportArrow {p q : P} (a : ClosedPath T.labels True (fun _ => s) p q) :
    F.map ((T.transport true).transportArrow a) =
      (T.transport true).transportArrow (((F.minus.termMap True).closedPath a).symm) :=
  (F.move (TermPath.const p q a.lo) a _).trans
    ((congrArg _ (F.one _)).trans (transportArrow_back _ _))

end ReflectionEquivalence

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

variable {A : OrdinaryTheory} {G : BareTheory} {T : TwistedTheory A} {R : DenseEmbedding G A}

/-- Singular Laurent drift. -/
structure CollisionTransport (T : TwistedTheory A) extends Transport (T.action true) False where
  regular_eq : toTransport.regular = T.transport true

namespace CollisionTransport
variable (W : CollisionTransport T) {p q : P}

lemma move_regular {s : P → WeightedTangle.Site M} (x y : ClosedPath T.labels True s p q)
    (u : T.laurent.homology x.lo y.lo) :
    W.move x.loosen y.loosen u = (T.transport true).move x y u := by
  rw [← W.regular_eq]
  rfl

end CollisionTransport

structure Dilation (W : CollisionTransport T) (k : ℝ) (h : 0 < k) where
  key : (Reweighting.scale k h).LabelAction T.labels T.labels
  map : TransportMap W.toTransport W.toTransport (key.termMap False)
  laurentPower {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm T.labels True s) (n : ℤ) :
    map.map (T.laurentPower x n) = ((k : ℂ) ^ (-n)) • T.laurentPower (key.closedTerm x) n

variable {W : CollisionTransport T}

def Dilation.PreservesExpansion {k h} (F : Dilation W k h) (H : LaurentExpansion R T) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
    (u : T.laurentHom x y),
    ∃ v : T.laurentHom x y, HEq (F.map.mapArrow (T.arrow _ _ u)) (T.arrow _ _ v) ∧
      ∀ n : ℤ, H.expand v n = ((k : ℂ) ^ (-n)) • H.expand u n

structure BareTheory.Flip (G : BareTheory) where
  map {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} :
    CategoryTheory.BigradedDG.Morita.CohomologyMap ((G.dg s).homComplex x y) ((G.dg s.opposite).homComplex y.opposite x.opposite)

def ReflectionEquivalence.PreservesExpansion (F : ReflectionEquivalence T)
    (H : LaurentExpansion R T) (f : G.Flip) :
    Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
    (u : T.laurentHom x y),
    ∃ v : T.laurentHom y.opposite x.opposite, HEq (F.over (T.arrow _ _ u)) (T.arrow _ _ v) ∧
      ∀ n : ℤ, H.expand v n = f.map (H.expand u n)

def RescalingInvariant (W : CollisionTransport T) (H : LaurentExpansion R T) : Prop :=
  ∀ k h, ∃ F : Dilation W k h, F.PreservesExpansion H

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {A B : OrdinaryTheory} {T : TwistedTheory A} {U : TwistedTheory B}

structure CollisionMap (W : CollisionTransport T) (V : CollisionTransport U) where
  label : LabelMap U.labels T.labels
  map : TransportMap V.toTransport W.toTransport (label.relabel False)

/-- Tagged trace comparison. Both evaluations agree on Laurent arrows on wire terms. There is a
joint section on labels (weight zero). -/
structure CollisionRetraction (W : CollisionTransport T) (V : CollisionTransport U) where
  down : Bool → CollisionMap W V
  agree {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x y : RegularTangle s)
      (u : U.laurent.homology (ClosedTerm.of U.labels x) (ClosedTerm.of U.labels y)) :
    (down true).map.mapArrow (U.laurent.arrow _ _ u) =
      (down false).map.mapArrow (U.laurent.arrow _ _ u)
  up : LabelMap T.labels U.labels
  cancel {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (b : Bool) (x : T.labels s) :
    (down b).label.send (up.send x) = x

variable {W : CollisionTransport T} {V : CollisionTransport U}

lemma CollisionRetraction.down_up (D : CollisionRetraction W V) (b : Bool)
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {g : Prop} (x : Term T.labels g t s) :
    (D.down b).label.apply (D.up.apply x) = x :=
  (LabelMap.cancel _ _ (.id _) (D.cancel b) x).trans (LabelMap.apply_id x)

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

variable {A B : OrdinaryTheory} {T : TwistedTheory A} {U : TwistedTheory B}

/-- Regular changes. -/
structure LaurentMap (U : TwistedTheory B) (T : TwistedTheory A) where
  label : LabelMap U.labels T.labels
  map : TransportMap (U.transport true) (T.transport true) (label.relabel True)

/-- Matching ordinary comparison (only objects needed). -/
def LaurentMap.Over (d : LaurentMap U T) (v : TheoryMap B A) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    (x : ClosedTerm U.labels True s),
    T.forgetfulLabels.closedTerm (d.label.apply x) = v.label.apply (U.forgetfulLabels.closedTerm x)

variable {v : TheoryMap B A}

/-- Endomorphism of tagged system erasing maps changing weight. -/
structure WeightProjection (t : WeightGrading v) extends TheoryMap B B where
  preservesObjects {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm B.labels True s} {m : ℤ}
    (xm : t.weight m x) :
    (B.interpretation.category s).Isomorphic (B.interpretation.eval x) (B.interpretation.eval (label.apply x))
  killsLowerWeights {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm B.labels True s} {m n : ℤ}
    (xm : t.weight m x) (yn : t.weight n y) (mn : n < m)
    (u : B.interpretation.homology x y) :
    transportMap.map u = 0

def CentralPotential.Compatible (z : CentralPotential A) (y : CentralPotential B)
    (v : TheoryMap B A) :
    Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M)
    (x : ClosedTerm B.labels True s.forgetWeights),
    v.transportMap.map (x := x) (y := x) (y.component s (B.interpretation.eval x)) =
      z.component s (A.interpretation.eval (v.label.apply x))

structure LaurentRetraction (T : TwistedTheory A) (U : TwistedTheory B) (t : WeightGrading v) where
  down : Bool → LaurentMap U T
  agree {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x y : RegularTangle s)
      (u : U.laurent.homology (ClosedTerm.of U.labels x) (ClosedTerm.of U.labels y)) :
    (down true).map.mapArrow (U.laurent.arrow _ _ u) =
      (down false).map.mapArrow (U.laurent.arrow _ _ u)
  up : LabelMap T.labels U.labels
  cancel {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (b : Bool) (x : T.labels s) :
    (down b).label.send (up.send x) = x
  join : TransportMap (T.transport true) (U.transport true) (up.relabel True)
  sectioned {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (b : Bool) (u : Arrow T.laurent s) :
    (down b).map.mapArrow (join.mapArrow u) = u
  «over» : (down true).Over v
  weightProjection : WeightProjection t
  off : LaurentMap U U
  overProjection : off.Over weightProjection.toTheoryMap
  factor {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm U.labels True s) :
    (down false).label.apply x = (down true).label.apply (off.label.apply x)

variable {G : BareTheory} {R : DenseEmbedding G A}

/-- Regular-drift rescaling. -/
structure RegularRescaling (H : LaurentExpansion R T) (k : ℝ) (h : 0 < k) where
  key : (Reweighting.scale k h).LabelAction T.labels T.labels
  map : TransportMap (T.transport true) (T.transport true) (key.termMap True)
  laurentPower {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm T.labels True s) (n : ℤ) :
    map.map (T.laurentPower x n) = ((k : ℂ) ^ (-n)) • T.laurentPower (key.closedTerm x) n
  rescaleCoefficients {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : T.laurentHom x y) :
    ∃ v : T.laurentHom x y, HEq (map.mapArrow (T.arrow _ _ u)) (T.arrow _ _ v) ∧
      ∀ n : ℤ, H.expand v n = ((k : ℂ) ^ (-n)) • H.expand u n
  integralMap : TransportMap (T.transport false) (T.transport false) (key.termMap True)
  localizeHom {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm T.labels True s} (u : T.integral.homology x y) :
    map.map (T.localizeHom u) = T.localizeHom (integralMap.map u)
  reduceHom {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow T.integral s) :
    T.reductionMap.mapArrow (integralMap.mapArrow u) = T.reductionMap.mapArrow u

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

variable {R : DenseEmbedding G A} {T : TwistedTheory A} {U : TwistedTheory B}

/-- Regular-drift integral rescaling. -/
structure IntegralRescaling (I : IntegralConstants R T) (k : ℝ) (h : 0 < k) where
  key : (Reweighting.scale k h).LabelAction T.labels T.labels
  map : TransportMap (T.transport false) (T.transport false) (key.termMap True)
  inversePower {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm T.labels True s) {n} (hn : AllowedPole false n) :
    map.map (T.inversePower false x n hn) = ((k : ℂ) ^ (-n)) • T.inversePower false (key.closedTerm x) n hn
  reduceHom {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (u : Arrow T.integral s) :
    T.reductionMap.mapArrow (map.mapArrow u) = T.reductionMap.mapArrow u
  const {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y) :
    HEq (map.mapArrow (T.integral.arrow _ _ (I.const u))) (T.integral.arrow _ _ (I.const u))

/-- Mirror to the opposite, integrally. -/
structure IntegralOpposite (I : IntegralConstants R T) (f : G.Flip) where
  minus : OppositeLabels T.labels T.labels
  map : TransportMap (T.transport false) (T.transport false).op (minus.termMap True)
  inversePower {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm T.labels True s) {n} (hn : AllowedPole false n) :
    map.map (T.inversePower false x n hn) = T.inversePower false (minus.closedTerm x) n hn
  ff {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x y : ClosedTerm T.labels True s) :
    Bijective (map.map (x := x) (y := y))
  const {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y) :
    HEq (map.mapArrow (T.integral.arrow _ _ (I.const u))).unop (T.integral.arrow _ _ (I.const (f.map u)))

structure IntegralMap (U : TwistedTheory B) (T : TwistedTheory A) where
  label : LabelMap U.labels T.labels
  map : TransportMap (U.transport false) (T.transport false) (label.relabel True)
  keeps : PreservesPower map

def IntegralMap.Over (p : IntegralMap U T) (v : TheoryMap B A) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm U.labels True s),
    T.forgetfulLabels.closedTerm (p.label.apply x) = v.label.apply (U.forgetfulLabels.closedTerm x)

variable {v : TheoryMap B A}

structure IntegralRetraction (T : TwistedTheory A) (U : TwistedTheory B) (t : WeightGrading v) where
  down : Bool → IntegralMap U T
  agree {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x y : RegularTangle s)
      (u : U.integral.homology (ClosedTerm.of U.labels x) (ClosedTerm.of U.labels y)) :
    (down true).map.mapArrow (U.integral.arrow _ _ u) =
      (down false).map.mapArrow (U.integral.arrow _ _ u)
  up : LabelMap T.labels U.labels
  cancel {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : Bool) (x : T.labels s) :
    (down b).label.send (up.send x) = x
  join : TransportMap (T.transport false) (U.transport false) (up.relabel True)
  keeps : PreservesPower join
  sectioned {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : Bool) (u : Arrow T.integral s) :
    (down b).map.mapArrow (join.mapArrow u) = u
  «over» : (down true).Over v
  weightProjection : WeightProjection t
  off : IntegralMap U U
  overProjection : off.Over weightProjection.toTheoryMap
  factor {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm U.labels True s) :
    (down false).label.apply x = (down true).label.apply (off.label.apply x)

def TwistModel.Monochrome (L : TwistModel A) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s),
    ∃ a, (L.integral.category (.weightZero s ⟨x⟩)).Isomorphic
      (L.value (ClosedTerm.weightZero L.labels x)) (CategoryTheory.BigradedDG.Curved.Potential.bare
          (L.zero_of_noPorts _ rfl) a)

end

end OAI.Geometry.Skein.WeightedTangle
