import OAI.Geometry.ExoticSphere.Sweep.PerfectClosure
import OAI.Geometry.ExoticSphere.Sweep.StackFunctor
import OAI.Geometry.Skein.WeightedTangle.CentralPotential

/-!
Extend dualizability from generators to all stacks and lift the cups and caps before localization.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section

variable {S : Morita.BundledCategory}

private lemma fixLeft (P : S.tensorProduct S ⥤ₕ S) (x : S) :
    ∃ T : Morita.QuasiFunctor S.underlying S.underlying (fun y => P.obj
        ((S.underlying.rightFactor S.underlying x).obj y)),
      ∀ {y z} (f : S.cohomology y z), T.mapCohomology f = P.underlying.mapCohomology₂
        (S.one x) f := by
  refine ⟨(Morita.toQuasiFunctor (S.underlying.rightFactor S.underlying x)).compose P.underlying,
      fun {y z} f => ?_⟩
  refine ((Morita.toQuasiFunctor (S.underlying.rightFactor S.underlying x)).compose_h P.underlying
      f).trans ?_
  rw [Morita.toQuasiFunctor_cohomology, Morita.QuasiFunctor.mapCohomology₂]
  refine congrArg P.underlying.mapCohomology ?_
  obtain ⟨_, _, rfl⟩ := (S.homComplex y z).surj f
  rfl

end

variable (A : OrdinaryTheory) {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]
variable {x y z w : Stack.Term A.labels U}

namespace GeneratorDuality

abbrev stripCategory (A : OrdinaryTheory) (U : Manifold.Collars.OrientedManifold 2) :=
  A.interpretation.category (vacuumStrip U)

abbrev evaluate (x : Stack.Term A.labels U) := A.interpretation.eval x

abbrev unitObject (A : OrdinaryTheory) (U : Manifold.Collars.OrientedManifold 2) :=
  evaluate A (U := U) vacuumTerm

omit [Nonempty U.X] in
lemma dense (i : stripCategory A U) : ∃ x, (stripCategory A U).Isomorphic i (evaluate A x) := by
  obtain ⟨y, e⟩ := A.labelSurjective (vacuumStrip U) i
  exact ⟨_, e⟩

abbrev tensorDiagram (A : OrdinaryTheory) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X] :=
  tensorSlot (windows U .half) A.labels

def tensorRealization (x y : Stack.Term A.labels U) :
    Realization (singleton x ◆ singleton y) ((tensorDiagram A U).binaryFunctor x y) :=
  let s := (singletonRealization x).stack (singletonRealization y) .half
  ⟨s.layout, s.equation.trans (tensorSlot_plug (windows U .half)
        (both (X := fun _ => Stack.Term A.labels U) x y)).symm⟩

abbrev tensorComparison (A : OrdinaryTheory) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X] :=
  A.binary (tensorDiagram A U)

abbrev tensorOp (A : OrdinaryTheory) (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :=
  (tensorComparison A U).op

abbrev tensorObject (x y : Stack.Term A.labels U) := (tensorOp A U).obj (evaluate A x, evaluate A y)

abbrev app (x y : Stack.Term A.labels U) := (tensorComparison A U).app x y

lemma whiskerLeftOn (x : Stack.Term A.labels U) (f : A.interpretation.homology y z) :
    coordinate A.transport (tensorRealization A x y) (tensorRealization A x z)
      (whiskerLeft (singleton x) (ofCoordinate A.transport (singletonRealization y)
            (singletonRealization z) f)) =
    (app A x z).val ⋄ (tensorOp A U).underlying.mapCohomology₂ (A.interpretation.one x) f ⋄
      (app A x y).inv := by
  apply A.interpretation.arrow_injective
  rw [← realizeHom_eq]
  change realizeHom ((singletonRealization x).layout.stack (singletonRealization y).layout .half)
    ((singletonRealization x).layout.stack (singletonRealization z).layout .half) _ = _
  have hi : (tensorDiagram A U).high x = (windows U .half).right x := insert_true ..
  rw [realizeHom_whiskerLeft, realizeHom_ofCoordinate, (singletonRealization x).equation, ← hi]
  exact (tensorComparison A U).high x f

def cupMap (x y : Stack.Term A.labels U) :
    Morita.CohomologyMap (homComplex A.transport nil (singleton x ◆ singleton y))
      ((stripCategory A U).homComplex (unitObject A U) (tensorObject A x y)) :=
  (Morita.CohomologyMap.atLeft ((stripCategory A U).underlying.compPair ..)
      (app A x y).inv_degree).comp
    (coordinate A.transport vacuumRealization (tensorRealization A x y))

lemma cupMap_bij (x y : Stack.Term A.labels U) : Bijective (cupMap A x y) :=
  ((app A x y).symm.post_bijective (unitObject A U)).comp
    (coordinate_bij A.transport vacuumRealization (tensorRealization A x y))

lemma cupMap_def (u : Cup A.transport (singleton x) (singleton y)) :
    cupMap A x y u = (app A x y).inv ⋄ coordinate A.transport vacuumRealization
      (tensorRealization A x y) u := rfl

lemma cupMap_postCup (u : Cup A.transport (singleton x) (singleton y))
    (f : A.interpretation.homology y z) :
    cupMap A x z (postCup u (ofCoordinate A.transport (singletonRealization y)
          (singletonRealization z) f)) =
      (tensorOp A U).underlying.mapCohomology₂ (A.interpretation.one x) f ⋄ cupMap A x y u := by
  rw [cupMap_def, cupMap_def, postCup, coordinate_comp _ (tensorRealization A x y), whiskerLeftOn,
    Morita.cohomComp_assoc, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc, (app A x z).inverse_laws.2, Morita.id_cohomComp]

def capMap (x y : Stack.Term A.labels U) :
    Morita.CohomologyMap ((stripCategory A U).homComplex (tensorObject A x y) (unitObject A U))
      (homComplex A.transport (singleton x ◆ singleton y) nil) :=
  (ofCoordinate A.transport (tensorRealization A x y) vacuumRealization).comp
    (Morita.CohomologyMap.atRight ((stripCategory A U).underlying.compPair ..)
        (app A x y).inv_degree)

lemma capMap_bij (x y : Stack.Term A.labels U) : Bijective (capMap A x y) :=
  (ofCoordinate_bij A.transport (tensorRealization A x y) vacuumRealization).comp
    ((app A x y).symm.pre_bijective (unitObject A U))

lemma coordinate_capMap (v : (stripCategory A U).cohomology (tensorObject A x y) (unitObject A U)) :
    coordinate A.transport (tensorRealization A x y) vacuumRealization (capMap A x y v) =
      v ⋄ (app A x y).inv :=
  coordinate_ofCoordinate ..

lemma capMap_pre (v : (stripCategory A U).cohomology (tensorObject A x z) (unitObject A U))
    (f : A.interpretation.homology y z) :
    capMap A x y (v ⋄ (tensorOp A U).underlying.mapCohomology₂ (A.interpretation.one x) f) =
      capMap A x z v ⋇ whiskerLeft (singleton x) (ofCoordinate A.transport (singletonRealization y)
          (singletonRealization z) f) := by
  apply (coordinate_bij A.transport (tensorRealization A x y) vacuumRealization).1
  rw [coordinate_capMap, coordinate_comp _ (tensorRealization A x z), coordinate_capMap,
      whiskerLeftOn,
    Morita.cohomComp_assoc, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (app A x z).inv, (app A x z).inverse_laws.2, Morita.id_cohomComp]

def kernel (A : OrdinaryTheory) (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    Morita.Bimodule (stripCategory A U).underlying (stripCategory A U).op.underlying :=
  splitKernel (tensorOp A U).underlying (unitObject A U)

def kernelCup (x y : Stack.Term A.labels U) :
    Morita.CohomologyMap (homComplex A.transport nil (singleton x ◆ singleton y))
      ((kernel A U).c (evaluate A x) (evaluate A y)) :=
  (splitHom (tensorOp A U).underlying _ _ _).comp (cupMap A x y)

lemma kernelCup_bij (x y : Stack.Term A.labels U) : Bijective (kernelCup A x y) :=
  (splitHom_bijective (tensorOp A U).underlying (unitObject A U) (evaluate A x) (evaluate A y)).comp
    (cupMap_bij A x y)

lemma kernelCup_def (u : Cup A.transport (singleton x) (singleton y)) :
    kernelCup A x y u =
      splitHom (tensorOp A U).underlying (unitObject A U) (evaluate A x) (evaluate A y)
        (cupMap A x y u) :=
  rfl

lemma kernelCup_postCup {u : Cup A.transport (singleton x) (singleton y)}
    (g : Morita.Homogeneous 0 u) (f : A.interpretation.homology y z) :
    kernelCup A x z (postCup u (ofCoordinate A.transport (singletonRealization y)
          (singletonRealization z) f)) =
      kernelCup A x y u ◁ Morita.opposite _ f := by
  rw [kernelCup_def, cupMap_postCup]
  exact splitHom_right (tensorOp A U).underlying ((cupMap A x y).map_degree g) f

lemma kernelCupTest {u : Cup A.transport (singleton x) (singleton y)} (g : Morita.Homogeneous 0 u)
    (z : Stack.Term A.labels U) :
    Bijective (postCup u (c := singleton z)) ↔
    Bijective (fun f : (stripCategory A U).op.cohomology (evaluate A z)
        (evaluate A y) => kernelCup A x y u ◁ f) := by
  rw [← Bijective.of_comp_iff _ (ofCoordinate_bij A.transport (singletonRealization y)
        (singletonRealization z)),
    ← Bijective.of_comp_iff' (kernelCup_bij A x z)]
  rw [comp_def, comp_def, funext (kernelCup_postCup A g)]
  rfl

lemma kernelTest (x : Stack.Term A.labels U) :
    (kernel A U).Represented (evaluate A x) ↔
      ∃ y, ∃ u : Cup A.transport (singleton x) (singleton y),
        Morita.Homogeneous 0 u ∧ ∀ z, Bijective (postCup u (c := singleton z)) := by
  have d (i : (stripCategory A U).op) :
      ∃ y, (stripCategory A U).op.Isomorphic i (evaluate A y) := by
    obtain ⟨y, e⟩ := dense A i
    exact ⟨y, iso_op e⟩
  rw [represented_of_generators _ d]
  constructor
  · rintro ⟨y, t, g, h⟩
    obtain ⟨u, rfl⟩ := (kernelCup_bij A x y).2 t
    have gu := (kernelCup A x y).reflects_degree (kernelCup_bij A x y).1 g
    exact ⟨y, u, gu, fun z => (kernelCupTest A gu z).mpr (h z)⟩
  · rintro ⟨y, u, g, h⟩
    exact ⟨y, _, (kernelCup A x y).map_degree g, fun z => (kernelCupTest A g z).mp (h z)⟩

def uncurry {u : Cup A.transport (singleton x) (singleton y)} (g : Morita.Homogeneous 0 u)
    (z : Stack.Term A.labels U) :
    (stripCategory A U).cohomology (tensorObject A y z) (unitObject A U) →ₗ[ℂ]
      A.interpretation.homology z x :=
  ((coordinate A.transport (singletonRealization z) (singletonRealization x)).comp
    ((leftZigzagMap g).comp (capMap A y z))).toLinearMap

lemma uncurry_eq {u : Cup A.transport (singleton x) (singleton y)} (g : Morita.Homogeneous 0 u)
    (v : (stripCategory A U).cohomology (tensorObject A y z) (unitObject A U)) :
    uncurry A g z v =
      coordinate A.transport (singletonRealization z) (singletonRealization x)
        (leftZigzag u (capMap A y z v)) := rfl

lemma uncurry_test {u : Cup A.transport (singleton x) (singleton y)} (g : Morita.Homogeneous 0 u)
    (z : Stack.Term A.labels U) :
    Bijective (leftZigzag u (c := singleton z)) ↔ Bijective (uncurry A g z) := by
  rw [← Bijective.of_comp_iff _ (capMap_bij A y z),
    ← Bijective.of_comp_iff' (coordinate_bij A.transport (singletonRealization z) (singletonRealization x))]
  rfl

lemma uncurry_nat {u : Cup A.transport (singleton x) (singleton y)} (g : Morita.Homogeneous 0 u)
    (f : A.interpretation.homology z w) (v : (stripCategory A U).cohomology (tensorObject A y w)
        (unitObject A U)) :
    uncurry A g z (v ⋄ (tensorOp A U).underlying.mapCohomology₂ (A.interpretation.one y) f) =
      uncurry A g w v ⋄ f := by
  rw [uncurry_eq, capMap_pre, leftZigzag_left g, coordinate_comp _ (singletonRealization w),
      coordinate_ofCoordinate, uncurry_eq]

end GeneratorDuality

def Dualizable {X : Labels} {C : Skein.WeightedTangle.Interpretation X} {W : FunctorialAction C} (D : Transport W True)
    (x : Stack.Term X U) : Prop :=
  ∃ y, Nonempty (Duality D (singleton x) (singleton y))

def AllDualizable {X : Labels} {C : Skein.WeightedTangle.Interpretation X} {W : FunctorialAction C}
    (D : Transport W True)
    (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] : Prop :=
  ∀ x : Stack.Term X U, Dualizable D x

open GeneratorDuality

/-- Generators suffice. -/
theorem dualizable_of_generators {I : Type*} (g : I → Stack.Term A.labels U)
    (gen : (A.interpretation.category (vacuumStrip U)).Generates (fun i => A.interpretation.eval
          (g i)))
    (h : ∀ i, Dualizable A.transport (g i)) : AllDualizable A.transport U := by
  intro x
  have step : (kernel A U).Represented (evaluate A x) := by
    refine represented_op_of_generated (A.complete (vacuumStrip U)) (gen.builtFrom _) _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨y, ⟨k⟩⟩ := h i
    exact (kernelTest A (g i)).mpr ⟨y, k.coev, k.coev_graded, fun z => k.postCup_bijective
        (singleton z)⟩
  obtain ⟨y, u, d, s⟩ := (kernelTest A x).mp step
  refine ⟨y, Duality.from_universal d (s y).1 ((uncurry_test A d x).mpr ?_)⟩
  obtain ⟨T, m⟩ := fixLeft (tensorOp A U) (evaluate A y)
  refine bijective_of_generators (S := stripCategory A U) (T := stripCategory A U) ⟨_, T⟩
    (unitObject A U) (evaluate A x)
    (evaluate A) g (A.complete _) gen (dense A) (uncurry A d) ?_ ?_ x
  · intro i j f v
    change uncurry A d i (v ⋄ T.mapCohomology f) = _
    rw [m]
    exact uncurry_nat A d f v
  · intro i
    obtain ⟨z, ⟨k⟩⟩ := h i
    exact (uncurry_test A d (g i)).mp (k.leftZigzag_bijective_of_postCup (s z))

end Sweep.Stack

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]
variable {C : Skein.WeightedTangle.Interpretation X} {W : FunctorialAction C} (D : Transport W True)
variable {a b c d : Word X U} {x y z : Stack.Term X U}

section Rack
variable {I : Type} [Finite I] {Y : Labels}
omit [Nonempty U.X]

lemma label_disjointWindows (k : LabelMap X Y) (R : StackWindows U I) :
    k.apply (R.term X True) = R.term Y True :=
  k.ofAdmissibleOp R.motion.toAdmissibleOp (fun _ => R.motion.disjointWeights)

lemma label_right (k : LabelMap X Y) (H : VacuumStripPair U) (x : Stack.Term X U) :
    k.apply (H.right x) = H.right (k.apply x) := by
  let w : Bool → Stack.Term X U := fun _ => x
  rw [← show (tensorSlot H X).partialSubstitution w true = H.right x from insert_true H w,
      k.partialSubstitution,
    tensorSlot, label_disjointWindows]
  exact insert_true H (fun i => k.apply (w i))

end Rack

namespace WeightForgetting
variable {A B : OrdinaryTheory}

abbrev forgetWeight (R : TheoryMap B A) (x : Stack.Term B.labels U) : Stack.Term A.labels U :=
  R.label.apply x

def stackMap (R : TheoryMap B A) (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    StackMap U B.transport A.transport where
  mapTerm := WeightForgetting.forgetWeight R
  onHom := R.transportMap.map
  mapStroke := R.transportMap.toInterpretationMap.mapArrow
  line _ := rfl
  comp := R.transportMap.map_mul
  stripPath a b h := by
    have e : (R.label.relabel True).closedPath a = b :=
      TermPath.ext (funext h)
    exact (R.transportMap.mapArrow_transportId a).trans (congrArg A.transport.transportId e)
  draw H x u := (R.transportMap.action (H.right x) u).trans
    (congrArg (fun s => A.action.applyContext s (R.transportMap.mapArrow u)) (label_right R.label H x))
  disjointWindows R' x := (R.label.plug _ x).trans (by rw [label_disjointWindows])

variable {R : TheoryMap B A} (T : WeightGrading R)
variable {x y : Stack.Term B.labels U}

omit [Nonempty U.X] in
lemma pair_weight (H : VacuumStripPair U) {m n} (hx : T.weight m x) (hy : T.weight n y) :
    T.weight (m+n) (H.pair x y) := by
  let w : Bool → Stack.Term B.labels U := both x y
  let f : Bool → ℤ := both m n
  have h := T.plug (binaryWindows H).motion f (x := w)
    (fun | false => hx | true => hy)
  change T.weight _ ((tensorSlot H B.labels).plug w) at h
  rw [tensorSlot_plug, Fintype.sum_bool, add_comm] at h
  exact h

lemma lift {m} (hx : T.weight m x) (hy : T.weight (-m) y)
    (h : Duality A.transport (singleton (WeightForgetting.forgetWeight R x))
        (singleton (WeightForgetting.forgetWeight R y))) :
    Nonempty (Duality B.transport (singleton x) (singleton y)) := by
  let P := stackMap R U
  have bij {n} {x y : Stack.Term B.labels U} (hx : T.weight n x) (hy : T.weight n y) :
      Bijective (P.onHom (x := x) (y := y)) :=
    T.lift_hom hx hy le_rfl
  have d : T.weight 0 (vacuumTerm (U := U)) := T.weight_tangle (emptyRegularTangle U.cylinder)
  have e := pair_weight T (windows U .half) hx hy
  have f := pair_weight T (windows U .half) hy hx
  rw [add_neg_cancel] at e
  rw [neg_add_cancel] at f
  exact P.lift (P.singletonMapsWord x) (P.singletonMapsWord y)
    (P.bij _ _ vacuumRealization ((singletonRealization x).stack (singletonRealization y) .half) (bij d e))
    (P.bij _ _ ((singletonRealization y).stack (singletonRealization x) .half) vacuumRealization (bij f d))
    (P.bij _ _ (singletonRealization x) (singletonRealization x) (bij hx hx))
    (P.bij _ _ (singletonRealization y) (singletonRealization y) (bij hy hy)) h

include T in

lemma allDualizable (h : AllDualizable A.transport U) : AllDualizable B.transport U := by
  apply dualizable_of_generators B
    (fun x : {x : Stack.Term B.labels U // ∃ m, T.weight m x} => x.val)
    (T.gen (vacuumStrip U))
  rintro ⟨x, m, e⟩
  obtain ⟨v, ⟨j⟩⟩ := h (WeightForgetting.forgetWeight R x)
  obtain ⟨y, f, ⟨g⟩⟩ := T.lift v (-m)
  obtain ⟨k⟩ :=
    j.changeSpectator (singletonRealization v) (singletonRealization
        (WeightForgetting.forgetWeight R y)) g
  exact ⟨y, lift T e f k⟩

end WeightForgetting
end Sweep.Stack

end

end OAI.Geometry.ExoticSphere

/-!
## Integral duals

Lift cup and cap of an ordinary dual separately.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]

section
variable {X Y : Labels}

section
omit [Nonempty U.X]

lemma forgetWeights_disjointWindows {I : Type} [Finite I] (k : ForgetfulLabels X Y)
    (R : StackWindows U I) :
    k.term (R.term X True) = R.term Y True :=
  Term.ext
    (show ProfileMap.forgetWeights.profile R.sample.coloredOp.profile =
        R.sample.coloredOp.profile from by
      rw [R.draft_w, ProfileMap.zero])
    (image_empty _) (fun _ => rfl)

lemma forgetWeights_right (k : ForgetfulLabels X Y) (H : VacuumStripPair U) (x : Stack.Term X U) :
    k.term (H.right x) = H.right (k.closedTerm x) := by
  let w : Bool → Stack.Term X U := fun _ => x
  rw [← show (tensorSlot H X).partialSubstitution w true = H.right x from insert_true H w,
    ForgetfulLabels.partialSubstitution, tensorSlot, forgetWeights_disjointWindows]
  exact insert_true H (fun i => k.closedTerm (w i))

def leftTensorContext (H : VacuumStripPair U) (x : Stack.Term X U) : TensorContext X U.cylinder :=
  ⟨(binaryWindows H).motion, (binaryWindows H).draft_w, x⟩

lemma leftTensorContext_key (H : VacuumStripPair U) (x : Stack.Term X U) :
    (leftTensorContext H x).partialContext = H.right x := by
  change (tensorSlot H X).high x = _
  rw [Term.high, insert_true]

lemma leftTensorContext_read (H : VacuumStripPair U) (x y : Stack.Term X U) :
    (leftTensorContext H x).tensor y = H.pair x y := by
  rw [TensorContext.tensor, leftTensorContext_key, WindowPair.fill_right]

end

abbrev leftTensor (x : Stack.Term X U) := leftTensorContext (windows U .half) x

abbrev rightTensor (x : Stack.Term X U) := leftTensorContext (windows U .half).commutesUpTo x

def leftTensorRealization (x y : Stack.Term X U) :
    Realization (singleton x ◆ singleton y) ((leftTensor x).tensor y) :=
  let s := (singletonRealization x).stack (singletonRealization y) .half
  ⟨s.layout, s.equation.trans (leftTensorContext_read (windows U .half) x y).symm⟩

def rightTensorRealization (x y : Stack.Term X U) :
    Realization (singleton y ◆ singleton x) ((rightTensor x).tensor y) :=
  let s := (singletonRealization y).stack (singletonRealization x) .half
  ⟨s.layout, s.equation.trans ((leftTensorContext_read (windows U .half).commutesUpTo x y).trans
        (WindowPair.pair_commutesUpTo ..)).symm⟩

end

namespace IntegralDuality
variable {A : OrdinaryTheory} (T : TwistedTheory A)

abbrev reduceTerm (x : Stack.Term T.labels U) : Stack.Term A.labels U := T.forgetAtEmpty x

def stackMap (T : TwistedTheory A) (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    StackMap U (T.transport false) A.transport where
  mapTerm := reduceTerm T
  onHom := T.reduceHom
  mapStroke := T.reduction.mapArrow
  line _ := rfl
  comp := T.reduceHom_mul
  stripPath a b h := by
    have e : T.forgetfulLabels.termMap.closedPath a = b := TermPath.ext (funext h)
    exact (T.reductionMap.mapArrow_transportId a).trans (congrArg A.transport.transportId e)
  draw H x u := (T.reductionMap.action (H.right x) u).trans
    (congrArg (fun s => A.action.applyContext s (T.reduction.mapArrow u)) (forgetWeights_right T.forgetfulLabels H x))
  disjointWindows R x := (ForgetfulLabels.plug T.forgetfulLabels _ x).trans (by rw [forgetWeights_disjointWindows])

lemma reflectsIsos : (stackMap T U).ReflectsIsos :=
  fun f g i => T.liftingAxioms.reflectsIsos f g i

variable {x y z : Stack.Term T.labels U}

omit [Nonempty U.X] in
lemma reduce_whisker (H : VacuumStripPair U) (x : Stack.Term T.labels U) (f : T.underlyingHom y z) :
    A.interpretation.arrow _ _ (T.tensorHom (leftTensorContext H x) f) =
      A.action.applyContext (H.right (reduceTerm T x)) (A.interpretation.arrow _ _ f) := by
  rw [TwistSystem.tensorHom_eq, leftTensorContext_key, forgetWeights_right]

lemma interval (x : Stack.Term T.labels U) :
    (stackMap T U).MapsWord (singleton x) (singleton (reduceTerm T x)) :=
  (stackMap T U).singletonMapsWord x

def reducedLeftTensor (x y : Stack.Term T.labels U) :
    Realization (singleton (reduceTerm T x) ◆ singleton (reduceTerm T y))
      (reduceTerm T ((leftTensor x).tensor y)) :=
  ((IntegralDuality.interval T x).mul (IntegralDuality.interval T y)).realization
    (leftTensorRealization x y)

def reducedRightTensor (x y : Stack.Term T.labels U) :
    Realization (singleton (reduceTerm T y) ◆ singleton (reduceTerm T x))
      (reduceTerm T ((rightTensor x).tensor y)) :=
  ((IntegralDuality.interval T y).mul (IntegralDuality.interval T x)).realization
    (rightTensorRealization x y)

def reducedVacuumRealization :
    Realization nil (reduceTerm T (U := U) vacuumTerm) :=
  (stackMap T U).nilMapsWord.realization vacuumRealization

def reducedHom (f : T.underlyingHom y z) :
    Stack.Hom A.transport (singleton (reduceTerm T y)) (singleton (reduceTerm T z)) :=
  ofCoordinate A.transport (singletonRealization (reduceTerm T y))
    (singletonRealization (reduceTerm T z)) f

lemma reducedHom_bij (y z : Stack.Term T.labels U) : Bijective (reducedHom T (y := y) (z := z)) :=
  ofCoordinate_bij A.transport (singletonRealization (reduceTerm T y))
    (singletonRealization (reduceTerm T z))

lemma reducedHom_graded {f : T.underlyingHom y z} (g : Morita.Homogeneous 0 f) :
    Morita.Homogeneous 0 (reducedHom T f) :=
  (ofCoordinate A.transport (singletonRealization (reduceTerm T y))
      (singletonRealization (reduceTerm T z))).map_degree g

lemma isInvertible (e : A.interpretation.iso (reduceTerm T y) (reduceTerm T z)) :
    IsInvertible (reducedHom T (y := y) (z := z) e.val) := by
  rw [isInvertible_coordinate (singletonRealization (reduceTerm T y))
      (singletonRealization (reduceTerm T z)), reducedHom, coordinate_ofCoordinate]
  exact ⟨e.inv, e.inverse_laws⟩

lemma leftTensor_whiskerLeft (x : Stack.Term T.labels U) (f : T.underlyingHom y z) :
    coordinate A.transport (reducedLeftTensor T x y) (reducedLeftTensor T x z)
      (whiskerLeft (singleton (reduceTerm T x)) (reducedHom T f)) = T.tensorHom
        (leftTensor x) f := by
  apply A.interpretation.arrow_injective
  rw [← realizeHom_eq]
  change realizeHom
    ((singletonRealization (reduceTerm T x)).layout.stack (singletonRealization (reduceTerm T y)).layout .half)
    ((singletonRealization (reduceTerm T x)).layout.stack (singletonRealization (reduceTerm T z)).layout .half) _ = _
  rw [realizeHom_whiskerLeft, reducedHom, realizeHom_ofCoordinate,
      (singletonRealization (reduceTerm T x)).equation]
  exact (reduce_whisker T (windows U .half) x f).symm

lemma rightTensor_whiskerRight (x : Stack.Term T.labels U) (f : T.underlyingHom y z) :
    coordinate A.transport (reducedRightTensor T x y) (reducedRightTensor T x z)
      (whiskerRight (singleton (reduceTerm T x)) (reducedHom T f)) =
        T.tensorHom (rightTensor x) f := by
  apply A.interpretation.arrow_injective
  rw [← realizeHom_eq]
  change realizeHom
    ((singletonRealization (reduceTerm T y)).layout.stack (singletonRealization (reduceTerm T x)).layout .half)
    ((singletonRealization (reduceTerm T z)).layout.stack (singletonRealization (reduceTerm T x)).layout .half) _ = _
  rw [realizeHom_whiskerRight, reducedHom, realizeHom_ofCoordinate,
      (singletonRealization (reduceTerm T x)).equation]
  exact (reduce_whisker T (windows U .half).commutesUpTo x f).symm

variable (h : Duality A.transport (singleton (reduceTerm T x)) (singleton (reduceTerm T y)))

def reducedCup : T.underlyingHom vacuumTerm ((leftTensor x).tensor y) :=
  coordinate A.transport (reducedVacuumRealization T) (reducedLeftTensor T x y) h.coev

def reducedCap : T.underlyingHom ((rightTensor x).tensor y) vacuumTerm :=
  coordinate A.transport (reducedRightTensor T x y) (reducedVacuumRealization T) h.ev

lemma leftTensor_postCup (f : T.underlyingHom y z) :
    coordinate A.transport (reducedVacuumRealization T) (reducedLeftTensor T x z)
      (postCup h.coev (reducedHom T f)) =
      T.tensorHom (leftTensor x) f ⋄ reducedCup T h := by
  rw [postCup, coordinate_comp _ (reducedLeftTensor T x y), leftTensor_whiskerLeft]; rfl

lemma rightTensor_preCap (f : T.underlyingHom z y) :
    coordinate A.transport (reducedRightTensor T x z) (reducedVacuumRealization T)
      (preCap h.ev (reducedHom T f)) =
      reducedCap T h ⋄ T.tensorHom (rightTensor x) f := by
  rw [preCap, coordinate_comp _ (reducedRightTensor T x y), rightTensor_whiskerRight]; rfl

lemma reducedCup_bij :
    Bijective (fun f : T.underlyingHom y y => T.tensorHom (leftTensor x) f ⋄ reducedCup T h) := by
  rw [← funext (leftTensor_postCup T h (z := y))]
  exact (coordinate_bij A.transport (reducedVacuumRealization T) (reducedLeftTensor T x y)).comp
    ((h.postCup_bijective _).comp (reducedHom_bij T y y))

lemma reducedCap_bij :
    Bijective (fun f : T.underlyingHom y y => reducedCap T h ⋄ T.tensorHom (rightTensor x) f) := by
  rw [← funext (rightTensor_preCap T h (z := y))]
  exact (coordinate_bij A.transport (reducedRightTensor T x y) (reducedVacuumRealization T)).comp
    ((h.preCap_bijective _).comp (reducedHom_bij T y y))

lemma reduce_coordinate {a a' b b'} (p : (stackMap T U).MapsWord a a')
    (q : (stackMap T U).MapsWord b b')
    (s : Realization a x) (t : Realization b y) (f : T.integral.homology x y) :
    coordinate A.transport (x := reduceTerm T x) (y := reduceTerm T y) (p.realization s)
      (q.realization t)
      ((stackMap T U).mapHom p q (ofCoordinate (T.transport false) s t f)) = T.reduceHom f := by
  exact ((stackMap T U).cast_coordinate p q s t (ofCoordinate (T.transport false) s t f)).trans
    (congrArg ((stackMap T U).onHom) (coordinate_ofCoordinate _ _ _ _))

lemma reduced_coevaluation (f : T.integral.homology vacuumTerm ((leftTensor x).tensor z)) :
    coordinate A.transport (reducedVacuumRealization T) (reducedLeftTensor T x z)
      ((stackMap T U).mapCup (IntegralDuality.interval T x) (IntegralDuality.interval T z)
        (ofCoordinate (T.transport false) vacuumRealization (leftTensorRealization x z) f)) = T.reduceHom f := by
  exact reduce_coordinate T (stackMap T U).nilMapsWord ((IntegralDuality.interval T x).mul
      (IntegralDuality.interval T z))
    vacuumRealization (leftTensorRealization x z) f

lemma reduced_evaluation (f : T.integral.homology ((rightTensor x).tensor z) vacuumTerm) :
    coordinate A.transport (reducedRightTensor T x z) (reducedVacuumRealization T)
      ((stackMap T U).mapCap (IntegralDuality.interval T x) (IntegralDuality.interval T z)
        (ofCoordinate (T.transport false) (rightTensorRealization x z) vacuumRealization f)) = T.reduceHom f := by
  exact reduce_coordinate T ((IntegralDuality.interval T z).mul (IntegralDuality.interval T x))
    (stackMap T U).nilMapsWord
    (rightTensorRealization x z) vacuumRealization f

include h in
lemma liftDuality (g : TensorLifting T.toTwistSystem) :
    Dualizable (T.transport false) x := by
  obtain ⟨b, e, u, gu, eu⟩ := g.fromSource (leftTensor x) y vacuumTerm (reducedCup T h)
    ((coordinate A.transport (reducedVacuumRealization T) (reducedLeftTensor T x y)).map_degree h.coev_graded) (reducedCup_bij T h)
  obtain ⟨c, j, v, gv, ev⟩ := g.toTarget (rightTensor x) y vacuumTerm (reducedCap T h)
    ((coordinate A.transport (reducedRightTensor T x y) (reducedVacuumRealization T)).map_degree h.ev_graded) (reducedCap_bij T h)
  refine ⟨b, (stackMap T U).liftsDuality (reflectsIsos T) (IntegralDuality.interval T x)
      (IntegralDuality.interval T b) (IntegralDuality.interval T c) h
    ((ofCoordinate (T.transport false) vacuumRealization (leftTensorRealization x b)).map_degree gu)
    ((ofCoordinate (T.transport false) (rightTensorRealization x c) vacuumRealization).map_degree gv)
    (isInvertible T e) (reducedHom_graded T j.degree) (isInvertible T j) ?_ ?_⟩
  · exact (coordinate_bij A.transport (reducedVacuumRealization T) (reducedLeftTensor T x b)).1
      ((reduced_coevaluation T u).trans (eu.trans (leftTensor_postCup T h e.val).symm))
  · exact (coordinate_bij A.transport (reducedRightTensor T x c) (reducedVacuumRealization T)).1
      ((reduced_evaluation T v).trans (ev.trans (rightTensor_preCap T h j.val).symm))

lemma allDualizable (g : TensorLifting T.toTwistSystem) (k : AllDualizable A.transport U) :
    AllDualizable (T.transport false) U := by
  intro x
  obtain ⟨z, ⟨h⟩⟩ := k (reduceTerm T x)
  obtain ⟨y, ⟨e⟩⟩ := g.essentiallySurjective (A.interpretation.eval z)
  obtain ⟨j⟩ := h.changeSpectator (singletonRealization z) (singletonRealization (reduceTerm T y)) e
  exact liftDuality T j g

lemma reduced_like (h : Duality (T.transport false) (singleton x) (singleton y))
    (z : Stack.Term A.labels U)
    (k : Duality A.transport (singleton (reduceTerm T x)) (singleton z)) :
    Nonempty (A.interpretation.iso (reduceTerm T y) z) := by
  obtain ⟨j⟩ :=
    (stackMap T U).duality (IntegralDuality.interval T x) (IntegralDuality.interval T y) h
  exact j.dual_iso k (singletonRealization _) (singletonRealization _)

end IntegralDuality
end Sweep.Stack

end

end OAI.Geometry.ExoticSphere
