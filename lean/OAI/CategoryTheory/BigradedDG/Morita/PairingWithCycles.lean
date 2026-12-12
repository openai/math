import OAI.Geometry.ExoticSphere.Charge.SlotBalance

/-!
Pairing with a cycle induces a map of bar complexes. Bijectivity on the fibers gives bijectivity on
bar cohomology.
-/

namespace OAI
open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
  OAI.Geometry.ExoticSphere.Charge.ExteriorAction

section

variable {D : Semicategory} {X Y Z : Cochain} {x : Morita.Cohomology X}
  (hx : Morita.Homogeneous 0 x)

private def CategoryTheory.BigradedDG.Morita.pairWithCycle (p : Pairing X Y Z) : Hom Y Z where
  map := p.e hx.representative.val
  preservesDegree := @fun d _ h => zero_add d ▸ p.deg hx.representative.degree h
  comm y := by
    change p.e hx.representative.val _ = Z.d _
    rw [p.diff hx.representative.degree, hx.representative.closed, Algebra.BigradedComplex.sign_zero, one_smul]
    simp

private lemma CategoryTheory.BigradedDG.Morita.pairWithCycle_cohomology (p : Pairing X Y Z) (y) :
    mapH (Morita.pairWithCycle hx p) y = p.H.e x y := by
  obtain ⟨_, _, rfl⟩ := Y.surj y
  conv => rhs; rw [← hx.representative.class_eq]
  rfl

variable {R S : CategoryTheory.BigradedDG.RightModule D}
    (P : R.InitialAction S X) (L : CategoryTheory.BigradedDG.LeftModule D)

private def CategoryTheory.BigradedDG.Morita.pairWithCycleNT : R.Morphism S where
  hom i := Morita.pairWithCycle hx (P.useA i)
  naturality _ _ _ _ := P.natural ..

private lemma CategoryTheory.BigradedDG.Morita.map_word (f : R.Morphism S) {n i j}
    (s : BarWord D n i j) :
    BarWord.map (f.barMap L) s = s := by
  induction s with
  | nil => rw [BarWord.map]; rfl
  | cons x s ih => rw [BarWord.map, ih]; rfl

private lemma CategoryTheory.BigradedDG.Morita.bar_pairWithCycle (y : (R.barData L).bar) :
    ((Morita.pairWithCycleNT hx P).barMap L).onBar y = (P.total L).e hx.representative.val y := by
  induction y using (R.barData L).bar_induction with
  | _zero => simp
  | _add => simp [*]
  | _word n i j s z k =>
    rw [P.total_word L s hx.representative.degree, DoubleComplex.zero_braid, one_smul,
      BarMap.onBar_inc, BarMap.onBar_word, Morita.map_word]
    rfl

private def CategoryTheory.BigradedDG.Morita.BijectivePairing (p : Pairing X Y Z)
    (x : Morita.Cohomology X) :=
  Bijective (p.H.e x)

include hx in
private lemma CategoryTheory.BigradedDG.Morita.pairWithCycle_bijective
    (h : ∀ i, Bijective ((P.useA i).H.e x)) :
    Morita.BijectivePairing (P.total L) x := by
  have g : (Morita.pairWithCycleNT hx P).ObjectwiseQuasi := by
    intro i
    change (Morita.pairWithCycle hx _).QuasiIso
    rw [quasi_iff_total, funext (Morita.pairWithCycle_cohomology hx _)]
    exact h i
  have b := mapH_bijective _ ((Morita.pairWithCycleNT hx P).quasi g L)
  have e (y) : mapH (((Morita.pairWithCycleNT hx P).barMap L).onBar) y = (P.total L).H.e x y := by
    obtain ⟨z, _, rfl⟩ := (R.barData L).bar.surj y
    conv => rhs; rw [← hx.representative.class_eq]
    exact Cochain.cl_congr _ (Morita.bar_pairWithCycle hx P L z)
  unfold Morita.BijectivePairing
  rwa [funext e] at b

end

private lemma CategoryTheory.BigradedDG.Morita.Bimodule.leftAction_high {I J : Type}
    {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    (P : Morita.Bimodule A B) {i i'} (x : A.cohomHom i i') (j) :
    Bijective (P.leftAction (j := j) x) ↔ Morita.BijectivePairing (P.pairLeft i i' j) x := Iff.rfl

lemma CategoryTheory.BigradedDG.Morita.Bimodule.leftAction_comp_bij
    {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
      {C : Morita.IndexedCategory K}
    (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) {i i'} {x : A.cohomHom i i'}
    (hx : Morita.Homogeneous 0 x)
    (h : ∀ j, Bijective (P.leftAction (j := j) x)) (k) :
    Bijective ((P ⊚ Q).leftAction (j := k) x) :=
  (leftAction_high _ x k).mpr (Morita.pairWithCycle_bijective hx (P.underlying.initialAct i i')
      (Q.underlying.left k) h)

variable {A B C D : Morita.DGAlgebra}

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.leftAction_comp_bijective
    (P : Morita.AlgebraBimodule.Marked A B) (Q : Morita.AlgebraBimodule.Marked B C)
    {a : A.cohomHom () ()} (ha : Morita.Homogeneous 0 a)
    (h : Bijective (P.leftAction a)) :
    Bijective ((P.comp Q).leftAction a) :=
  P.bimodule.leftAction_comp_bij Q.bimodule ha (fun | () => h) ()

open OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
  OAI.CategoryTheory.BigradedDG.Morita.PointedZigzag

def CategoryTheory.BigradedDG.Morita.PointedBimodule.opClass (P : Morita.PointedLeftModule A ()) :
    Morita.CohomologyMap (P.bimodule.c () ()) (P.oppositeModule.bimodule.c () ()) :=
  .id _

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.opClass_bijective
    (P : Morita.PointedLeftModule A ()) :
    Bijective P.opClass := bijective_id

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.opClass_leftAction
    (P : Morita.PointedLeftModule A ())
    {a : A.op.cohomHom () ()} {x : P.cohomology} {i j} (ha : Morita.Homogeneous i a)
      (hx : Morita.Homogeneous j x) :
    P.oppositeModule.rightAction (P.opClass x) a = koszulSign i j • P.opClass
      (P.leftAction (resolve A a) x) :=
  Morita.oppositeClass_action ((resolve A).map_degree ha) hx

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.opClass_income₀
    (P : Morita.PointedLeftModule A ())
    {a : A.op.cohomHom () ()} (ha : Morita.Homogeneous 0 a) (x) :
    P.opClass (P.leftAction (resolve A a) x) = P.oppositeModule.rightAction (P.opClass x) a := by
  induction x using Morita.Cohomology.homogeneous_induction with
  | gr hx => rw [P.opClass_leftAction ha hx, zero_koszulSign, one_smul]
  | add =>
    unfold leftAction rightAction at *
    simp [*]

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.opClass_leftAction_bijective
    (P : Morita.PointedLeftModule A ())
    {a : A.op.cohomHom () ()} (ha : Morita.Homogeneous 0 a)
    (b : Bijective (P.leftAction (resolve A a))) :
    Bijective (fun x => P.oppositeModule.rightAction x a) :=
  Morita.bijective_of_conjugate b P.opClass_bijective (P.opClass_income₀ ha)

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.pairClasses_balance
    (P : Morita.AlgebraBimodule.Marked A B) (Q : Morita.AlgebraBimodule.Marked B C) (x b y) :
    P.pairClasses Q (P.rightAction x b) y = P.pairClasses Q x (Q.leftAction b y) :=
      Morita.barPairing_balance ..

section Pull
variable {P : Morita.PointedLeftModule A ()} {n : Morita.PointedRightModule B ()}

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.opClass_forget
    (P : Morita.PointedLeftModule A ()) :
    ∃ f : Morita.PointedEquivalence P.right P.oppositeModule.left, ∀ x,
    f.MapsTo (P.rightVal x) (P.oppositeModule.leftVal (P.opClass x)) := by
  obtain ⟨f, h⟩ := Morita.AlgebraBimodule.equiv_of_left_linear P.right P.oppositeModule.left
    (CochainMap.id _) (CochainMap.quasiIso_id _)
    (fun x y => by rw [Morita.AlgebraBimodule.left_scalar, Morita.AlgebraBimodule.left_scalar]; rfl) (Morita.AlgebraBimodule.mapH_id_apply _ _)
  exact ⟨f, fun x => (h (P.rightVal x)).trans (Morita.AlgebraBimodule.mapH_id_apply _ _)⟩

def CategoryTheory.BigradedDG.Morita.PointedZigzag.crossMap
    (e : Morita.PointedEquivalence P.right n.left) :
    Morita.CohomologyMap (P.bimodule.c () ()) (n.bimodule.c () ()) :=
  e.onCohomology

lemma CategoryTheory.BigradedDG.Morita.PointedZigzag.mapsTo_crossMap
    (e : Morita.PointedEquivalence P.right n.left) (x) :
    e.MapsTo (P.rightVal x) (n.leftVal (e.crossMap x)) :=
  rfl

namespace CategoryTheory.BigradedDG.Morita.RightAdjoint
open scoped OAI.CategoryTheory.BigradedDG.Morita

variable {F : AlgebraMorphism A.op B} (r : RightAdjoint F)

private def tensorGenerator (n : PointedRightModule B ()) :
    CohomologyMap (n.bimodule.c () ()) ((n.comp r.pointedBimodule).bimodule.c () ()) :=
  .atRight (n.bimodule.insertPair r.pointedBimodule.bimodule () () ())
    r.pointedBimodule.point_degree

private lemma tensorGenerator_eq (x) :
    r.tensorGenerator n x = n.pairClasses _ x r.pointedBimodule.distinguishedClass := rfl

private lemma tensorGenerator_bij (n : PointedRightModule B ()) : Bijective (r.tensorGenerator n) :=
  r.enter_bij ..

private lemma tensorGenerator_rightAction (x t) :
    r.tensorGenerator n (n.rightAction x (F.algebraHomologyMap t)) =
      (n.comp r.pointedBimodule).rightAction (r.tensorGenerator n x) t :=
  by
    rw [tensorGenerator_eq, tensorGenerator_eq, pairClasses_balance, ← addTo_rightAction]
    exact congrArg _ (r.generator_turn t)

attribute [local irreducible] tensorGenerator pairClasses MapsTo crossMap rightVal leftVal

private lemma exists_oppositeComparison (f : PointedEquivalence P.oppositeModule
      (n.comp r.pointedBimodule)) :
    ∃ e : PointedEquivalence P.right n.left, ∀ x,
    f.MapsTo (P.opClass x) (r.tensorGenerator n (e.crossMap x)) := by
  obtain ⟨g, hg⟩ := P.opClass_forget
  obtain ⟨k, hk⟩ := r.forgetPt n
  let e := (g.trans f.restrictLeft).trans k
  refine ⟨e, fun x => ?_⟩
  obtain ⟨z, p⟩ := f.total (P.opClass x)
  obtain ⟨y, rfl⟩ := (r.tensorGenerator_bij n).surjective z
  have t : k.MapsTo ((n.comp r.pointedBimodule).leftVal (r.tensorGenerator n y)) (n.leftVal y) := by
    rw [tensorGenerator_eq]; exact hk y
  have q := ((hg x).trans p.left).trans t
  rw [n.leftVal.injective ((e.mapsTo_crossMap x).unique q)]
  exact p

lemma oppositeComparison_graded (f : PointedEquivalence P.oppositeModule
      (n.comp r.pointedBimodule)) :
    ∃ e : PointedEquivalence P.right n.left,
    ∀ t x i j, Homogeneous i t → Homogeneous j x →
      n.rightAction (e.crossMap x) (F.algebraHomologyMap t) =
        koszulSign i j • e.crossMap (P.leftAction (resolve A t) x) := by
  obtain ⟨e, h⟩ := r.exists_oppositeComparison f
  refine ⟨e, fun t x i j ht hx => ?_⟩
  apply (r.tensorGenerator_bij n).injective
  rw [tensorGenerator_rightAction, ← ((h x).rightAction t).map_eq, P.opClass_leftAction ht hx,
    map_smul, map_smul, (h _).map_eq]

end CategoryTheory.BigradedDG.Morita.RightAdjoint
end Pull

lemma CategoryTheory.BigradedDG.Morita.CohomologyMap.factors_through_bijective {X Y Z : Cochain}
    (f : Morita.CohomologyMap X Y) (h : Bijective f)
    (g : Morita.CohomologyMap X Z) : ∃ k : Morita.CohomologyMap Y Z, ∀ x, k (f x) = g x :=
  ⟨g.comp (f.inv h), fun x => by rw [comp_apply, inv_apply]⟩

def CategoryTheory.BigradedDG.Morita.PointedBimodule.pairWithPoint
    (P : Morita.AlgebraBimodule.Marked A B) (Q : Morita.AlgebraBimodule.Marked B C) :
    Morita.CohomologyMap (P.bimodule.c () ()) ((P.comp Q).bimodule.c () ()) :=
  .atRight (P.bimodule.insertPair Q.bimodule ..) Q.point_degree

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.pairWithPoint_eq
    (P : Morita.AlgebraBimodule.Marked A B) (Q : Morita.AlgebraBimodule.Marked B C) (x) :
    P.pairWithPoint Q x = P.pairClasses Q x Q.distinguishedClass := rfl

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.pairWithPoint_leftAction
    (P : Morita.AlgebraBimodule.Marked A B) (Q : Morita.AlgebraBimodule.Marked B C) (a x) :
    P.pairWithPoint Q (P.leftAction a x) = (P.comp Q).leftAction a (P.pairWithPoint Q x) :=
  P.addTo_leftAction Q a x Q.distinguishedClass

section

variable {T : Morita.DGAlgebra}
variable {F : Morita.AlgebraMorphism A B} (d : Morita.RightAdjoint F)
  (Q : Morita.PointedLeftModule A ()) (n : Morita.PointedRightModule C ())

/-- The evaluated path at the right mark (through the output map). -/
def CategoryTheory.BigradedDG.Morita.AlgebraBimodule.RealizesMap
    (k : Morita.CohomologyMap (B.homComplex () ()) (n.bimodule.c () ())) :
    Prop :=
  ∃ f : Morita.PointedEquivalence (d.pointedBimodule.right.comp Q) n.left, ∀ x,
    f.MapsTo (d.pointedBimodule.right.pairClasses Q (d.pointedBimodule.rightVal x)
        Q.distinguishedClass)
      (n.leftVal (k (d.comparisonAtUnit x)))

attribute [local irreducible] MapsTo rightVal leftVal pairWithPoint pairClasses distinguishedClass
  Morita.RightAdjoint.evalComparison crossMap Morita.CohomologyMap.comp rightMap

variable {Q n} {P : Morita.AlgebraBimodule.Marked T A}

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.realizesMap_of_equiv
    (e : Morita.PointedEquivalence (P.comp Q).right n.left)
    (g : Morita.PointedEquivalence P.right d.pointedBimodule.right) :
    ∃ k, Morita.AlgebraBimodule.RealizesMap d Q n k ∧ ∀ x, k (d.evalComparison g x) =
      e.crossMap (P.pairWithPoint Q x) := by
  obtain ⟨k, h⟩ :=
    Morita.CohomologyMap.factors_through_bijective (d.evalComparison g) (d.evalComparison_bij g)
      (e.crossMap.comp (P.pairWithPoint Q))
  simp only [Morita.CohomologyMap.comp_apply] at h
  obtain ⟨j, hj⟩ := P.rightComp Q
  refine ⟨k, ⟨((g.symm.append Q).trans j).trans e, fun x => ?_⟩, h⟩
  obtain ⟨y, rfl⟩ := g.rightMap_bijective.surjective x
  rw [← d.evalComparison_side, h, pairWithPoint_eq]
  exact (((g.mapsTo_rightMap y).symm.append Q Q.distinguishedClass).trans (hj ..)).trans
    (e.mapsTo_crossMap _)

/-- No sign, having both turned to positive and turned output multiplication. -/
lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.realizesMap_of_op_equiv
    {G : Morita.AlgebraMorphism T.op C}
    (r : Morita.RightAdjoint G) (f : Morita.PointedEquivalence (P.comp Q).oppositeModule
        (n.comp r.pointedBimodule))
    (g : Morita.PointedEquivalence P.right d.pointedBimodule.right) :
    ∃ k, Morita.AlgebraBimodule.RealizesMap d Q n k ∧ ∀ {a : T.op.cohomHom () ()} {b i},
      Morita.Homogeneous i a → Morita.Homogeneous i b →
    ActionAgrees d g (resolve T a) b →
    ∀ y, k (y ⋄ b) = n.rightAction (k y) (G.algebraHomologyMap a) := by
  obtain ⟨e, he⟩ := r.oppositeComparison_graded f
  obtain ⟨k, hp, hk⟩ := Morita.AlgebraBimodule.realizesMap_of_equiv d e g
  refine ⟨k, hp, ?_⟩
  intro a b i ha hb s y
  induction y using Morita.Cohomology.homogeneous_induction with
  | add _ _ h h' =>
    unfold rightAction at *
    rw [map_add, LinearMap.add_apply, map_add, h, h',
      map_add, map_add, LinearMap.add_apply]
  | @gr y j hy =>
    obtain ⟨x, rfl⟩ := (d.evalComparison_bij g).surjective y
    have hx := (d.evalComparison g).reflects_degree (d.evalComparison_bij g).injective hy
    have h :
        d.evalComparison g (P.leftAction (resolve T a) x) =
          koszulSign j i • (d.evalComparison g x ⋄ b) := by
      apply (Morita.opposite_bijective B).injective
      rw [map_smul, ← Morita.opposite_mul hy hb]
      exact s x
    rw [hk, he a _ i j ha ((P.pairWithPoint Q).map_degree hx), ← pairWithPoint_leftAction,
      ← hk, h, map_smul, smul_smul, koszulSign_comm j i, koszulSign_sq, one_smul]

end

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.mapHom_mul (F : Morita.AlgebraMorphism A B)
    (x y) :
    F.algebraHomologyMap (x ⋄ y) = F.algebraHomologyMap x ⋄ F.algebraHomologyMap y :=
  F.mapCohomology_mul ..

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.mapHom_isUnit
    (F : Morita.AlgebraMorphism A B) {x} (h : IsUnit (Morita.toEnd x)) :
    IsUnit (Morita.toEnd (F.algebraHomologyMap x)) :=
  h.map F.ring

attribute [local irreducible] Morita.QuasiFunctor.algebraHomologyMap

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.intertwines_after_localization
    {S : Set (Morita.EndFamily A)} {w : Morita.AlgebraMorphism A B} (l : Morita.IsLocalization S w)
    (v : Morita.AlgebraMorphism B C) (p : Morita.AlgebraMorphism B D)
      {n : Morita.PointedRightModule D ()}
    (k : Morita.CohomologyMap (C.homComplex () ()) (n.bimodule.c () ()))
    (h : ∀ i a, Morita.Homogeneous i a → ∀ y, k (y ⋄ v.algebraHomologyMap
          (w.algebraHomologyMap a)) =
      n.rightAction (k y) (p.algebraHomologyMap (w.algebraHomologyMap a))) (b y) :
    k (y ⋄ v.algebraHomologyMap b) = n.rightAction (k y) (p.algebraHomologyMap b) := by
  have hh (a y) :
      k (y ⋄ v.algebraHomologyMap (w.algebraHomologyMap a)) = n.rightAction (k y) (p.algebraHomologyMap (w.algebraHomologyMap a)) := by
    induction a using Morita.Cohomology.homogeneous_induction with
    | add =>
      unfold rightAction at *
      simp only [map_add, *]
    | gr g => exact h _ _ g y
  have m : ∃ d ∈ S, ∃ a, w.algebraHomologyMap (d ()).val ⋄ b = w.algebraHomologyMap a := by
    unfold Morita.QuasiFunctor.algebraHomologyMap
    exact (l.post () ()).clearsDenominators b
  obtain ⟨d, r, a, e⟩ := m
  have u : IsUnit (Morita.toEnd (w.algebraHomologyMap (d ()).val)) := by
    unfold Morita.QuasiFunctor.algebraHomologyMap
    exact l.inverts d r ()
  have m : Surjective (fun z => z ⋄ v.algebraHomologyMap (w.algebraHomologyMap (d ()).val)) :=
    (Morita.Saturation.turnR C.diagonal () _ (Morita.AlgebraBimodule.mapHom_isUnit v u)).surjective
  obtain ⟨z, rfl⟩ := m y
  rw [Morita.cohomComp_assoc, ← Morita.AlgebraBimodule.mapHom_mul, e, hh, hh, ← rightAction_mul,
      ← Morita.AlgebraBimodule.mapHom_mul, e]

open OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.ExoticSphere.Charge.Collar

variable {S E T : Morita.DGAlgebra}

lemma Geometry.ExoticSphere.Charge.ExteriorAction.realizesMap_delta {t : Morita.AlgebraCohomology E}
    (r : MatchingAction t)
    (p : Slot → Morita.AlgebraMorphism E A) (q : Morita.PointedLeftModule (matchingAlgebra E) ())
      (n : Morita.PointedRightModule A ())
    (k : Morita.CohomologyMap ((Morita.tensorPower E Cap).homComplex () ()) (n.bimodule.c () ()))
    (h : Morita.AlgebraBimodule.RealizesMap r.rightAdjoint q n k)
    (s : ∀ i a y, k (y ⋄ (r.capMap i).algebraHomologyMap a) = n.rightAction (k y)
        ((p i).algebraHomologyMap a)) :
    r.MatchedCapDecomposition p q n := by
  obtain ⟨f, h⟩ := h
  refine ⟨f, fun i a x y hy => ?_⟩
  let x' := r.rightAdjoint.pointedBimodule.rightVal.symm x
  let y' := r.rightAdjoint.pointedBimodule.rightVal.symm y
  have hx :
      (f.map.cohomMap (x ⋈ q.point) : n.bimodule.cohomology () ()) =
        k (r.rightAdjoint.comparisonAtUnit x') := h x'
  have hq :
      (f.map.cohomMap (y ⋈ q.point) : n.bimodule.cohomology () ()) =
        k (r.rightAdjoint.comparisonAtUnit y') := h y'
  have eq :
      r.rightAdjoint.comparisonAtUnit y' = r.rightAdjoint.comparisonAtUnit x' ⋄
        (r.capMap i).algebraHomologyMap a := by
    unfold Morita.QuasiFunctor.algebraHomologyMap
    exact hy
  rw [hx, hq, eq, s]
  unfold Morita.QuasiFunctor.algebraHomologyMap
  rfl

variable {f : ParameterLocalization S E} {r : MatchingAction f.t}
  {τ : Slot → Morita.AlgebraMorphism S T.op}

attribute [local irreducible] Morita.tensorFamily MatchingAction.capMap
  MatchingAction.MatchedCapDecomposition

/-- Positive reading of the individually-settled pair. -/
lemma Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions.matchedCapDecomposition
    {P : Morita.AlgebraBimodule.Marked T (matchingAlgebra E)}
    (h : SlotActions f r τ P) (q : Morita.PointedLeftModule (matchingAlgebra E) ())
    (p : Slot → Morita.AlgebraMorphism E A) {F : Morita.AlgebraMorphism T.op A}
      (d : Morita.RightAdjoint F) (n : Morita.PointedRightModule A ())
    (e : Morita.PointedEquivalence (P.comp q).oppositeModule (n.comp d.pointedBimodule))
    (slot : ∀ s a, F.algebraHomologyMap ((τ s).algebraHomologyMap a) = (p s).algebraHomologyMap
        (f.w.algebraHomologyMap a)) :
    r.MatchedCapDecomposition p q n := by
  obtain ⟨g, h⟩ := h
  obtain ⟨k, hk, l⟩ := Morita.AlgebraBimodule.realizesMap_of_op_equiv r.rightAdjoint d e g
  apply realizesMap_delta r p q n k hk
  intro s
  refine Morita.AlgebraBimodule.intertwines_after_localization f.localization _ _ k ?_
  intro i a ha y
  rw [← slot]
  exact l ((τ s).algebraHomologyMap.map_degree ha)
    ((r.capMap s).algebraHomologyMap.map_degree (f.w.algebraHomologyMap.map_degree ha)) (h s a) y

end

end OAI
