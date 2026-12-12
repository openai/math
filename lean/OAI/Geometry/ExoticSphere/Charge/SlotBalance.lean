import OAI.CategoryTheory.BigradedDG.Morita.RestrictedPairings
import OAI.Geometry.ExoticSphere.Charge.MatchingAction

/-!
The matched cap decomposition gives a balanced action respecting the polynomial variables in each
slot.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.Geometry.ExoticSphere.Incidence
  OAI.Geometry.ExoticSphere.Charge.Collar
open OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
  OAI.CategoryTheory.BigradedDG.Morita.PointedZigzag OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

variable {A B C S E T : Morita.DGAlgebra}

lemma Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_val (F : Morita.AlgebraMorphism A B)
    (x : Morita.AlgebraCohomology A) :
    F.algebraHomologyMap x.val = (F.ring x).val := rfl

def Geometry.ExoticSphere.Charge.ExteriorAction.resolve (A : Morita.DGAlgebra) :
    Morita.CohomologyMap (A.op.homComplex () ()) (A.homComplex () ()) :=
  .id _

/-- The settled slot pairs in the `T` (negative) view. -/
def Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions
    (f : Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization S E)
    (r : MatchingAction f.t) (τ : Slot → Morita.AlgebraMorphism S T.op)
    (P : Morita.AlgebraBimodule.Marked T (matchingAlgebra E)) : Prop :=
  ∃ g : Morita.PointedEquivalence P.right r.rightAdjoint.pointedBimodule.right,
    ∀ (s : Slot) (a : S.cohomHom () ()),
    Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgrees r.rightAdjoint g
      (Geometry.ExoticSphere.Charge.ExteriorAction.resolve T ((τ s).algebraHomologyMap a))
      ((r.capMap s).algebraHomologyMap (f.w.algebraHomologyMap a))

section

variable {D : Morita.DGAlgebra} {F : Morita.AlgebraMorphism B C} (d : Morita.RightAdjoint F)
  (R : Morita.AlgebraMorphism B.op A) {G : Morita.PointedLeftModule A ()}
  (e : Morita.PointedEquivalence (R.pointedBimodule.comp G) d.pointedBimodule.op.left)

def Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction (y : G.cohomology) :
    C.cohomHom () () :=
  Geometry.ExoticSphere.Charge.ExteriorAction.toTarget d (e.map.cohomMap (R.mark () ⋈ y))

lemma Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction_entry :
    ∃ f : Morita.PointedEquivalence (R.pointedKernel.comp G) d.pointedBimodule.op.left, ∀ x y,
    f.MapsTo (R.insertMark G y) (d.pointedBimodule.op.leftVal (d.pointedBimodule.oppositeClass x)) →
    d.comparisonAtUnit x = Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction d R e
      y := by
  obtain ⟨f, h⟩ := R.pointedKernel_entry G e
  exact ⟨f, fun _ y k => congrArg (Geometry.ExoticSphere.Charge.ExteriorAction.toTarget d)
      (k.unique (h y))⟩

attribute [local irreducible] Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction
  Morita.RightAdjoint.evalComparison rightMap Morita.QuasiFunctor.algebraHomologyMap leftAction

lemma CategoryTheory.BigradedDG.Morita.AlgebraBimodule.RestrictionPair.exists_equiv_compatible
    {Z : Morita.AlgebraMorphism T A} {P : Morita.AlgebraBimodule.Marked T B}
    (h : Morita.AlgebraBimodule.RestrictionPair P.op R G Z) (v : Morita.AlgebraMorphism C D) :
    ∃ g : Morita.PointedEquivalence P.right d.pointedBimodule.right, ∀ t c,
      (∀ y, Morita.opposite _ (v.algebraHomologyMap
            (Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction d R e
              (G.leftAction (Z.algebraHomologyMap t) y))) =
        Morita.opposite _ c ⋄ Morita.opposite _ (v.algebraHomologyMap (Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction d R e y))) →
      Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgreesVia d g v t c := by
  obtain ⟨f, k⟩ := Geometry.ExoticSphere.Charge.ExteriorAction.transportedAction_entry d R e
  obtain ⟨g, b⟩ := h.through f
  refine ⟨g, fun t c h' x => ?_⟩
  obtain ⟨y, p, q⟩ := b t x
  rw [d.evalComparison_side, d.evalComparison_side, k _ _ p, k _ _ q]; exact h' y

end

variable (f : Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization S E)
  (r : MatchingAction f.t) (τ : Slot → Morita.AlgebraMorphism S T.op)
variable {R : Morita.AlgebraMorphism (matchingAlgebra S).op A} {G : Morita.PointedLeftModule A ()}
  {Z : Morita.AlgebraMorphism T A}

/-- The raw polygon-cap placement with its claim. -/
def Geometry.ExoticSphere.Charge.ExteriorAction.FactorsThroughCaps
    (P : Morita.AlgebraBimodule.Marked T (matchingAlgebra S)) :
    Prop :=
  ∃ (F : Morita.AlgebraMorphism (matchingAlgebra S) (Morita.tensorPower S Cap))
    (d : Morita.RightAdjoint F) (g : Morita.PointedEquivalence P.right d.pointedBimodule.right),
    Nonempty ((F.compose (Geometry.ExoticSphere.Charge.ExteriorAction.caps f.w)).MarkedIso
        ((Geometry.ExoticSphere.Charge.ExteriorAction.matchMap f.w).compose r.pairMap)) ∧
    f.Pinned F ∧
    ∀ (s : Slot) (a : S.cohomHom () ()),
      Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgreesVia d g
        (Geometry.ExoticSphere.Charge.ExteriorAction.caps f.w)
        (Geometry.ExoticSphere.Charge.ExteriorAction.resolve T ((τ s).algebraHomologyMap a))
        ((r.capMap s).algebraHomologyMap (f.w.algebraHomologyMap a))

attribute [local irreducible]
  Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization.Pinned
  Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgreesVia
  Geometry.ExoticSphere.Charge.ExteriorAction.caps
  Geometry.ExoticSphere.Charge.ExteriorAction.matchMap Morita.QuasiFunctor.compose
  MatchingAction.capMap Morita.tensorFamily Morita.includeFactor factorInclusion

variable {f r τ} {P : Morita.AlgebraBimodule.Marked T (matchingAlgebra S)}

lemma Geometry.ExoticSphere.Charge.ExteriorAction.DiagonalCompatibility.factorsThroughCaps
    (l : Geometry.ExoticSphere.Charge.ExteriorAction.DiagonalCompatibility f.w f.t₀ r R
      (fun s a => Z.algebraHomologyMap (Geometry.ExoticSphere.Charge.ExteriorAction.resolve T ((τ s).algebraHomologyMap a))) G)
    (h : Morita.AlgebraBimodule.RestrictionPair P.op R G Z) :
    Geometry.ExoticSphere.Charge.ExteriorAction.FactorsThroughCaps f r τ P := by
  obtain ⟨F, d, e, w, p, b⟩ := l
  obtain ⟨g, hg⟩ :=
    h.exists_equiv_compatible d R e (Geometry.ExoticSphere.Charge.ExteriorAction.caps f.w)
  exact ⟨F, d, g, w, by unfold Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization.Pinned; exact p, fun s a => hg _ _ (b s a)⟩

lemma Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization.Pinned.denoms
    {F : Morita.AlgebraMorphism (matchingAlgebra S) (Morita.tensorPower S Cap)}
    (h : f.Pinned F) : F.MatchesDenominators f.factorDenominators f.capDenominators := by
  rw [← h.push_factorDenominators]
  intro i
  rw [Set.image_image]
  rfl

lemma Geometry.ExoticSphere.Charge.ExteriorAction.oppositeMultiplicative_of_central
    {x : Morita.AlgebraCohomology A} (h : CentralDegreeZero x) :
    Geometry.ExoticSphere.Charge.ExteriorAction.OppositeMultiplicative x.val :=
  Geometry.ExoticSphere.Charge.ExteriorAction.oppositeMultiplicative h.degree
    (fun y => h.comm (Morita.toEnd y))

lemma Geometry.ExoticSphere.Charge.ExteriorAction.OppositeMultiplicative.map_map_of_central
    {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism B C}
    {x : Morita.AlgebraCohomology A}
    (h : CentralDegreeZero (G.ring (F.ring x))) :
    Geometry.ExoticSphere.Charge.ExteriorAction.OppositeMultiplicative
      (G.algebraHomologyMap (F.algebraHomologyMap x.val)) :=
  Geometry.ExoticSphere.Charge.ExteriorAction.oppositeMultiplicative_of_central h

section
attribute [local irreducible] Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgrees
  Geometry.ExoticSphere.Charge.ExteriorAction.OppositeMultiplicative
  Morita.QuasiFunctor.algebraHomologyMap Morita.QuasiFunctor.pointedKernel

lemma Geometry.ExoticSphere.Charge.ExteriorAction.FactorsThroughCaps.slotActions
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.FactorsThroughCaps f r τ P)
    (b : Morita.FractionCalculus) :
    Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f r τ
      (P.comp (Geometry.ExoticSphere.Charge.ExteriorAction.matchMap f.w).pointedKernel) := by
  obtain ⟨F, d, f₀, ⟨w⟩, p, l⟩ := h
  have a := b.bimoduleFractions f.loc_restrictionProjector
  obtain ⟨e⟩ := a.baseChangeRight (b.bimoduleFractions f.loc_caps) p.denoms w d r.rightAdjoint
  refine (Geometry.ExoticSphere.Charge.ExteriorAction.exists_equiv_of_agreement d r.rightAdjoint
      (Geometry.ExoticSphere.Charge.ExteriorAction.caps f.w) a
    (fun _ hs => Geometry.ExoticSphere.Charge.ExteriorAction.OppositeMultiplicative.map_map_of_central (f.central_mappedFactor r hs)) e f₀).elim fun g hg => ?_
  exact ⟨g, fun s x => hg _ _ (l s x)⟩

lemma Geometry.ExoticSphere.Charge.ExteriorAction.DiagonalCompatibility.slotActions
    (l : Geometry.ExoticSphere.Charge.ExteriorAction.DiagonalCompatibility f.w f.t₀ r R
      (fun s a => Z.algebraHomologyMap (Geometry.ExoticSphere.Charge.ExteriorAction.resolve T ((τ s).algebraHomologyMap a))) G)
    (h : Morita.AlgebraBimodule.RestrictionPair P.op R G Z) (b : Morita.FractionCalculus) :
    Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f r τ
      (P.comp (Geometry.ExoticSphere.Charge.ExteriorAction.matchMap f.w).pointedKernel) :=
  (l.factorsThroughCaps h).slotActions b

end

open Function MvPolynomial

def Geometry.ExoticSphere.Charge.ExteriorAction.Balance (P : Morita.AlgebraBimodule.Marked A B)
    (a : A.op.cohomHom () ()) (b : B.cohomHom () ()) :
    Prop :=
  ∀ x, P.leftAction (Geometry.ExoticSphere.Charge.ExteriorAction.resolve A a) x = P.rightAction x b

namespace Geometry.ExoticSphere.Charge.ExteriorAction.Balance

variable {P : Morita.AlgebraBimodule.Marked A B} {a a' : A.op.cohomHom () ()}
  {b b' : B.cohomHom () ()}

lemma mul (h : Balance P a b) (k : Balance P a' b') (g : Morita.Homogeneous 0 a') :
    Balance P (a ⋄ a') (b ⋄ b') := by
  intro x
  have m : resolve A (a ⋄ a') = resolve A a' ⋄ resolve A a :=
    (opposite_mul_of_grade_left ((resolve A).map_degree g) (resolve A a))
  rw [m, leftAction_mul, h, k, rightAction_mul]

lemma add (h : Balance P a b) (k : Balance P a' b') :
    Balance P (a+a') (b+b') := by
  intro x
  unfold leftAction rightAction
  rw [map_add, map_add, LinearMap.add_apply, map_add]
  exact congrArg₂ _ (h x) (k x)

lemma scalar (c : ℂ) :
    Balance P (c • A.op.one ()) (c • B.one ()) := by
  intro x
  unfold leftAction rightAction
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul,
    show resolve A (A.op.one ()) = A.one () from rfl, Morita.one_leftAction, Morita.rightAction_one]

lemma polynomial {I : Type} (u : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology A.op)
    (v : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology B)
    (h : ∀ i, Balance P (u (X i)).val (v (X i)).val)
    (g : ∀ i, Morita.Homogeneous 0 (u (X i)).val) (p : Morita.PolynomialRing I) :
    Balance P (u p).val (v p).val := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show MvPolynomial.C (σ := I) c = algebraMap _ _ c from rfl,
      AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact scalar c
  | add _ _ ih jh =>
    rw [map_add, map_add]; exact ih.add jh
  | mul_X _ i ih =>
    rw [map_mul, map_mul]; exact ih.mul (h i) (g i)

lemma bijective_leftAction {S : Set (Morita.EndFamily B)} {u : Morita.AlgebraMorphism B C}
    {d} (m : d ∈ S) (h : Balance P a (d ()).val) (l : Morita.BimoduleFractions S u)
    (comm : ∀ e ∈ S,
      u.algebraHomologyMap (d ()).val ⋄ u.algebraHomologyMap (e ()).val =
      u.algebraHomologyMap (e ()).val ⋄ u.algebraHomologyMap (d ()).val) :
    Bijective ((P.comp u.pointedKernel).leftAction (resolve A a)) := by
  suffices Balance (P.comp u.pointedKernel) a (u.algebraHomologyMap (d ()).val) from
    (funext this).symm ▸ (l.cohomology P).action_bijective d m
  intro x
  obtain ⟨e, he, y, hx⟩ := (l.cohomology P).clearsDenominators x
  apply ((l.cohomology P).action_bijective e he).injective
  dsimp only
  rw [← rightAction_mul, comm _ he, rightAction_mul, ← leftAction_rightAction, hx,
    ← addTo_leftAction, h, advance_rightAction]

end Geometry.ExoticSphere.Charge.ExteriorAction.Balance

lemma Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgrees.balance
    {P : Morita.AlgebraBimodule.Marked A B} {F : Morita.AlgebraMorphism B C}
    {d : Morita.RightAdjoint F} {g : Morita.PointedEquivalence P.right d.pointedBimodule.right}
    {a : A.op.cohomHom () ()} {b : B.cohomHom () ()}
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgrees d g
        (Geometry.ExoticSphere.Charge.ExteriorAction.resolve A a) (F.algebraHomologyMap b))
      (gr : Morita.Homogeneous 0 b) :
    Geometry.ExoticSphere.Charge.ExteriorAction.Balance P a b := by
  intro x
  apply (d.evalComparison_bij g).injective
  apply (Morita.opposite_bijective C).injective
  rw [d.evalComparison_rightAction,
      ← Geometry.ExoticSphere.Charge.ExteriorAction.opposite_mul_of_grade_right _
      (F.algebraHomologyMap.map_degree gr)]
  exact h x

variable {P' : Morita.AlgebraBimodule.Marked T (matchingAlgebra E)}

def Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation
    (f : Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization S E) :
    Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology (matchingAlgebra E) :=
  f.targetEvaluation.comp (rename (Geometry.ExoticSphere.Charge.ExteriorAction.handleIndex ∘
        slotCap))

lemma Geometry.ExoticSphere.Charge.ExteriorAction.liftEvaluation_X (s) :
    Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation f (X s) = f.targetEvaluation
      (X (Geometry.ExoticSphere.Charge.ExteriorAction.handleIndex (slotCap s))) := by
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation, AlgHom.comp_apply, rename_X]; rfl

attribute [local irreducible] Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgrees
  Morita.QuasiFunctor.algebraHomologyMap Morita.QuasiFunctor.pointedKernel

lemma Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions.balance_X
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f r τ P') (s : Slot) :
    Geometry.ExoticSphere.Charge.ExteriorAction.Balance P' ((τ s).algebraHomologyMap f.t₀.val)
      (Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation f (X s)).val := by
  obtain ⟨g, h⟩ := h
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.liftEvaluation_X]
  apply Geometry.ExoticSphere.Charge.ExteriorAction.ActionAgrees.balance (d := r.rightAdjoint)
    (g := g) _ (f.central_targetEvaluation _).degree
  have h₀ := f.round_exposed r s
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_val r.pairMap, h₀,
      ← Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_val, show f.t.val =
      _ from (Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_val f.w f.t₀).symm]
  exact h s _

def Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables
    (f : Geometry.ExoticSphere.Charge.ExteriorAction.ParameterLocalization S E)
    (τ : Slot → Morita.AlgebraMorphism S T.op)
    (u : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology T.op) : Prop :=
  ∀ s, (u (X s)).val = (τ s).algebraHomologyMap f.t₀.val

variable {u : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology T.op}

lemma Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables.gr_X
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables f τ u) (s) :
    Morita.Homogeneous 0 (u (X s)).val :=
  (h s).symm ▸ (τ s).algebraHomologyMap.map_degree f.central.degree

lemma Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables.gr
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables f τ u) (p) :
    Morita.Homogeneous 0 (u p).val :=
  Morita.CentralFractions.polynomial_degree u h.gr_X p

lemma Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions.balance
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f r τ P')
    (k : Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables f τ u) (p) :
    Geometry.ExoticSphere.Charge.ExteriorAction.Balance P' (u p).val
      (Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation f p).val :=
  Geometry.ExoticSphere.Charge.ExteriorAction.Balance.polynomial u
    (Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation f)
    (fun s => by rw [k s]; exact h.balance_X s) k.gr_X p

lemma Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions.bij
    (h : Geometry.ExoticSphere.Charge.ExteriorAction.SlotActions f r τ P')
    (b : Morita.FractionCalculus) (k : Geometry.ExoticSphere.Charge.ExteriorAction.RespectsVariables
      f τ u)
    {p} (m : p ∈ Morita.NonvanishingPolynomials slotCap) :
    Bijective ((P'.comp (f.matchLocalization b).map.pointedKernel).leftAction
        (Geometry.ExoticSphere.Charge.ExteriorAction.resolve T (u p).val)) := by
  let d : Morita.EndFamily (matchingAlgebra E) :=
    fun _ => Geometry.ExoticSphere.Charge.ExteriorAction.slotEvaluation f p
  have d₀ : d ∈ f.targetDenominators :=
    ⟨_, Geometry.ExoticSphere.Charge.ExteriorAction.denominators_at _ m, rfl⟩
  refine Geometry.ExoticSphere.Charge.ExteriorAction.Balance.bijective_leftAction d₀ (h.balance k p)
    (b.bimoduleFractions (f.matchLocalization b).isLocalization) ?_
  intro e _
  rw [Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_val,
      Geometry.ExoticSphere.Charge.ExteriorAction.algebraHomologyMap_val]
  have hs : CentralDegreeZero (d ()) := f.central_targetEvaluation _
  exact (hs.localize (f.matchLocalization b).isLocalization).comm _

end

end OAI
