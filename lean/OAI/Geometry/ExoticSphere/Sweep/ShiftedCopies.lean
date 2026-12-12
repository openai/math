import OAI.Geometry.ExoticSphere.Sweep.IntegralTrace
import OAI.Geometry.Skein.WeightedTangle.BraidRelations
import OAI.Geometry.Skein.WeightedTangle.ShiftedSplittings

/-!
Compute traces of objects that reduce to sums of shifted copies and apply the formula to local
crossing resolutions.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

variable {s : Skein.WeightedTangle.Site M} {r : Skein.WeightedTangle.Site N}
  {A B : OrdinaryTheory} {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S}
  {D : CollisionRetraction W V}
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
  {F : ClosedTerm T.labels True s → Z}

lemma AdditiveTrace.fill {C : Interpretation X} (W : FunctorialAction C)
    {F : ClosedTerm X True s → Z} (h : AdditiveTrace C F)
    (j : Context X True r s) :
    AdditiveTrace C (fun x => F (j.fill x)) := by
  intro x
  obtain ⟨L, u, e⟩ := h (j.fill x)
  refine ⟨L.comp (W.act j).toLinearMap, ?_, ?_⟩
  · change L (W.act j (C.one x)) = _
    rw [W.act_one, u]
  intro y f g i k a b h
  change L (W.act j (g ⋄ f)) = _
  rw [W.act_mul]
  exact e _ _ _ _ _ ((W.act j).map_degree a) ((W.act j).map_degree b)
    (by rw [← W.act_mul, h, W.act_one])

lemma AdditiveTrace.split {C : Interpretation X}
    {F : ClosedTerm X True s → Z} (h : AdditiveTrace C F)
    {z x y : ClosedTerm X True s} {i j}
    (p : ShiftedRetract (C.category s) (C.eval x) (C.eval z) i)
    (q : ShiftedRetract (C.category s) (C.eval y) (C.eval z) j)
    (total : p.emb ⋄ p.pr + q.emb ⋄ q.pr = C.one z) :
    F z = koszulSign i (-i) • F x + koszulSign j (-j) • F y := by
  obtain ⟨L, u, e⟩ := h z
  rw [← u, ← total, map_add,
    e x _ _ _ _ p.pr_gr p.emb_gr p.fixed,
    e y _ _ _ _ q.pr_gr q.emb_gr q.fixed]

structure TraceRules (D : CollisionRetraction W V) (F : ClosedTerm T.labels True s → Z) : Prop where
  additiveTrace : AdditiveTrace T.laurent F
  forgetfulAgreement (x : ClosedTerm S.labels True s) :
    F ((D.down true).label.apply x) = F ((D.down false).label.apply x)

lemma TraceRules.fill (h : TraceRules D F)
    (j : Context T.labels True r s) :
    TraceRules D (fun x => F (j.fill x)) where
  additiveTrace := h.additiveTrace.fill (T.action true) j
  forgetfulAgreement x := by
    have e := h.forgetfulAgreement (Context.fill (D.up.apply j) x)
    rwa [LabelMap.fill, LabelMap.fill, D.down_up, D.down_up] at e

lemma TraceRules.resolve (h : TraceRules D F)
    {z x y : ClosedTerm T.labels True s} {d}
    (e : D.Resolves z x y d) :
    F z = F x + koszulSign d (-d) • F y := by
  obtain ⟨t, l, p, q, g⟩ := e
  rw [← h.additiveTrace.like l, h.forgetfulAgreement, h.additiveTrace.split p q g]
  rw [zero_koszulSign, one_smul]

lemma TraceRules.crossing (h : TraceRules D F)
    (b : SplitsCrossings D)
    (x y i : ClosedTerm T.labels True s)
    (j : A.interpretation.category s.forgetWeights)
    (c : (A.interpretation.category s.forgetWeights).Crossing (T.underlyingObj x)
        (T.underlyingObj y) (T.underlyingObj i) j) :
    F x = F y := by
  obtain ⟨_, _, u, v⟩ := b x y i j c
  rw [h.resolve u, h.resolve v]
  rw [neg_neg, koszulSign_comm]

section
variable (D) (o : IntegralDuals T) (o' : IntegralDuals S)
  {c : AnnularChart U M} {s : Skein.WeightedTangle.Boundary M} {a : DecoratedTangle s}
  (e : c.Gap (frame a))
include o o' e

lemma termTrace_forgetfulAgreement (z : ClosedTerm S.labels True (vacuumStrip U))
    (hz : (bareRegion S c a).Allows False z) :
    termTrace W c a ((D.down true).label.apply z) =
      termTrace W c a ((D.down false).label.apply z) := by
  apply (bareRegion T c a).endStroke_injective
  unfold termTrace
  rw [← relabel_sweepTrace (D.down true).map (o'.traceExists V e) (o.traceExists W e) hz,
    ← relabel_sweepTrace (D.down false).map (o'.traceExists V e) (o.traceExists W e) hz]
  exact D.agree (.weightZero a) (.weightZero a) (termTrace V c a z).val

lemma termTrace_traceRules {j : Context T.labels True r (vacuumStrip U)}
    (hj : (bareRegion T c a).Allows False j) :
    TraceRules D (fun x => termTrace W c a (j.fill x)) where
  additiveTrace := (o.traceExists W e).additiveTrace hj
  forgetfulAgreement x := by
    have h := termTrace_forgetfulAgreement D o o' e (Context.fill (D.up.apply j) x)
      (((admissibleSweepTerm_relabel D.up j).mpr hj).fill x)
    rwa [LabelMap.fill, LabelMap.fill, D.down_up, D.down_up] at h

end

def NoNegativeHom {R : Morita.BundledCategory} (x y : R) :=
  ∀ d : Degree, d.1 < 0 → VanishesIn R.underlying x y d

lemma NoNegativeHom.pure {R : Morita.BundledCategory} {x : R}
    (p : Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd x) :
    NoNegativeHom x x := by
  intro d h f g
  by_contra n
  exact h.ne (p.bound g n).1

variable {d : Degree}

structure ShiftedCopies (I : Type) [Fintype I] {R : Morita.BundledCategory} (x y : R) where
  shift : I → Degree
  shift_fst : ∀ i, (shift i).1 = 0
  retract (i : I) : ShiftedRetract R x y (shift i)
  total : ∑ i, (retract i).emb ⋄ (retract i).pr = R.underlying.one y

namespace ShiftedCopies
variable {I : Type} [Fintype I] {R : Morita.BundledCategory} {x y z : R} (c : ShiftedCopies I x y)

def single (p : R.ShiftedIso x y d) (h : d.1 = 0) : ShiftedCopies Unit x y where
  shift _ := d
  shift_fst _ := h
  retract _ := ⟨p.val, p.inv, p.gr, p.grInv, p.cancel.2⟩
  total := by rw [Fintype.sum_unique]; exact p.cancel.1

def pair {e : Degree} (p : ShiftedRetract R x y d) (q : ShiftedRetract R x y e)
    (hd : d.1 = 0) (he : e.1 = 0)
    (h : p.emb ⋄ p.pr + q.emb ⋄ q.pr = R.one y) :
    ShiftedCopies Bool x y where
  shift b := cond b d e
  shift_fst | true => hd | false => he
  retract | true => p | false => q
  total := by rw [Fintype.sum_bool]; exact h

include c

lemma to_noNegativeHom (g : NoNegativeHom z x) : NoNegativeHom z y := by
  intro d h f u
  rw [← Morita.id_cohomComp f, ← c.total, map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have n : (-c.shift i + d).1 < 0 := by simpa [c.shift_fst]
  rw [Morita.cohomComp_assoc, g _ n _ ((c.retract i).pr_gr.mul u), map_zero]

lemma from_noNegativeHom (g : NoNegativeHom x z) : NoNegativeHom y z := by
  intro d h f u
  rw [← Morita.cohomComp_id f, ← c.total, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have n : (d + c.shift i).1 < 0 := by simpa [c.shift_fst]
  rw [← Morita.cohomComp_assoc, g _ n _ (u.mul (c.retract i).emb_gr), map_zero,
      LinearMap.zero_apply]

end ShiftedCopies

variable {x y : ClosedTerm T.labels True s}

lemma noNegativeHom_lift (l : NoNegativeHom (T.underlyingObj x) (T.underlyingObj y))
    {f : A.interpretation.homology (T.forgetfulLabels.closedTerm x)
        (T.forgetfulLabels.closedTerm y)}
    (hd : d.1 = 0) (g : Morita.Homogeneous d f) :
    ∃ u : T.integral.homology x y, Morita.Homogeneous d u ∧ T.reduceHom u = f := by
  refine T.liftingAxioms.lift (fun n hn => l _ ?_) _ g
  change d.1 + 1 + 2*n < 0
  omega

lemma noNegativeHom_detect (l : NoNegativeHom (T.underlyingObj x) (T.underlyingObj x))
    (u : T.integral.homology x x) (g : Morita.Homogeneous 0 u)
    (e : T.reduceHom u = A.interpretation.one _) : u = T.integral.one _ := by
  rw [← sub_eq_zero]
  refine T.liftingAxioms.detect (fun n hn => l _ ?_) _
    (g.sub ((T.integral.category s).underlying.one_degree _)) ?_
  · change 0 + 2*n < 0
    omega
  rw [map_sub, e, T.reduceHom_one, sub_self]

lemma AdditiveTrace.noNegativeHom_shiftedCopies (h : AdditiveTrace T.laurent F)
    {I : Type} [Fintype I] (c : ShiftedCopies I (T.underlyingObj x) (T.underlyingObj y))
    (l : NoNegativeHom (T.underlyingObj x) (T.underlyingObj x)) :
    F y = Fintype.card I • F x := by
  choose u gu eu using fun i => noNegativeHom_lift (c.to_noNegativeHom l) (c.shift_fst i) (c.retract i).emb_gr
  choose v gv ev using fun i => noNegativeHom_lift (c.from_noNegativeHom l)
    (by rw [Prod.fst_neg, c.shift_fst, neg_zero]) (c.retract i).pr_gr
  have r i : T.localizeHom (v i) ⋄ T.localizeHom (u i) = T.laurent.one _ := by
    rw [← T.localizeHom_mul, ← T.localizeHom_one]
    congr 1
    refine noNegativeHom_detect l _ ?_ ?_
    · simpa using (gv i).mul (gu i)
    rw [T.reduceHom_mul, eu, ev]
    exact (c.retract i).fixed
  have t : ∑ i, u i ⋄ v i = T.integral.one _ := by
    refine noNegativeHom_detect (c.to_noNegativeHom (c.from_noNegativeHom l)) _ ?_ ?_
    · apply Submodule.sum_mem
      intro i _
      have := (gu i).mul (gv i)
      rw [add_neg_cancel] at this
      exact this
    simp only [map_sum, T.reduceHom_mul, eu, ev]
    exact c.total
  obtain ⟨L, e, h⟩ := h y
  rw [← e, ← T.localizeHom_one, ← t, map_sum, map_sum]
  have k i : L (T.localizeHom (u i ⋄ v i)) = F x := by
    rw [T.localizeHom_mul, h x _ _ _ _ (T.localizeHom.map_degree (gv i))
        (T.localizeHom.map_degree (gu i)) (r i)]
    simp [koszulSign, c.shift_fst]
  simp only [k, Finset.sum_const, Finset.card_univ]

lemma AdditiveTrace.pure_shift (h : AdditiveTrace T.laurent F)
    (p : Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (T.underlyingObj x)) (hd : d.1 = 0)
    (v : (A.interpretation.category s.forgetWeights).ShiftedIso (T.underlyingObj x)
        (T.underlyingObj y) d) :
    F x = F y := by
  simpa using (h.noNegativeHom_shiftedCopies (.single v hd) (.pure p)).symm

lemma AdditiveTrace.pure_like (h : AdditiveTrace T.laurent F)
    (p : Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (T.underlyingObj x))
    (v : (A.interpretation.category s.forgetWeights).Isomorphic (T.underlyingObj x)
        (T.underlyingObj y)) :
    F x = F y :=
  h.pure_shift p rfl v.some.change

lemma reduction_of (T : TwistedTheory A) (x : RegularTangle s) :
    T.underlyingObj (ClosedTerm.of T.labels x) = A.interpretation.eval
      (ClosedTerm.of A.labels x.forgetWeights) :=
  congrArg _ (ForgetfulLabels.of T.forgetfulLabels x)

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

variable {s : Skein.WeightedTangle.Site M} {r : Skein.WeightedTangle.Site N}
  {A B : OrdinaryTheory} {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S}
  {D : CollisionRetraction W V}
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
  {F : ClosedTerm T.labels True s → Z}

section
variable (β : RegularOp (fun _ : Bool => s) s)

def sumDiagram (x y : ClosedTerm X True s) :=
  (Term.pure X β).binaryFunctor x y

lemma sumDiagram_of (x y : RegularTangle s) :
    sumDiagram β (ClosedTerm.of X x) (ClosedTerm.of X y) =
      ClosedTerm.of X (β.filled (Skein.PhasedTangle.both x y)) := by
  rw [sumDiagram, Term.binaryFunctor, ← Term.plug_of]
  exact congrArg (Term.pure X β).plug (funext fun | false => rfl | true => rfl)

lemma sumDiagram_reduced (x y : ClosedTerm T.labels True s)
    {a b : A.interpretation.category s.forgetWeights}
    (hx : (A.interpretation.category s.forgetWeights).Isomorphic (T.underlyingObj x) a)
    (hy : (A.interpretation.category s.forgetWeights).Isomorphic (T.underlyingObj y) b) :
    (A.interpretation.category s.forgetWeights).Isomorphic (T.underlyingObj (sumDiagram β x y))
      ((A.binary (.pure A.labels β.forgetWeights)).op.obj (a, b)) := by
  let O := A.binary (.pure A.labels β.forgetWeights)
  have g : T.forgetfulLabels.closedTerm (sumDiagram β x y) =
      sumDiagram β.forgetWeights (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y) := by
    rw [sumDiagram, Term.binaryFunctor, ForgetfulLabels.plug, ForgetfulLabels.pure]
    exact congrArg (Term.pure A.labels β.forgetWeights).plug (funext fun | false => rfl | true => rfl)
  let i := O.app (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y)
  rw [TwistSystem.underlyingObj, g]
  exact ⟨i.symm.trans ((hx.some.tensor hy.some).map O.op.underlying)⟩

lemma TraceRules.sumDiagram_left (h : TraceRules D F) (y : ClosedTerm T.labels True s) :
    TraceRules D (fun x => F (sumDiagram β x y)) := by
  simpa only [Term.fill_low, sumDiagram] using h.fill ((Term.pure T.labels β).low y)

lemma TraceRules.sumDiagram_right (h : TraceRules D F) (x : ClosedTerm T.labels True s) :
    TraceRules D (fun y => F (sumDiagram β x y)) := by
  simpa only [Term.fill_high, sumDiagram] using h.fill ((Term.pure T.labels β).high x)

end

def AlternatingRelation {Z : Type*} [AddCommGroup Z] (f : Bool → Bool → Bool → Z) :=

  let d b c := f false b c - f true b c
  d false false - d true false - (d false true - d true true) =
    d false false

lemma AlternatingRelation.alternating_sum {Z : Type*} [AddCommGroup Z] {f : Bool → Bool → Bool → Z}
    (h : AlternatingRelation f) :
    f true false true - f false true false - f true true true - f false false true +
      f false true true + f true true false = 0 := by
  rw [← sub_eq_zero.mpr h]
  dsimp
  abel

namespace CrossingTest
open Skein.WeightedTangle.Crossing.ThreeStrands

def channel (x y z : ClosedTerm X True Crossing.ThreeStrands.site) :=
  sumDiagram stackingOp (sumDiagram stackingOp x y) z

abbrev test (X : Labels) (k b : Bool) : ClosedTerm X True site :=
  ClosedTerm.of X (Crossing.ThreeStrands.optionalCrossing k b)

lemma channel_test (a b c : Bool) :
    channel (test X false a) (test X true b) (test X false c) =
      ClosedTerm.of X (tripleStack a b c) := by
  rw [channel, test, test, test, sumDiagram_of, sumDiagram_of]
  rfl

/-- A second smoothing. -/
structure CrossingResolution (D : CollisionRetraction W V) (k : Bool) where
  z : ClosedTerm T.labels True Crossing.ThreeStrands.site
  j : A.crossingCategory
  isSmoothing : A.crossingCone k j
  value : A.crossingCategory.Isomorphic (T.underlyingObj z) j
  rule : D.Resolves (test T.labels k true) (test T.labels k false) z (-Morita.BundledCategory.Crossing.smoothingShift)

lemma exists_resolution (h : A.CrossingTriangles) (b : SplitsCrossings D) (k : Bool) :
    Nonempty (CrossingResolution D k) := by
  obtain ⟨j, ⟨twig⟩⟩ := h.crossingCone k
  obtain ⟨z, l, _, p⟩ :=
    b (.of _ (Crossing.ThreeStrands.neg k)) (.of _ (Crossing.ThreeStrands.pos k))
    (.of _ Crossing.ThreeStrands.identityTangle) j (by rw [reduction_of, reduction_of, reduction_of]; exact twig)
  exact ⟨z, j, twig, l, p⟩

variable {F : ClosedTerm T.labels True Crossing.ThreeStrands.site → Z}

lemma CrossingResolution.pull {k} (e : CrossingResolution D k) (h : TraceRules D F) :
    F (test T.labels k false) - F (test T.labels k true) = F e.z := by
  rw [h.resolve e.rule]
  have s :
      koszulSign (-Morita.BundledCategory.Crossing.smoothingShift)
        (- -Morita.BundledCategory.Crossing.smoothingShift) = -1 := by
    norm_num [Morita.BundledCategory.Crossing.smoothingShift, koszulSign]
  rw [s, neg_one_smul]
  abel

lemma test_value (k) :
    A.crossingCategory.Isomorphic (T.underlyingObj (test T.labels k false))
      (A.crossingObj Crossing.ThreeStrands.identityTangle) := by
  rw [test, reduction_of]
  exact Morita.BundledCategory.Isomorphic.refl A.crossingCategory
    (A.crossingObj Crossing.ThreeStrands.identityTangle)

lemma orderedTriple_test (h : TraceRules D F)
    (r : A.CrossingRelations) (e : CrossingResolution D false) (f : CrossingResolution D true) :
    F (channel e.z f.z e.z) =
      F (channel e.z (test T.labels true false) (test T.labels false false)) := by
  have l : A.crossingCategory.Isomorphic (T.underlyingObj (channel e.z f.z e.z)) e.j :=
    (sumDiagram_reduced stackingOp _ _ (sumDiagram_reduced stackingOp _ _ e.value f.value) e.value).trans
      (r.triple e.isSmoothing f.isSmoothing)
  apply h.additiveTrace.pure_like (e.isSmoothing.pureJ.iso l.symm.some)
  apply l.trans
  have u := r.through e.isSmoothing
  exact ((sumDiagram_reduced stackingOp _ _ ((sumDiagram_reduced stackingOp _ _ e.value
          (test_value true)).trans u)
    (test_value false)).trans u).symm

lemma test_pass (h : TraceRules D F) (g : A.CrossingTriangles) (r : A.CrossingRelations)
    (p : SplitsCrossings D) :
    AlternatingRelation (fun a b c => F (ClosedTerm.of _ (tripleStack a b c))) := by
  obtain ⟨e⟩ := exists_resolution g p false
  obtain ⟨f⟩ := exists_resolution g p true
  have d b c :
      F (ClosedTerm.of _ (tripleStack false b c)) - F (ClosedTerm.of _ (tripleStack true b c)) =
      F (channel e.z (test T.labels true b) (test T.labels false c)) := by
    rw [← channel_test, ← channel_test]
    exact e.pull ((h.sumDiagram_left stackingOp _).sumDiagram_left stackingOp _)
  have d' z : F (channel e.z (test T.labels true false) z) -
      F (channel e.z (test T.labels true true) z) =
      F (channel e.z f.z z) :=
    f.pull ((h.sumDiagram_left stackingOp z).sumDiagram_right stackingOp e.z)
  simp only [AlternatingRelation, d, d']
  rw [← orderedTriple_test h r e f]
  exact e.pull (h.sumDiagram_right stackingOp _)

end CrossingTest

end Sweep

end

end OAI.Geometry.ExoticSphere
