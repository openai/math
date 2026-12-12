import OAI.Geometry.Skein.WeightedTangle.Realization.TwistMaps

/-!
Maps induced by twisted diagrams extend to unrestricted transport and commute with reduction.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding CompatibleAt ordinaryUnary

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

namespace CompatibleEvaluationMap
variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
    {X Y : Labels} {p : LabelAssignment S X} {q : LabelAssignment T Y}
    {E : TermEvaluation S X} {F : TermEvaluation T Y}
    {a : EvaluationData p E} {b : EvaluationData q F}
    {f : SystemMap false SiteTransformation.id.move S T} {v : LabelAction SiteTransformation.id X Y}
    {k : SystemMap false SiteTransformation.id.move T S} {u : LabelAction SiteTransformation.id Y X}
    {w₁ : CompatibleEvaluationMap a b f v} {w₂ : CompatibleEvaluationMap b a k u}

lemma round {x y : ClosedTerm X True s} (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (z : GrassmannH (E.interpretation.complex x y)) {j l}
    (p : w₁.Corresponds x y (E.bundledHom x y z) j)
    (q : w₂.Corresponds (v.closedTerm x) (v.closedTerm y) j l)
    (c : f.comp k = SystemMap.refl S)
    (b : v.compose u = LabelAction.id X) :
    l = E.bundledHom x y z := by
  have r := (p.chain q).relate (refl a) hx hy rfl rfl (heq_of_eq c) (heq_of_eq b) HEq.rfl
  refine r.only ?_ hx hy
  change CommSquare ((E.bundledHom x y z).map (𝟙 _)) _ _ _
  rw [BundledGrassmannHom.map_id]
  exact CommSquare.verticalId _

end CompatibleEvaluationMap

open TwistMaps

variable {K : TwistData d} {K' : TwistData e}

/-- `TwistedMap` and compatibly chosen ordinary and integral transitions. -/
structure InducedMap (a : EvaluationLift K) (b : EvaluationLift K') (u : G ⟶ H)
    (f : TwistedMap K K') where
  ordinary : OrdinaryComparison d e u f.sourceMap
  twisted : LiftedTransformation (baseTransformation ordinary) a b f.twistMap (labels f).labelAction

structure SplitsMap (f : TwistedMap K K') (g : TwistedMap K' K) : Prop where
  underlying : f.sourceMap.comp g.sourceMap = SystemMap.refl _
  t : f.twistMap.comp g.twistMap = SystemMap.refl _

variable {a : EvaluationLift K} {b : EvaluationLift K'}
    {u : G ⟶ H} {v : H ⟶ G}
    {f : TwistedMap K K'} {g : TwistedMap K' K}

private lemma label_ext (x y : K.labels s) (hn : x.underlying = y.underlying)
    (ht : x.twisted = y.twisted) :
    x = y := by
  cases x; cases y; cases hn; cases ht; rfl

lemma SplitsMap.cancel (i : SplitsMap f g) (x : K.labels s) :
    (labels g).send ((labels f).send x) = x := by
  apply label_ext
  · change imageVal g.sourceMap (imageVal f.sourceMap x.underlying) = _
    rw [← imageVal_comp, i.underlying]
    rfl
  change imageVal g.twistMap (imageVal f.twistMap x.twisted) = _
  rw [← imageVal_comp, i.t]
  rfl

lemma SplitsMap.labelAction (i : SplitsMap f g) :
    (labels f).labelAction.compose (labels g).labelAction = LabelAction.id K.labels :=
  LabelAction.ext _ _ (fun x => i.cancel x)

lemma SplitsMap.termMap (i : SplitsMap f g) :
    (labels f).labelAction.termMap.compose (labels g).labelAction.termMap =
      TermMap.id K.labels True :=
  congrArg LabelAction.termMap i.labelAction

lemma factor {f : TwistedMap K K} {g : TwistedMap K K'} {h : TwistedMap K K'}
    (gas : f.sourceMap.comp g.sourceMap = h.sourceMap)
    (t : f.twistMap.comp g.twistMap = h.twistMap)
    (x : ClosedTerm K.labels True s) :
    (labels h).apply x = (labels g).apply ((labels f).apply x) := by
  have e : (labels f).labelAction.compose (labels g).labelAction = (labels h).labelAction := by
    apply LabelAction.ext
    intro M s x
    apply label_ext
    · change imageVal g.sourceMap (imageVal f.sourceMap x.underlying) = _
      rw [← imageVal_comp, gas]
      rfl
    · change imageVal g.twistMap (imageVal f.twistMap x.twisted) = _
      rw [← imageVal_comp, t]
      rfl
  exact congrArg (fun v => v.closedTerm x) e.symm

section
variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
    {X Y : Labels}
    {v : LabelAction SiteTransformation.id X Y} {u : LabelAction SiteTransformation.id Y X}
    {E : TermEvaluation S X} {F : TermEvaluation T Y}

lemma left_inverse_arrow (E : TermEvaluation S X) (F : TermEvaluation T Y)
    (p : RestrictedHomMap E.interpretation F.interpretation v.termMap False)
    (q : RestrictedHomMap F.interpretation E.interpretation u.termMap False)
    (b : v.compose u = LabelAction.id X)
    (k : WeightedTangle.Arrow E.interpretation s)
    (e : ∀ z : GrassmannH (E.interpretation.complex k.src k.tgt),
      E.bundledHom _ _ (GrassmannH.map q.map (GrassmannH.map (p.map (x := k.src) (y := k.tgt)) z)) =
        E.bundledHom k.src k.tgt z) :
    q.mapArrow (p.mapArrow k) = k := by
  have s₁ : (v.compose u).termMap = (LabelAction.id X).termMap := congrArg LabelAction.termMap b
  refine eq_of_heq (reflects false E s₁ k.src k.tgt
    (q.map.comp (p.map (x := k.src) (y := k.tgt))) (CategoryTheory.BigradedDG.Morita.CohomologyMap.id _) ?_ k.val)
  intro z
  rw [GrassmannH.map_comp, GrassmannH.map_id]
  exact heq_of_eq (e z)

end

namespace InducedMap

variable (p : InducedMap a b u f) (q : InducedMap b a v g)

lemma elide {X Y U V : Labels} (a : LabelAction SiteTransformation.id X Y)
    (b : LabelAction SiteTransformation.forgetWeights Y V)
    (c : LabelAction SiteTransformation.forgetWeights X U)
      (d : LabelAction SiteTransformation.id U V)
    (e : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s),
      b.label (a.label x) = d.label (c.label x))
    (x : ClosedTerm X True s) :
    b.closedTerm (a.closedTerm x) = d.closedTerm (c.closedTerm x) :=
  have h := LabelAction.ext (g := SiteTransformation.forgetWeights) (a.compose b) (c.compose d) e
  congrArg (fun v => v.closedTerm x) h

include p in
lemma «over» (x : ClosedTerm K.labels True s) :
    K'.forgetfulLabels.closedTerm ((labels f).apply x) =
      (d.labels e.toRealizationHypotheses u).apply (K.forgetfulLabels.closedTerm x) := by
  exact elide (labels f).labelAction K'.forgetfulLabels.labelAction K.forgetfulLabels.labelAction
    (d.labels e.toRealizationHypotheses u).labelAction (fun z => labels_n f p.ordinary z) x

lemma finiteTransport (i : SplitsMap f g)
    (z : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) (hz : z.HasFiniteFibers True) :
    q.twisted.inducedMap.mapArrow (p.twisted.inducedMap.mapArrow z) = z := by
  apply left_inverse_arrow a.twistedEvaluation b.twistedEvaluation
    p.twisted.inducedMap.toRestrictedHomMap q.twisted.inducedMap.toRestrictedHomMap i.labelAction z
  intro t
  exact CompatibleEvaluationMap.round hz.1 hz.2 t
    (w₁ := p.twisted.compatibleEvaluationMap) (w₂ := q.twisted.compatibleEvaluationMap)
    (p.twisted.conjugates hz.1 hz.2 t)
    (q.twisted.conjugates ((labels f).labelAction.hasFiniteFibers hz.1) ((labels f).labelAction.hasFiniteFibers hz.2) _)
    i.t i.labelAction

private abbrev labelAction (u : G ⟶ H) :
    LabelAction SiteTransformation.id d.labelFamily e.labelFamily :=
  (d.labels e.toRealizationHypotheses u).labelAction

include p q in
private lemma labelAction_leftInverse (i : SplitsMap f g) :
    (labelAction (d := d) (e := e) u).compose (labelAction (d := e) (e := d) v) =
      LabelAction.id d.labelFamily := by
  apply LabelAction.ext
  intro M s x
  have h :=
    ((baseTransformation p.ordinary).compatibleEvaluationMap.comp
        (baseTransformation q.ordinary).compatibleEvaluationMap).compatibleLabels x
  change imageVal (f.sourceMap.comp g.sourceMap) x = _ at h
  rw [i.underlying] at h
  exact h.symm

private lemma shows {x y : ClosedTerm d.labelFamily True s}
    (z : GrassmannH (d.underlying.interpretation.complex x y)) :
    (baseTransformation p.ordinary).compatibleEvaluationMap.Corresponds
      (d.forgetfulLabels.closedTerm x) (d.forgetfulLabels.closedTerm y)
      (d.underlying.bundledHom (s := s) x y z)
      (e.underlying.bundledHom (s := s) _ _ (GrassmannH.map
            ((baseTransformation p.ordinary).unrestrictedTransport.map (x := x) (y := y)) z)) := by
  obtain ⟨_, r, h⟩ := (baseTransformation p.ordinary).shows (x := x) (y := y) z
  rw [eq_of_heq h] at r
  exact r

lemma unrestrictedTransport (i : SplitsMap f g)
    (k : WeightedTangle.Arrow d.underlying.interpretation s) :
    (baseTransformation q.ordinary).unrestrictedTransport.mapArrow
      ((baseTransformation p.ordinary).unrestrictedTransport.mapArrow k) = k := by
  let l := labelAction (d := d) (e := e) u
  have ebb := d.forgetfulLabels.holdsHasFiniteFibers False True
  refine left_inverse_arrow d.underlying e.underlying (v := l)
    (baseTransformation p.ordinary).unrestrictedTransport.toRestrictedHomMap
    (baseTransformation q.ordinary).unrestrictedTransport.toRestrictedHomMap
    (labelAction_leftInverse p q i) k ?_
  intro z
  have s₁ := p.shows (x := k.src) (y := k.tgt) z
  have s₂ := q.shows (x := l.closedTerm k.src) (y := l.closedTerm k.tgt)
    (GrassmannH.map ((baseTransformation p.ordinary).unrestrictedTransport.map (x := k.src) (y := k.tgt)) z)
  have e (x : ClosedTerm d.labelFamily True s) : e.forgetfulLabels.closedTerm (l.closedTerm x) =
      l.closedTerm (d.forgetfulLabels.closedTerm x) :=
    elide l e.forgetfulLabels.labelAction d.forgetfulLabels.labelAction l (fun _ => rfl) x
  erw [e k.src, e k.tgt] at s₂
  have r :=
    CompatibleEvaluationMap.round (w₁ := (baseTransformation p.ordinary).compatibleEvaluationMap)
      (w₂ := (baseTransformation q.ordinary).compatibleEvaluationMap)
     (x := d.forgetfulLabels.closedTerm k.src) (y := d.forgetfulLabels.closedTerm k.tgt)
    (ebb.preservesFiniteness k.src.hasFiniteFibers_false) (ebb.preservesFiniteness k.tgt.hasFiniteFibers_false) z s₁ s₂ i.underlying (labelAction_leftInverse p q i)
  exact r

lemma commutesWithReduction (z : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) :
    (reduction b).mapArrow (p.twisted.inducedMap.mapArrow z) =
      (baseTransformation p.ordinary).unrestrictedTransport.mapArrow ((reduction a).mapArrow z) :=
  eq_of_heq (p.twisted.commutesWithReduction z)

lemma remains (i : SplitsMap f g) (z : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) :
    (reduction a).mapArrow (q.twisted.inducedMap.mapArrow (p.twisted.inducedMap.mapArrow z)) =
      (reduction a).mapArrow z := by
  rw [q.commutesWithReduction, p.commutesWithReduction, p.unrestrictedTransport q i]

end InducedMap

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
