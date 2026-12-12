import OAI.Geometry.Skein.WeightedTangle.Realization.HorizontalLifts

/-!
A transformation of twists induces a comparison on reductions with a commuting square for the lifted
maps.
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

set_option maxHeartbeats 10000

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

open Category OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
  SpatialAlgebra
attribute [local instance] DGCat.relativeDK
variable {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}

variable {K : TwistData d} {K' : TwistData e} {r : Bool}
    {u g : SiteTransformation} {w : LabelAction u d.labelFamily e.labelFamily}
      {v : LabelAction g K.labels K'.labels}

structure UnderlyingTransformation (d : MoritaRealization G) (e : MoritaRealization H)
    (r : Bool) (w : LabelAction u d.labelFamily e.labelFamily) where
  c : SystemMap r u.move d.evaluator e.evaluator
  compatibleEvaluationMap : CompatibleEvaluationMap (plainEvaluationData d) (plainEvaluationData e) c w
  unrestrictedTransport : RestrictedMap d.unrestrictedTransport (chooseOppositeTransport r e.underlying e.unrestrictedTransport) w.termMap
  shows {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm d.labelFamily True s}
    (z : GrassmannH (d.underlying.interpretation.complex x y)) :
    ∃ b, compatibleEvaluationMap.Corresponds (d.forgetfulLabels.labelAction.closedTerm x) (d.forgetfulLabels.labelAction.closedTerm y)
      (d.underlying.bundledHom (s := s) x y z) b ∧ HEq b
      (e.underlying.chooseOppositeBundledHom r (w.closedTerm x) (w.closedTerm y) (GrassmannH.map (unrestrictedTransport.map (x := x) (y := y)) z))

structure TwistTransformation (A : UnderlyingTransformation d e r w) (K : TwistData d)
    (K' : TwistData e) (v : LabelAction g K.labels K'.labels) where
  underlying : SystemMap r g.move d.evaluator e.evaluator
  ambient : SystemMap r g.move K.twistDiagram.baseSystem K'.twistDiagram.baseSystem
  twisted : SystemMap r g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem
  lift_square : HEq (K.twistDiagram.lift.comp ambient) (underlying.comp K'.twistDiagram.lift)
  red_square : HEq (K.twistDiagram.reduction.comp ambient) (twisted.comp K'.twistDiagram.reduction)
  siteTransformation : g.compose doubled = doubled.compose u
  labelAction : HEq (v.compose K'.forgetLabels) (K.forgetLabels.compose w)
  comp_reduction : HEq (underlying.comp K'.forgetWeights) (K.forgetWeights.comp A.c)
  termMap : v.termMap.compose K'.forgetfulLabels.termMap = K.forgetfulLabels.termMap.compose w.termMap
  nCompatibleLabels : CompatibleLabels underlying v K.ordinaryLabels K'.ordinaryLabels
  twistedCompatibleLabels : CompatibleLabels twisted v K.twistedLabels K'.twistedLabels

namespace TwistTransformation
variable {A : UnderlyingTransformation d e r w} (p : TwistTransformation A K K' v)

lemma cross {S T S' T' : SectionSystem.{1} SiteContexts} {I : SiteContexts ⥤ SiteContexts}
    (l : SystemMap false (𝟭 _) S S') (r' : SystemMap false (𝟭 _) T T')
    (a : SystemMap r I S T) (b : SystemMap r I S' T')
    (h : HEq (l.comp b) (a.comp r'))
    {d : SiteContexts} (x : (S.dgFiber d).Obj) :
    imageVal b (imageVal l x) = imageVal r' (imageVal a x) := by
  rw [← imageVal_comp, ← imageVal_comp]
  have t {r s} (f : SystemMap r I S T') (g : SystemMap s I S T')
      (e : r = s) (h : HEq f g) : imageVal f x = imageVal g x := by
    cases e; cases h; rfl
  exact t (l.comp b) (a.comp r') (Bool.xor_comm ..) h

lemma ambientCompatibleLabels : CompatibleLabels p.ambient v K.ambientLabels K'.ambientLabels := by
  intro M s x
  have h :=
    cross K.twistDiagram.lift K'.twistDiagram.lift p.underlying p.ambient p.lift_square
      (K.ordinaryLabels.admitLabel x)
  rw [p.nCompatibleLabels] at h
  exact h

variable {a : EvaluationLift K} {b : EvaluationLift K'}
    {x y : ClosedTerm K.labels True s}

set_option maxHeartbeats 40000
lemma through [ExtensionPrinciple.{1, 1}]
    (t : CompatibleEvaluationMap a.twisted.toEvaluationData b.twisted.toEvaluationData p.twisted v)
    (n : CompatibleEvaluationMap a.ordinary.toEvaluationData b.ordinary.toEvaluationData
        p.underlying v)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (l : GrassmannH (K.ordinaryEvaluation.interpretation.complex x y))
    (m : GrassmannH ((K'.ordinaryEvaluation.chooseOpposite r).complex (v.closedTerm x)
          (v.closedTerm y)))
    {i : BundledGrassmannHom (categoryAt K.twistDiagram.twistSystem s)}
      {j : BundledGrassmannHom (categoryAt K'.twistDiagram.twistSystem (g.site s))}
    (pool : t.Corresponds x y i j)
    (ei : imageHom K.twistDiagram.reduction i = imageHom K.twistDiagram.lift
        (K.ordinaryEvaluation.bundledHom x y l))
    (ej : imageHom K'.twistDiagram.reduction j =
      imageHom K'.twistDiagram.lift (K'.ordinaryEvaluation.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y) m)) :
    n.Corresponds x y (K.ordinaryEvaluation.bundledHom x y l)
      (K'.ordinaryEvaluation.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y) m) := by
  obtain ⟨s, _⟩ := b.red
  obtain ⟨s', _⟩ := a.red
  obtain ⟨z, _⟩ := b.lift
  obtain ⟨z', _⟩ := a.lift
  obtain ⟨d₁⟩ :=
    compatibleEvaluationMap a.ambient.toEvaluationData b.ambient.toEvaluationData _ _
      p.ambientCompatibleLabels
  have h := (pool.east s b.red hx hy).relate (s'.comp d₁) hx hy
    rfl (Bool.xor_comm ..) p.red_square.symm HEq.rfl HEq.rfl
  have h := (CompatibleEvaluationMap.before a.red hx hy).mp h
  erw [ei, ej] at h
  have k := (CompatibleEvaluationMap.before (d := z') (e := d₁) a.lift hx hy).mpr h
  have k := k.relate (n.comp z) hx hy rfl (Bool.xor_comm ..) p.lift_square HEq.rfl HEq.rfl
  obtain ⟨l, r⟩ := chooseOppositeRoof r K'.ordinaryEvaluation _ _ m
  exact CompatibleEvaluationMap.lower_after k b.lift (K'.validTwist.dk _).1 hx hy rfl rfl l r

lemma imageHom_forgetWeights (K : TwistData d) (u : BundledGrassmannHom (categoryAt d.evaluator s)) :
    imageHom K.forgetWeights u = u :=
  BundledGrassmannHom.map_id _

lemma reducedArrow_eq
    (n : CompatibleEvaluationMap a.ordinary.toEvaluationData b.ordinary.toEvaluationData
        p.underlying v)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (l : GrassmannH (K.ordinaryEvaluation.interpretation.complex x y))
    (m : GrassmannH ((K'.ordinaryEvaluation.chooseOpposite r).complex (v.closedTerm x)
          (v.closedTerm y)))
    (h : n.Corresponds x y (K.ordinaryEvaluation.bundledHom x y l)
        (K'.ordinaryEvaluation.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y) m)) :
    HEq (K'.ordinaryEvaluation.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y) m)
      (e.underlying.chooseOppositeBundledHom r (w.closedTerm (K.forgetfulLabels.closedTerm x))
          (w.closedTerm (K.forgetfulLabels.closedTerm y))
        (GrassmannH.map (A.unrestrictedTransport.map (x:=K.forgetfulLabels.closedTerm x) (y:=K.forgetfulLabels.closedTerm y)) l)) := by
  obtain ⟨u, _⟩ := a.compatibleUnderlying
  obtain ⟨v₁, _⟩ := b.compatibleUnderlying
  obtain ⟨k, i, j⟩ :=
    A.shows (x := K.forgetfulLabels.closedTerm x) (y := K.forgetfulLabels.closedTerm y) l
  have q :
      (u.comp A.compatibleEvaluationMap).Corresponds x y (K.ordinaryEvaluation.bundledHom x y l)
        k := by
    apply (CompatibleEvaluationMap.before a.compatibleUnderlying hx hy).mpr
    rewrite [imageHom_forgetWeights]
    exact i
  have h := (h.east v₁ b.compatibleUnderlying hx hy).trace q hx hy p.siteTransformation
    (Bool.xor_comm ..) p.comp_reduction p.labelAction
  rewrite [imageHom_forgetWeights] at h
  exact h.trans j

end TwistTransformation

def reduction (a : EvaluationLift K) :
    RestrictedMap a.twisted.transport d.unrestrictedTransport K.forgetfulLabels.termMap :=
  ⟨_, a.compatibleReduction⟩

abbrev reductionAt (a : EvaluationLift K) (r : Bool) :=
  chooseOppositeMap r a.twistedEvaluation d.underlying (reduction a)

lemma reduction_commutes (a : EvaluationLift K) (x y : ClosedTerm K.labels True s)
    (z : GrassmannH (a.twistedEvaluation.interpretation.complex x y)) :
    imageHom K.twistDiagram.reduction (a.twistedEvaluation.bundledHom x y z) =
      imageHom K.twistDiagram.lift (K.ordinaryEvaluation.bundledHom x y
          (GrassmannH.map ((reduction a).map (x := x) (y := y)) z)) := by
  have e :
      (K.inclusion.map (x := x) (y := y)).comp ((reduction a).map (x := x) (y := y)) =
        a.reduce.map (x := x) (y := y) :=
    DFunLike.ext _ _ (fun t => a.twistModel.enter_reduceHom (x := x) (y := y) t)
  have h :=
    GrassmannH.map_comp (K.inclusion.map (x := x) (y := y)) ((reduction a).map (x := x) (y := y)) z
  rw [e] at h
  exact congrArg (K.ambientEvaluation.bundledHom x y) h

lemma exists_reduction (a : EvaluationLift K) (r : Bool) (x y : ClosedTerm K.labels True s)
    (z : GrassmannH ((a.twistedEvaluation.chooseOpposite r).complex x y)) :
    ∃ m, imageHom K.twistDiagram.reduction (a.twistedEvaluation.chooseOppositeBundledHom r x y z) =
      imageHom K.twistDiagram.lift (K.ordinaryEvaluation.chooseOppositeBundledHom r x y m) ∧
    K.ordinaryEvaluation.chooseOppositeBundledHom r x y m =
      d.underlying.chooseOppositeBundledHom r (a := s.forgetWeights)
        (K.forgetfulLabels.closedTerm x) (K.forgetfulLabels.closedTerm y)
        (GrassmannH.map ((reductionAt a r).map (x := x) (y := y)) z) := by
  cases r
  · exact ⟨_, reduction_commutes a x y z, rfl⟩
  · exact ⟨_, reduction_commutes a y x z, rfl⟩

namespace TwistTransformation
variable {A : UnderlyingTransformation d e r w} (p : TwistTransformation A K K' v)
variable {a : EvaluationLift K} {b : EvaluationLift K'}
    {x y : ClosedTerm K.labels True s}

lemma balance [ExtensionPrinciple.{1, 1}]
    (t : CompatibleEvaluationMap a.twisted.toEvaluationData b.twisted.toEvaluationData p.twisted v)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (z : GrassmannH (a.twistedEvaluation.interpretation.complex x y))
    (z' : GrassmannH ((b.twistedEvaluation.chooseOpposite r).complex (v.closedTerm x)
          (v.closedTerm y)))
    (h : t.Corresponds x y (a.twistedEvaluation.bundledHom x y z)
        (b.twistedEvaluation.chooseOppositeBundledHom r (v.closedTerm x) (v.closedTerm y) z')) :
    let z₁ := GrassmannH.map ((reductionAt b r).map (x := v.closedTerm x) (y := v.closedTerm y)) z'
    let z₂ := GrassmannH.map
      (A.unrestrictedTransport.map (x := K.forgetfulLabels.closedTerm x)
          (y := K.forgetfulLabels.closedTerm y))
      (GrassmannH.map ((reduction a).map (x := x) (y := y)) z)
    HEq (e.underlying.chooseOppositeBundledHom r _ _ z₁)
      (e.underlying.chooseOppositeBundledHom r _ _ z₂) := by
  obtain ⟨m, k, j⟩ := exists_reduction b r _ _ z'
  obtain ⟨n⟩ :=
    compatibleEvaluationMap a.ordinary.toEvaluationData b.ordinary.toEvaluationData _ _
      p.nCompatibleLabels
  exact (heq_of_eq j.symm).trans
    (p.reducedArrow_eq n hx hy _ _ (p.through t n hx hy _ _ h (reduction_commutes a x y z) k))

lemma square [ExtensionPrinciple.{1, 1}]
    (t : CompatibleEvaluationMap a.twisted.toEvaluationData b.twisted.toEvaluationData p.twisted v)
    (R : RestrictedHomMap a.twistedEvaluation.interpretation (b.twistedEvaluation.chooseOpposite r)
        v.termMap True)
    (h : t.toEvaluationTransformation.Conjugates R)
    (k : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) (hk : k.HasFiniteFibers True) :
    HEq ((reductionAt b r).mapArrow (R.mapArrow k)) (A.unrestrictedTransport.mapArrow
        ((reduction a).mapArrow k)) := by
  refine reflects r e.underlying p.termMap k.src k.tgt
    ((reductionAt b r).map.comp (R.map (x := k.src) (y := k.tgt)))
    (A.unrestrictedTransport.map.comp ((reduction a).map (x := k.src) (y := k.tgt))) ?_ k.val
  intro z
  rw [GrassmannH.map_comp, GrassmannH.map_comp]
  exact p.balance t hk.1 hk.2 z _ (h hk.1 hk.2 z)

end TwistTransformation

structure LiftedTransformation (A : UnderlyingTransformation d e r w) (a : EvaluationLift K)
    (b : EvaluationLift K')
    (c : SystemMap r g.move K.twistDiagram.twistSystem K'.twistDiagram.twistSystem)
    (v : LabelAction g K.labels K'.labels) where
  compatibleEvaluationMap : CompatibleEvaluationMap a.twisted.toEvaluationData b.twisted.toEvaluationData c v
  inducedMap : RestrictedMap a.twisted.transport (chooseOppositeTransport r b.twistedEvaluation b.twisted.transport) v.termMap
  conjugates : compatibleEvaluationMap.toEvaluationTransformation.Conjugates (inducedMap.interpretationMap.restrictedHomMap True)
  commutesWithReduction {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (u : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) :
    HEq ((reductionAt b r).mapArrow (inducedMap.mapArrow u)) (A.unrestrictedTransport.mapArrow ((reduction a).mapArrow u))

lemma TwistTransformation.sampler [ExtensionPrinciple.{1, 1}]
    {A : UnderlyingTransformation d e r w} (p : TwistTransformation A K K' v)
    (a : EvaluationLift K) (b : EvaluationLift K') :
    ∃ (d : CompatibleEvaluationMap a.twisted.toEvaluationData b.twisted.toEvaluationData p.twisted
        v)
      (R : RestrictedMap (hasFiniteFibersTransportData a.twisted.transport)
          (hasFiniteFibersTransportData (chooseOppositeTransport r b.twistedEvaluation
              b.twisted.transport)) v.termMap),
      d.toEvaluationTransformation.Conjugates R.toRestrictedHomMap := by
  obtain ⟨d⟩ :=
    compatibleEvaluationMap a.twisted.toEvaluationData b.twisted.toEvaluationData _ _
      p.twistedCompatibleLabels
  obtain ⟨r, h⟩ := d.toEvaluationTransformation.has_conjugate
  unfold hasFiniteFibersTransportData
  rw [chooseOppositeTransport_true]
  exact ⟨d, ⟨r, ExtensionPrinciple.action K.twistedFaces a.twisted.apt b.twisted.apt _ _ h⟩, h⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
