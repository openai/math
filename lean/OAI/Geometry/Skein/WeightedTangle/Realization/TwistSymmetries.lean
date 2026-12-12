import OAI.Geometry.Skein.WeightedTangle.Realization.BareNaturality
import OAI.Geometry.Skein.WeightedTangle.Realization.InducedTransport

/-!
Changes of scale and reflection lift to the graded twist, together with its integral retraction and
enhanced constants.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved BareComparison
  BareComparison.PartialComparison

variable {F G : GlobalDiagram .bare} {d : MoritaRealization G} {K : TwistData d}

lemma TwistData.works (K : TwistData d) : TrivialWithoutPorts K.twistDiagram :=
  ⟨K.validTwist, fun _ => K.trivialWithoutPorts⟩

lemma forgetWeight (k : ForgetfulLabels X Y) (x : DecoratedTangle b) :
    k.closedTerm (ClosedTerm.weightZero X x) = .weightZero Y x := by
  rw [ClosedTerm.weightZero, k.of, RegularTangle.forgetWeights, RegularTangle.all_weightZero]

lemma BaseEvaluations.comparisonIso (r : BaseEvaluations K) (x : DecoratedTangle b) :
    bareValue r.ordinary.opIso x = d.β x := by
  have h := r.compatibleUnderlying.opIso (constantSweep voidInputContext _ (finite_at_weightZero x))
    (x := fun i => Fin.elim0 i) (e := blankEntry d.evaluator voidInputContext)
    (u := fun i => Fin.elim0 i) nilUp
  have lhs : mapOrOpposite K.forgetWeights (bareValue r.ordinary.opIso x) = _ :=
    BundledGrassmannHom.map_id _
  refine lhs.symm.trans (h.trans (d.opIso_β x _ _ ?_ _ _))
  rw [← K.forgetLabels.closedTerm_join, constantSweep_join]
  exact (congrArg d.forgetfulLabels.closedTerm (Twisting.forgetWeight K.forgetfulLabels x)).trans
    (Twisting.forgetWeight _ _)

universe w'

lemma PreservesEvaluation.file {T : SectionSystem.{w'} SiteContexts} {D : TermEvaluation T X}
    {n : LabelAssignment S X} {m : LabelAssignment T X}
    {a : EvaluationData n E} {c : EvaluationData m D} {f : SystemMap false (𝟭 _) S T}
    (h : PreservesEvaluation a c f (.id X))
    (x : DecoratedTangle b) :
    (bareValue a.opIso x).map (f.app _) = bareValue c.opIso x :=
  (h.opIso (constantSweep voidInputContext _ (finite_at_weightZero x))
    (x := fun i => Fin.elim0 i) (e := blankEntry S voidInputContext)
    (u := fun i => Fin.elim0 i) nilUp).trans (opIso_constantSweep ..)

namespace EvaluationLift
variable (r : EvaluationLift K)

lemma reduceHom_bareValue (x : DecoratedTangle b) :
    (bareValue r.twisted.opIso x).map (K.twistDiagram.reduction.app _) =
      (d.β x).map (K.twistDiagram.entry (oneSite (.weightZero b ⟨x⟩))) := by
  rw [r.red.file, ← r.comparisonIso]
  exact (r.lift.file x).symm

end EvaluationLift

lemma image_test {A : DGCat} {x y : A.Obj} {u v : BarGluing.DGHom A x y} {D : DGCat}
    (f : A ⟶ D) (inj : Injective (pass f (x := x) (y := y)))
    (e : ∀ i, (Coefficients.put u i).map f = (Coefficients.put v i).map f) :
    u = v :=
  inj (Coefficients.put_test fun i => by rw [← Coefficients.put_run, ← Coefficients.put_run]; exact e i)

lemma test_after {A : DGCat} (f : categoryAt S s ⟶ A)
    (inj : ∀ x y, Injective (pass f (x := x) (y := y)))
    {u v : WeightedTangle.Arrow E.interpretation s}
    (p : u.src = v.src) (q : u.tgt = v.tgt)
    (e : ∀ i, (Coefficients.functorialAction u i).map f = (Coefficients.functorialAction v i).map
        f) : u = v := by
  cases u; cases v; cases p; cases q
  exact congrArg _ (image_test f (inj _ _) e)

section

variable {A : OrdinaryTheory} {G : BareTheory} {C : Interpretation X}
variable {R : DenseEmbedding G A} {T : TwistedTheory A} {W : FunctorialAction C}

abbrev ConstantHomMaps (G : BareTheory) (C : Interpretation X) :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
    {x y : DecoratedTangle s},
    Morita.CohomologyMap ((G.dg s).homComplex x y) (C.complex (ClosedTerm.weightZero X x)
        (ClosedTerm.weightZero X y))

def ReducesToEmbedding (R : DenseEmbedding G A) {F : TermMap X A.labels True}
    (p : InterpretationMap C A.interpretation F) (cst : ConstantHomMaps G C) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
    (u : (G.dg s).cohomHom x y),
    HEq (R.mapArrow u) (A.interpretation.arrow _ _ (p.map (cst u)))

structure ConstantIdentities (D : Transport W True) (cst : ConstantHomMaps G C) : Prop where
  one {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    cst ((G.dg s).one x) = C.one _
  mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y z : DecoratedTangle s} (u : (G.dg s).cohomHom y z) (v : (G.dg s).cohomHom x y) :
    cst (u ⋄ v) = cst u ⋄ cst v
  move {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (s p)}
      (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P) (u : (G.dg (s p)).cohomHom (x p) (y p)) :
    cst (G.move a b p q u) =
      D.move (.weightZero X a p q) (.weightZero X b p q) (cst u)
  push {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : PhasedTangle.Unary t s)
      (big : NondegenerateInputs (fun _ : Unit => N) M) {x y : DecoratedTangle t} (u : (G.dg t).cohomHom x y) :
    W.applyContext (Term.weightZero X (fun _ => ⟨x⟩) ⟨p.insert (fun _ => x)⟩ p big)
      (C.arrow _ _ (cst u)) =
    C.arrow _ _ (cst ((G.unary p).mapCohomology u))

def integralConstantsOfLifts (cst : ConstantHomMaps G T.integral)
    (a : ReducesToEmbedding R T.reduction cst) (b : ConstantIdentities (T.transport false) cst) :
    IntegralConstants R T where
  const := cst
  reduceHom u := eq_of_heq (a u)
  one := b.one
  mul := b.mul
  move := b.move
  push := b.push

end

lemma constants_functorial (σ : IsLocal F)
    {f : BareToWeighted F S} (r : f.DefinedWithoutPorts)
    {q : OperationEvaluation E True} {D : RestrictedTransport E.interpretation False}
    (apt : q.Apt (hasFiniteFibersTransportData D)) :
    ConstantIdentities (G := bareTheory σ) D.transport (mapHom r q) where
  one := mapHom_one r q
  mul := mapHom_mul r q
  move a b p q u := (move_mapHom r a b σ apt p q u).symm
  push p big x y u :=
    push_mapHom ⟨x⟩ ⟨BareComparison.applyOp p x⟩ p big (x := x) (y := y) r σ apt.valid u

variable (i : F ⟶ G)

lemma TwistData.reduceHom_ray (K : TwistData d)
    (s : WeightedTangle.Site M) (h : s.count = 0) :
    (twistedComparison i K.works).composite s (twistedComparison_ready i K.works _
        (hasNoPorts_oneSite h)) ≫
      K.twistDiagram.reduction.app _ =
      (inducedFunctor i s.boundary ≫ actualInclusion G s.boundary) ≫ K.twistDiagram.entry
        (oneSite s) := by
  rw [inducedFunctor_actualInclusion]
  rfl

namespace EvaluationLift
variable (r : EvaluationLift K)

abbrev constantMap {x y : DecoratedTangle b} :
    Morita.CohomologyMap ((actual F b).homComplex x y)
      (r.twistedEvaluation.interpretation.complex (ClosedTerm.weightZero K.labels x)
          (ClosedTerm.weightZero K.labels y)) :=
  mapHom (twistedComparison_ready i K.works) r.twisted.opIso

lemma reduceHom_image {x y : ClosedTerm K.labels True s}
    (u : r.twistedEvaluation.interpretation.homology x y) (j) :
    (Coefficients.put (A := (categoryAt K.twistDiagram.twistSystem s))
        (x := r.twistedEvaluation.eval x) (y := r.twistedEvaluation.eval y) u j).map
        (K.twistDiagram.reduction.app _) =
      (Coefficients.put (A := categoryAt d.evaluator s)
        (x:=K.ordinaryEvaluation.eval x) (y:=K.ordinaryEvaluation.eval y) (r.twistModel.reduceHom u) j).map (K.twistDiagram.entry _) := by
  rw [Coefficients.put_run, Coefficients.put_run]
  exact congrArg (fun v => Coefficients.put v j) (r.twistModel.enter_reduceHom u).symm

variable (σ : IsLocal F) (ki : ∀ j, DGCat.MoritaEquivalence (i.app j))

lemma reduceHom_constantMap :
    ReducesToEmbedding (d.denseEmbedding σ i ki) r.twistModel.reduction
      (mapHom (twistedComparison_ready i K.works) r.twisted.opIso) := by
  intro M b x y u
  apply heq_of_eq
  let f := K.twistDiagram.entry (oneSite (.weightZero b ⟨x⟩))
  refine test_after (E := d.underlying) f
    (fun _ _ => (K.potentialModel.enter_bij _ _ _).1)
    (Twisting.forgetWeight _ _).symm (Twisting.forgetWeight _ _).symm ?_
  intro j
  have a := d.naturality σ i ki (x := x) (y := y) (Grassmann.monomial j u)
  erw [GrassmannH.map_monomial] at a
  have c := (mapHom_dot (twistedComparison_ready i K.works) r.twisted.opIso u j).pushforward
    (K.twistDiagram.reduction.app _)
  rw [r.reduceHom_bareValue, r.reduceHom_bareValue, rightBundledHom,
    ← BundledGrassmannHom.map_comp, K.reduceHom_ray i _ rfl, BundledGrassmannHom.map_comp] at c
  exact ((a.pushforward f).unique_bottom c ((d.isoFromTo_β x).run f).invertible).trans
    (r.reduceHom_image (constantMap i r u) j)

end EvaluationLift

namespace LocalizedEvaluation
variable (r : LocalizedEvaluation K) (σ : IsLocal F)
  (ki : ∀ j, DGCat.MoritaEquivalence (i.app j))

def integralConstants : IntegralConstants (d.denseEmbedding σ i ki) r.theory :=
  integralConstantsOfLifts _ (r.reduceHom_constantMap i σ ki)
    (constants_functorial σ (twistedComparison_ready i K.works) r.twisted.apt)

lemma integral_arrow_const {x y : DecoratedTangle b} (u : (actual F b).cohomHom x y) :
    r.theory.integral.arrow _ _ ((r.integralConstants i σ ki).const u) =
      integralArrow i K.works r.twisted.opIso u :=
  rfl

end LocalizedEvaluation

lemma EvaluationLift.monochrome (r : EvaluationLift K) (x : DecoratedTangle b) :
    ∃ a, (r.twistModel.integral.category (.weightZero b ⟨x⟩)).Isomorphic
      (r.twistModel.value (ClosedTerm.weightZero K.labels x))
      (Potential.bare (r.twistModel.zero_of_noPorts _ rfl) a) := by
  have k := (twistedComparison (𝟙 G) K.works).image r.twisted.opIso x
    ((twistedComparison_ready (𝟙 G) K.works).weightZero x)
  exact ⟨_, ⟨k.symm.iso⟩⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

open OAI.CategoryTheory.StrictBar OAI.CategoryTheory.BigradedDG
variable {a : EvaluationLift K}

def HorizontalEnd (K : TwistData d) (x : ClosedTerm K.labels True s) :=
  ConcentratedCohomology (K.ordinaryEvaluation.interpretation.complex x x)

lemma horizontal_naturality {X Y : Cochain} (f : Morita.CohomologyMap X Y) (h : Bijective f)
    (p : ConcentratedCohomology Y) : ConcentratedCohomology X := by
  intro d w u g
  exact h.injective ((p d w _ (f.map_degree g)).trans (map_zero _).symm)

lemma horizontal_push {X Y : Cochain} (f : Morita.CohomologyMap X Y) (h : Bijective f) :
    ConcentratedCohomology X → ConcentratedCohomology Y :=
  horizontal_naturality _ (f.inv_bijective h)

lemma HorizontallyLiftable.horizontalEnd {x : ClosedTerm K.labels True s}
    (h : HorizontallyLiftable K x) :
    HorizontalEnd K x :=
  horizontal_naturality _ (K.inclusion_resolvedTangle x x) h.1

lemma HorizontalEnd.high {x : ClosedTerm K.labels True s} (p : HorizontalEnd K x) :
    ConcentratedCohomology (K.ambientEvaluation.interpretation.complex x x) :=
  horizontal_push _ (K.inclusion_resolvedTangle x x) p

lemma HorizontalEnd.precise {x y : ClosedTerm K.labels True s} (a : EvaluationLift K)
    (h : HorizontalEnd K x ∨ HorizontalEnd K y)
    (j : K.ordinaryEvaluation.interpretation.iso x y) :
    ∃! i : a.twistedEvaluation.interpretation.iso x y, (reduction a).map i.val = j.val := by
  have p : HorizontalEnd K x := h.elim id (fun p => stayHorizontal p j.symm)
  obtain ⟨i, l, u⟩ := a.toTwistAssignment.existsUnique_isoLift p.high (carryIso K.inclusion j)
  have iff (z : a.twistedEvaluation.interpretation.iso x y) :
      a.reduce.map z.val = K.inclusion.map j.val ↔ (reduction a).map z.val = j.val := by
    have e : K.inclusion.map (x := x) (y := y) ((reduction a).map z.val) = a.reduce.map z.val :=
      a.twistModel.enter_reduceHom (x := x) (y := y) z.val
    rw [← e]
    exact (K.inclusion_resolvedTangle x y).injective.eq_iff
  exact ⟨i, (iff i).mp l, fun k a => u k ((iff k).mpr a)⟩

namespace Side

variable {S : Morita.BundledCategory} {x y : S}

lemma mul {x y z : S} (u : S.cohomology x y) (v : S.cohomology y z) (gu : Morita.Homogeneous 0 u)
    (gv : Morita.Homogeneous 0 v) :
    S.underlying.op.mul u v = v ⋄ u := by rw [op_mul gv gu]; simp

def twist (i : S.Iso x y) : S.op.Iso y x where
  val := i.val
  inv := i.inv
  degree := i.degree
  inv_degree := i.inv_degree
  inverse_laws := ⟨(mul _ _ i.degree i.inv_degree).trans i.inverse_laws.2,
    (mul _ _ i.inv_degree i.degree).trans i.inverse_laws.1⟩

def untwist (i : S.op.Iso y x) : S.Iso x y where
  val := i.val
  inv := i.inv
  degree := i.degree
  inv_degree := i.inv_degree
  inverse_laws := ⟨(mul (S := S) i.inv i.val i.inv_degree i.degree).symm.trans i.inverse_laws.2,
    (mul (S := S) i.val i.inv i.degree i.inv_degree).symm.trans i.inverse_laws.1⟩

end Side

def LiftsIsosUniquely {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {v : TermMap X Y True}
    (p : RestrictedHomMap C E v False) (x y : ClosedTerm X True s) :=
  ∀ j : E.iso (v.mapRegular x) (v.mapRegular y), ∃! i : C.iso x y, p.map i.val = j.val

lemma LiftsIsosUniquely.op {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {v : TermMap X Y True}
    {p : RestrictedHomMap C E v False} {x y : ClosedTerm X True s} (h : LiftsIsosUniquely p x y) :
    LiftsIsosUniquely p.op y x := by
  intro j
  obtain ⟨i, r, u⟩ := h (Side.untwist j)
  exact ⟨Side.twist i, r, fun k g => congrArg Side.twist (u (Side.untwist k) g)⟩

lemma HorizontalEnd.liftsIsosUniquely {x y : ClosedTerm K.labels True s} (h : HorizontalEnd K y)
    (r : Bool) (a : EvaluationLift K) :
    LiftsIsosUniquely (reductionAt a r).toRestrictedHomMap x y := by
  cases r
  · exact HorizontalEnd.precise a (.inr h)
  · exact LiftsIsosUniquely.op (p := (reduction a).toRestrictedHomMap)
      (HorizontalEnd.precise a (.inl h))

lemma HorizontalEnd.label {z : RegularTangle s} (h : HorizontalEnd K (.of _ z))
    (l : LabelMap K'.labels K.labels) :
    HorizontalEnd K (l.labelAction.termMap.mapRegular (.of _ z)) := by
  have e : l.labelAction.termMap.mapRegular (.of _ z) = ClosedTerm.of K.labels z := l.of z
  rw [e]; exact h

lemma chooseOpposite_horizontal {S : SectionSystem.{w} SiteContexts} {X : Labels}
    (E : TermEvaluation S X) (r : Bool) (x : ClosedTerm X True s)
    (h : ConcentratedCohomology ((E.chooseOpposite r).complex x x)) : ConcentratedCohomology
      (E.interpretation.complex x x) := by
  cases r <;> exact h

lemma TwistTransformation.horizontalEnd {A : UnderlyingTransformation d e r w}
    (p : TwistTransformation A K K' v)
    {x : ClosedTerm K.labels True s} (h : HorizontalEnd K x)
    (f : Bijective (A.unrestrictedTransport.map (x := K.forgetfulLabels.termMap.mapRegular x)
          (y := K.forgetfulLabels.termMap.mapRegular x))) :
    HorizontalEnd K' (v.termMap.mapRegular x) := by
  let seat := fun F : TermMap K.labels e.labelFamily True =>
    ConcentratedCohomology (e.underlying.interpretation.complex (F.mapRegular x) (F.mapRegular x))
  change seat (v.termMap.compose K'.forgetfulLabels.termMap)
  rw [p.termMap]
  exact chooseOpposite_horizontal e.underlying r (w.termMap.mapRegular
      (K.forgetfulLabels.termMap.mapRegular x))
    (horizontal_push _ f h)

namespace TwistMaps

lemma bijective_reflection {m : Mirror G} {c : SystemMap true
      (SiteTransformation.minus.compose .forgetWeights).move d.evaluator d.evaluator}
    (l : OppositeEquivalence d m c) (x y : ClosedTerm d.labelFamily True s) :
    Bijective ((reflectionTransformation l).unrestrictedTransport.map (x := x) (y := y)) := by
  let t := m.component (project.totalMap.obj (oneSite s))
  have q : LiftedTransformation.Square (l.comparisonIso y).iso (l.comparisonIso x).iso
      (mapOnHomology t (x := d.underlying.eval x) (y := d.underlying.eval y)) (l.transportMap.map (x := x) (y := y)) :=
    (square_iff_natural (l.comparisonIso y) (l.comparisonIso x)
      (mapOnHomology t (x := d.underlying.eval x) (y := d.underlying.eval y)) (l.transportMap.map (x := x) (y := y))).mp
      (l.naturality (x := x) (y := y))
  have b := LiftedTransformation.Square.bij q
    ((quasi_iff_total _).mp ((DGCat.dk_iso t).1 _ _))
  exact b

lemma idTransformation_bij (d : MoritaRealization G) (x y : ClosedTerm d.labelFamily True s) :
    Bijective ((idTransformation d).unrestrictedTransport.map (x := x) (y := y)) :=
  bijective_id

end TwistMaps

lemma fixes_bundled {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {v : TermMap X Y True}
    {p : RestrictedHomMap C E v False} {x y : ClosedTerm X True s} (h : LiftsIsosUniquely p x y)
    {w : TermMap X X True} (e : w = TermMap.id X True) (r : RestrictedHomMap C C w False)
    (z : C.iso x y)
    (k : HEq (p.mapArrow (r.mapArrow (C.arrow x y z.val))) (p.mapArrow (C.arrow x y z.val))) :
    HEq (r.mapArrow (C.arrow x y z.val)) (C.arrow x y z.val) := by
  subst w
  let v : C.iso x y := carryIso r.interpretationMap z
  have i : p.map v.val = p.map z.val := E.arrow_injective _ _ (eq_of_heq k)
  have e : v = z := (h (carryIso p.interpretationMap z)).unique i rfl
  exact heq_of_eq (congrArg (fun z : C.iso x y => C.arrow x y z.val) e)

namespace InducedMap
open TwistMaps

variable {a : EvaluationLift K} {b : EvaluationLift K'}
    {u : G ⟶ H} {v : H ⟶ G}
    {f : TwistedMap K K'} {g : TwistedMap K' K}

lemma pin (p : InducedMap a b u f) (q : InducedMap b a v g) (i : SplitsMap f g)
    {x y : ClosedTerm K.labels True s} (h : HorizontalEnd K y)
      (z : a.twistedEvaluation.interpretation.iso x y) :
    q.twisted.inducedMap.mapArrow (p.twisted.inducedMap.mapArrow
        (a.twistedEvaluation.interpretation.arrow x y z.val)) =
      a.twistedEvaluation.interpretation.arrow x y z.val :=
  eq_of_heq (fixes_bundled (h.liftsIsosUniquely false a) i.termMap
    (PullbackAction.set p.twisted.inducedMap q.twisted.inducedMap).toRestrictedHomMap z (heq_of_eq (p.remains q i _)))

end InducedMap

variable {X Y : Labels} {C : Interpretation X} {E : Interpretation Y} {l : LabelMap X Y}
  {s : Site M}

lemma surjective_on_tangles (R : InterpretationMap C E (l.relabel True))
    (ff : ∀ x y : ClosedTerm X True s, Bijective (R.map (x := x) (y := y)))
    (x y : RegularTangle s) (u : E.homology (.of _ x) (.of _ y)) :
    ∃ z : WeightedTangle.Arrow C s, R.mapArrow z = E.arrow (.of _ x) (.of _ y) u := by
  have i (x y : ClosedTerm X True s)
      (v : E.homology (l.apply x) (l.apply y)) :
      ∃ z : WeightedTangle.Arrow C s, R.mapArrow z = E.arrow (l.apply x) (l.apply y) v := by
    obtain ⟨w, e⟩ := (ff x y).surjective v
    exact ⟨C.arrow x y w, congrArg _ e⟩
  have h := i (.of _ x) (.of _ y)
  rw [l.of, l.of] at h
  exact h u

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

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

open Subdivision TwistMaps

def ArcsLiftable (K : TwistData d) : Prop :=
  ∀ c : NonzeroWeight, HorizontallyLiftable K (.of _ (Subdivision.arc c))

structure ArcTheory (K : TwistData d) extends LocalizedEvaluation K where
  regular : ArcsLiftable K

class TwistRealizationPrinciple where
  arcRealization {G : GlobalDiagram .bare} {d : MoritaRealization G} (K : TwistData d) : ArcsLiftable K → ArcTheory K
  across {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}
    {K : TwistData d} {K' : TwistData e} {r : Bool}
    {u g : SiteTransformation} {w : LabelAction u d.labelFamily e.labelFamily} {v : LabelAction g K.labels K'.labels}
    {A : UnderlyingTransformation d e r w} (p : TwistTransformation A K K' v)
    (a : ArcTheory K) (b : ArcTheory K')
    (h : ∀ c, HorizontalEnd K' (v.closedTerm (.of _ (Subdivision.arc c)))) :
    LiftedTransformation A a.toEvaluationLift b.toEvaluationLift p.twisted v
  flip {G H : GlobalDiagram .bare} {d : MoritaRealization G} {e : MoritaRealization H}
    {K : TwistData d} {K' : TwistData e}
    {a : ArcTheory K} {b : ArcTheory K'} {u : G ⟶ H} {v : H ⟶ G}
    {f : TwistedMap K K'} {g : TwistedMap K' K}
    (p : InducedMap a.toEvaluationLift b.toEvaluationLift u f) (q : InducedMap b.toEvaluationLift a.toEvaluationLift v g)
    (i : SplitsMap f g)
    {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (z : WeightedTangle.Arrow a.twistedEvaluation.interpretation s) :
    q.twisted.inducedMap.mapArrow (p.twisted.inducedMap.mapArrow z) = z

variable {K : TwistData d} {K' : TwistData e}

set_option maxHeartbeats 30000 in

structure RescalingLift (a : LocalizedEvaluation K) (k : ℝ) (h : 0 < k) (ζ : ℂˣ) where
  f : TwistedScaling k h ζ K
  aligned (x : SiteContexts) : f.sourceMap.app x = 𝟙 _
  arc : LiftedTransformation (idTransformation d) a.toEvaluationLift a.toEvaluationLift f.twistMap (key f).labelAction

set_option maxHeartbeats 30000 in

structure ReflectionLift (a : LocalizedEvaluation K) (m : Mirror G) where
  f : TwistedOpposite K
  aligned (x : SiteContexts) : f.sourceMap.app x = m.component (project.totalMap.obj x)
  c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move d.evaluator d.evaluator
  l : OppositeEquivalence d m c
  arc : LiftedTransformation (reflectionTransformation l) a.toEvaluationLift a.toEvaluationLift f.twistMap (oppositeLabels f).labelAction

namespace ArcTheory

variable [TwistRealizationPrinciple]

def inducedMap (a : ArcTheory K) (b : ArcTheory K')
    (u : G ⟶ H) (f : TwistedMap K K') (l : OrdinaryComparison d e u f.sourceMap)
      (n : PreservesSplitting f.sourceMap) :
    InducedMap a.toEvaluationLift b.toEvaluationLift u f :=
  ⟨l, TwistRealizationPrinciple.across (mapTransformation f l n) a b
      fun c => (b.regular c).horizontalEnd.label _⟩

def rescalingLift (a : ArcTheory K) {k : ℝ} {h : 0 < k} {ζ : ℂˣ} (f : TwistedScaling k h ζ K)
    (n : PreservesSplitting f.sourceMap) (i : ∀ x, f.sourceMap.app x = 𝟙 _) :
      RescalingLift a.toLocalizedEvaluation k h ζ :=
  ⟨f, i, TwistRealizationPrinciple.across (scaleTransformation f n i) a a fun c =>
    (scaleTransformation f n i).horizontalEnd (x := ClosedTerm.of _ (Subdivision.arc c)) (a.regular c).horizontalEnd (idTransformation_bij d _ _)⟩

def reflectionLift (a : ArcTheory K) (m : Mirror G) (f : TwistedOpposite K)
    (n : PreservesSplitting f.sourceMap)
    (i : ∀ x, f.sourceMap.app x = m.component (project.totalMap.obj x))
    {c : SystemMap true (SiteTransformation.minus.compose .forgetWeights).move d.evaluator
        d.evaluator}
    (l : OppositeEquivalence d m c) (n' : PreservesSplitting c) :
      ReflectionLift a.toLocalizedEvaluation m :=
  ⟨f, i, c, l, TwistRealizationPrinciple.across (TwistMaps.reflectionLift l n' f n i) a a fun c =>
    (TwistMaps.reflectionLift l n' f n i).horizontalEnd (x := ClosedTerm.of _ (Subdivision.arc c))
      (a.regular c).horizontalEnd (bijective_reflection l _ _)⟩

end ArcTheory

open OAI.CategoryTheory.WeightedDiagram

section
variable {u : G ⟶ H} {v : H ⟶ G} {k : H ⟶ H}

lemma entry_ff (t : PureWeights u v k) (e : u ≫ v = 𝟙 _)
    {x : UnmarkedIndex} (h : arity x = 1) : DGCat.QuasiFullyFaithful (u.app x) := by
  have j : DGCat.QuasiFullyFaithful (u.app x ≫ v.app x) := by
    change DGCat.QuasiFullyFaithful ((u ≫ v).app x)
    rw [e]
    exact fun _ _ => Algebra.BigradedComplex.CochainMap.quasiIso_id _
  intro z w
  exact (WeakEq.left (f := DGCat.on (u.app x) rfl rfl) (g := DGCat.on (v.app x) rfl rfl)
    (t.quasiOfLe h (t.zeroSection h z) (t.zeroSection h w) le_rfl)).mp (j z w)

end

set_option maxHeartbeats 30000 in
/-- Complete integral weight data. -/
structure RetractionLift (a : ArcTheory K) (b : ArcTheory K') where
  u : G ⟶ H
  v : Bool → (H ⟶ G)
  projection : H ⟶ H
  sectioned : u ≫ v true = 𝟙 _
  weights : PureWeights u (v true) projection
  push : TwistedMap K K'
  pull : Bool → TwistedMap K' K
  liftProjection : TwistedMap K' K'
  up : InducedMap a.toEvaluationLift b.toEvaluationLift u push
  down (i) : InducedMap b.toEvaluationLift a.toEvaluationLift (v i) (pull i)
  inducedProjection : InducedMap b.toEvaluationLift b.toEvaluationLift projection liftProjection
  splitsMap (i) : SplitsMap push (pull i)
  cancel_underlying : liftProjection.sourceMap.comp (pull true).sourceMap = (pull false).sourceMap
  cancel_t : liftProjection.twistMap.comp (pull true).twistMap = (pull false).twistMap

namespace ArcTheory

variable (a : ArcTheory K) (b : ArcTheory K') {u : G ⟶ H} {f : TwistedMap K K'}

lemma keeps {u' : InducedMap a.toEvaluationLift b.toEvaluationLift u f} :
    PreservesPower (T := a.theory) (U := b.theory) u'.twisted.inducedMap.transportMap := by
  intro M s x m hm
  refine (u'.twisted.map_power a.labelSurjective m hm 1 (fun z => ?_) x).trans (one_smul _ _)
  exact (TwistMaps.twistedMapAllowedPole f _ m hm z).trans (one_smul ℂ _).symm

def laurentMap (l : InducedMap a.toEvaluationLift b.toEvaluationLift u f) :
    IntegralMap a.theory b.theory :=
  ⟨labels f, l.twisted.inducedMap.transportMap, a.keeps b⟩

end ArcTheory

namespace RetractionLift

variable {a : ArcTheory K} {b : ArcTheory K'} (o : RetractionLift a b)

lemma tight (x y : ClosedTerm K.labels True s) :
    Bijective (o.up.twisted.inducedMap.map (x := x) (y := y)) :=
  o.up.twisted.bijective a.labelSurjective (TwistMaps.twistedMap_clear _ _ (by
    rw [o.up.ordinary.aligned]
    exact entry_ff o.weights o.sectioned (arityOneSite s))) x y

abbrev theoryMap : TheoryMap e.theory d.theory := (o.down true).ordinary.theoryMap

abbrev weightGrading : WeightGrading o.theoryMap := (o.down true).ordinary.weightGrading o.weights

variable [TwistRealizationPrinciple]

lemma agrees (x y : RegularTangle s) (u : b.twistedEvaluation.interpretation.homology (.of _ x)
      (.of _ y)) :
    (o.down true).twisted.inducedMap.mapArrow (b.twistedEvaluation.interpretation.arrow (.of _ x)
        (.of _ y) u) =
      (o.down false).twisted.inducedMap.mapArrow (b.twistedEvaluation.interpretation.arrow (.of _ x)
          (.of _ y) u) := by
  obtain ⟨z, p⟩ := surjective_on_tangles o.up.twisted.inducedMap.interpretationMap o.tight x y u
  rw [← p]
  exact (TwistRealizationPrinciple.flip (a := a) (b := b) o.up (o.down true)
      (o.splitsMap true) z).trans
    (TwistRealizationPrinciple.flip (a := a) (b := b) o.up (o.down false) (o.splitsMap false) z).symm

def integralRetraction : IntegralRetraction a.theory b.theory o.weightGrading where
  down i := b.laurentMap a (o.down i)
  agree := o.agrees
  up := labels o.push
  cancel i := (o.splitsMap i).cancel
  join := (a.laurentMap b o.up).map
  keeps := (a.laurentMap b o.up).keeps
  sectioned i := TwistRealizationPrinciple.flip (a := a) (b := b) o.up (o.down i) (o.splitsMap i)
  «over» := (o.down true).over
  weightProjection := (o.down true).ordinary.weightProjection o.weights o.inducedProjection.ordinary
  off := b.laurentMap b o.inducedProjection
  overProjection := o.inducedProjection.over
  factor := factor o.cancel_underlying o.cancel_t

end RetractionLift

variable {a : LocalizedEvaluation K} {F : GlobalDiagram .bare}
  (σ : IsLocal F) (i : F ⟶ G) (ki : ∀ x, DGCat.MoritaEquivalence (i.app x))

def RescalingLift.regularRescaling {k : ℝ} {h : 0 < k} {ζ : ℂˣ} (j : RescalingLift a k h ζ)
    (e : (ζ : ℂ) = (k : ℂ)⁻¹) : IntegralRescaling (a.integralConstants i σ ki) k h where
  key := key j.f
  map := j.arc.inducedMap.transportMap
  inversePower x n hn := by
    refine (j.arc.map_power a.labelSurjective n hn _ (twistedScalingAllowedPole n hn j.f _) x).trans
      ?_
    rw [e, inv_zpow, zpow_neg]
    rfl
  reduceHom u := eq_of_heq (j.arc.commutesWithReduction u)
  const u := by
    rw [a.integral_arrow_const]
    exact BareComparison.Naturality.scale i K.works (k := key j.f) (q := a.twisted.opIso)
      j.aligned j.arc.conjugates u

def ReflectionLift.reflect {m : Mirror G} (j : ReflectionLift a m) (v : Mirror F)
    (h : v.Intertwines m i) :
    IntegralOpposite (a.integralConstants i σ ki) (mirrorFlip σ v) where
  minus := oppositeLabels j.f
  map := j.arc.inducedMap.transportMap
  inversePower x n hn := j.arc.op_map_power a.labelSurjective n hn (mirrorAllowedPole j.f _ n hn) x
  ff x y := j.arc.bijective a.labelSurjective (mirror_clear _ _ (by
    rw [j.aligned]
    exact (DGCat.dk_iso (m.component _)).1)) x y
  const u := by
    rw [a.integral_arrow_const, a.integral_arrow_const]
    exact BareComparison.Naturality.mirror i K.works σ h (k := oppositeLabels j.f)
      (q := a.twisted.opIso)
      j.aligned j.arc.conjugates u

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

/-! Enhanced arrow for the integral constants. -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting.LocalizedEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory BareComparison
  BareComparison.PartialComparison OAI.CategoryTheory.DG.SimplicialCurvature

variable {F G : GlobalDiagram .bare} {d : MoritaRealization G} {K : TwistData d}
variable (i : F ⟶ G) (r : LocalizedEvaluation K) (σ : IsLocal F)
  (ki : ∀ j, DGCat.MoritaEquivalence (i.app j))

def enhancedConstants : r.theory.EnhancedConstants (bareTheory σ)
    (fun u => (r.integralConstants i σ ki).const u) :=
  fun b h =>
    ⟨comparisonFunctor (twistedComparison_ready i K.works) r.twisted.opIso b h,
     fun u => comparisonFunctor_h (twistedComparison_ready i K.works) r.twisted.opIso u⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting.LocalizedEvaluation
