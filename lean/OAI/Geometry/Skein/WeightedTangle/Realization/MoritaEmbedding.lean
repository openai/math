import OAI.Geometry.Skein.WeightedTangle.Realization.BinaryEvaluation
import OAI.Geometry.Skein.WeightedTangle.Realization.WeightedDiagrams

/-!
Ordinary disk actions and a Morita embedding supply the dense comparison required for a completed
ordinary realization.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding ordinaryUnary CompatibleAt

open OAI.CategoryTheory.DG _root_.CategoryTheory Category PortAction SpatialAlgebra
open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.DG.CoherentSections hiding Component

attribute [local instance] DGCat.relativeDK
open MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {F G H : GlobalDiagram .bare}

namespace OrdinaryActions
variable {X : Labels}

lemma pure_inj {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (L i)} {s : Site M}
    {a b : RegularOp t s}
    (e : Term.pure (g := True) X a = Term.pure X b) :
    a = b :=
  RegularOp.ext (AdmissibleOp.ext (ColoredOp.ext
    (fun i => congrArg (fun z => (Term.placements z i).f) e)
    (congrArg Term.profile e)))

lemma weightZero_inj {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, WeightedTangle.Boundary (L i)} {s : WeightedTangle.Boundary M}
    {p q : Insertion t s} {dom cod big}
    (e : Term.weightZero (g := True) X dom cod p big = Term.weightZero X dom cod q big) :
    p = q := by
  have h := congrArg RegularOp.pack (pure_inj e)
  rwa [RegularOp.pack_weightZero, RegularOp.pack_weightZero] at h

lemma evaluate_of_weightZero_join {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, WeightedTangle.Boundary (L i)} {s : WeightedTangle.Boundary M}
    (x : ∀ i, DecoratedTangle (t i)) (y : DecoratedTangle s)
    (a : StationaryOp (fun i => .weightZero _ ⟨x i⟩) (.weightZero _ ⟨y⟩))
    (j : a.join (fun i => .weightZero X (x i)) = .weightZero X y) :
    a.operationFamily.evaluate (fun i => ofObject (x i)) = ofObject y := by
  have fill : a.regularOp.filled (fun i => .weightZero (x i)) = RegularTangle.weightZero y := by
    have h :=
      (Term.plug_of (X := X) (g := True) a.regularOp (fun i => RegularTangle.weightZero
            (x i))).symm.trans j
    exact RegularTangle.by_w (congrArg Term.profile h)
  have pack := a.regularOp.pack_act (fun i => .weightZero (x i))
  simp only [fill, RegularTangle.all_weightZero] at pack
  refine ObjectFamily.ext ?_
  intro p
  rw [Subsingleton.elim p Topology.Prism.unit.point]
  exact pack

variable {L : Bool → Manifold.Collars.CollaredPiece 2} {t : ∀ i, WeightedTangle.Boundary (L i)}
  {s : WeightedTangle.Boundary M}

lemma bij : Bijective (fun i : Fin 2 => i == 1) := by decide +revert

abbrev left (t : ∀ i, WeightedTangle.Boundary (L i)) :=
  BinaryArrow.lhs (fun i => vertex (t i))

abbrev right (t : ∀ i, WeightedTangle.Boundary (L i)) :=
  BinaryArrow.rhs (fun i => vertex (t i))

lemma cuts (t : ∀ i, WeightedTangle.Boundary (L i)) : Cuts (left t) (right t) :=
  BinaryArrow.cuts _

abbrev corner (p : Insertion t s) :=
  BinaryArrow.arrow (binaryAtVertex p)

lemma active (p : Insertion t s) : Active (corner p) :=
  BinaryArrow.active _

lemma inputPlacement (p : Insertion t s) (i : Fin 2)
    (k : i ∈ (BinaryArrow.binaryOp (binaryAtVertex p)).used) (u : Topology.Prism.unit) :
    (BinaryArrow.binaryOp (binaryAtVertex p)).placement u k = p.placements (i == 1) := by
  let m := binaryAtVertex p
  let b j := vertex (t j)
  have h : (i == 1) ∈ m.total.used := m.used_total.symm ▸ mem_univ _
  have q : i ∈ (BinaryArrow.inputVar b (i == 1)).used := by fin_cases i <;> rfl
  refine (congrArg Leg.embedding
    (m.total.leg_sub (BinaryArrow.inputVar b) (BinaryArrow.disjointUses b) u h q)).trans ?_
  rw [OperationFamily.leg_total]
  fin_cases i <;> rfl

lemma say (p : Insertion t s) (x : ∀ i, DecoratedTangle (t i)) :
    (BinaryArrow.binaryOp (binaryAtVertex p)).evaluate (fun i : Fin 2 => ofObject (x (i == 1))) =
      ofObject (p.insert x) := by
  let n : ObjectTuple (binaryArrow (fun i => vertex (t i))) :=
    fun i : Fin 2 => ofObject (x (i == 1))
  have e : both (X := fun i => ObjectFamily (vertex (t i))) (n (0 : Fin 2)) (n (1 : Fin 2)) =
      fun i => ofObject (x i) := funext (both rfl rfl)
  have h := BinaryArrow.actOnObjects_arrow (binaryAtVertex p) n
  rw [e] at h
  exact congrFun h (0 : Fin 1)

section
variable (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s))

abbrev bareSites (i : Fin 2) := Site.weightZero (t (i == 1)) (dom (i == 1))

lemma arrow_eq (p : Insertion t s)
    (a : StationaryOp (bareSites dom) (.weightZero s cod))
    (full : ∀ i, i ∈ a.dom)
    (join : ∀ x : ∀ i, DecoratedTangle (t i),
      a.join (fun i => .weightZero X (x (i == 1))) = .weightZero X (p.insert x))
    (e : ∀ i : Fin 2, (a.term X).placements ⟨i, full i⟩ = p.placements (i == 1)) :
    Realization.project.totalMap.map a.arrow = corner p := by
  let x i := (dom i).some
  let b := BinaryArrow.binaryOp (binaryAtVertex p)
  have g : a.operationFamily = b := by
    refine BareComparison.test ?_ ?_ (fun i => x (i == 1)) ?_
    · exact (eq_univ_of_forall full).trans (BinaryArrow.used _).symm
    · exact fun i _ _ => (e i).trans (inputPlacement p i ..).symm
    · exact congrArg (fun n => n.get Topology.Prism.unit.point)
        ((evaluate_of_weightZero_join _ _ a (join x)).trans (say p x).symm)
  exact Index.ext rfl (fun _ => g)

lemma found (p : Insertion t s) (big : NondegenerateInputs L M)
    (dry : (Term.weightZero (g := True) X dom cod p big).HasFiniteFibers True) :
    let B := Term.weightZero (g := True) X dom cod p big
    ∃ (a : StationaryOp (bareSites dom) (.weightZero s cod)) (full : ∀ i, i ∈ a.dom),
      Realization.project.totalMap.map a.arrow = corner p ∧
      ∀ x : ∀ i, ClosedTerm X True (.weightZero (t i) (dom i)),
        a.join (fun i => x (i == 1)) = B.plug x ∧
        a.partialContext (fun i => x (i == 1)) ⟨0, full 0⟩ = B.partialSubstitution x false ∧
        a.partialContext (fun i => x (i == 1)) ⟨1, full 1⟩ = B.partialSubstitution x true := by
  intro B
  obtain ⟨c, full, join, e⟩ := placement (X := X) (P := Topology.Prism.unit)
    (s := SiteFamily.const (Site.weightZero s cod)) (t := fun i => SiteFamily.const (bareSites dom i))
    (fun _ => RegularOp.weightZero dom cod p big) (.const _) (fun _ => dry trivial)
    _ bij (fun _ _ => rfl)
  let a : StationaryOp (bareSites dom) (.weightZero s cod) := c.spot Topology.Prism.unit.point
  have join' (x : ∀ i, ClosedTerm X True (.weightZero (t i) (dom i))) :
      a.join (fun i => x (i == 1)) = B.plug x :=
    join _ x _ (fun _ => rfl)
  have e' (i : Fin 2) : (a.term X).placements ⟨i, full i⟩ = p.placements (i == 1) :=
    InputPlacement.same (e _ i)
  refine ⟨a, full, arrow_eq dom cod p a full (fun x => ?_) e', ?_⟩
  · exact (join' _).trans (Term.plug_weightZero ..)
  intro x
  have g (i : Fin 2) :
      a.partialContext (fun i => x (i == 1)) ⟨i, full i⟩ = B.partialSubstitution x (i == 1) := by
    apply B.test_partialSubstitution
    · rw [StationaryOp.partialContext, Term.partialSubstitution_placements]
      exact e' i
    · exact (a.partialContext_fill_self _ _).trans (join' _)
  exact ⟨join' x, g 0, g 1⟩

lemma left_slot :
    Realization.project.totalMap.map (slotAt (bareSites dom) 0) = left t :=
  Index.ext rfl (fun _ => PartialOp.operationFamily_var _)

lemma right_slot :
    Realization.project.totalMap.map (slotAt (bareSites dom) 1) = right t :=
  Index.ext rfl (fun _ => PartialOp.operationFamily_var _)

lemma split_slot (d : RealizationHypotheses G) :
    QuiverEvaluation.split d (lrCuts (bareSites dom)) = G.split (cuts t) := by
  change G.split (Realization.project.strictOnSlots.preservesSlots.cuts (lrCuts (bareSites dom))) =
    _
  simp only [left_slot, right_slot]

lemma activeMap_corner (d : RealizationHypotheses G) (p : Insertion t s)
    (a : StationaryOp (bareSites dom) (.weightZero s cod)) (full : ∀ i, i ∈ a.dom)
    (h : Realization.project.totalMap.map a.arrow = corner p) :
    d.evaluator.activeMap (a.active full) = G.map (active p) := by
  change G.map (Realization.project.strictOnSlots.preservesSlots.active (a.active full)) = _
  simp only [h]

end

abbrev frame (t : ∀ i, WeightedTangle.Boundary (L i)) :=
  binaryArrow (fun i => vertex (t i))

abbrev stand (s : WeightedTangle.Boundary M) := singleton (vertex s)

abbrev binaryInputTensor (G : GlobalDiagram .bare) (t : ∀ i, WeightedTangle.Boundary (L i)) :=
  G.obj (stand (t false)) ⊗ G.obj (stand (t true))

/-- The prescribed class of bare binary operations (allowing variation of an enhanced section). -/
def Correct (G : GlobalDiagram .bare) (p : Insertion t s)
    (a : (binaryInputTensor G t).marked ⟶ (G.obj (stand s)).marked) : Prop :=
  ∃ k : (binaryInputTensor G t).marked ⟶ (G.obj (OrdinaryActions.frame t)).marked,
    k ≫ strict (G.split (cuts t)) = 𝟙 _ ∧
    a = k ≫ strict (G.map (active p))

variable {r : ∀ i, Site (L i)} {c : Site M}

def ModelsBinary (d : ExtendedRealization G) (A : Term d.labelFamily True r c)
    (h : BinaryFunctor d.unrestrictedTransport.functorialAction A) : Prop :=
  ∀ (p : Insertion (fun i => (r i).boundary) c.boundary) (big : NondegenerateInputs L M),
    d.forgetfulLabels.term A = .weightZero d.labelFamily (fun i => (r i).viable_sig) c.viable_sig p
      big →
      Correct G p h.op.underlying.markedMap

lemma realizeBinary (d : ExtendedRealization G) (A : Term d.labelFamily True r c) :
    ∃ h, ModelsBinary d A h := by
  let t i := (r i).boundary
  let dom i : Nonempty (DecoratedTangle (t i)) := (r i).viable_sig
  by_cases w : ∃ (p : Insertion t c.boundary) (big : NondegenerateInputs L M),
      d.forgetfulLabels.term A = .weightZero d.labelFamily dom c.viable_sig p big
  · obtain ⟨p, big, e⟩ := w
    obtain ⟨a, full, arrow, spec⟩ :=
      found (X := d.labelFamily) dom c.viable_sig p big (e ▸ d.finite_fibers_forgetTerm A)
    obtain ⟨h, k, sec, op⟩ := d.exists_binaryFunctor_of_stationaryOp A a full (by rw [e]; exact spec)
    refine ⟨h, fun p' _ e' => ?_⟩
    have same : p = p' := weightZero_inj (e.symm.trans e')
    subst p'
    exact ⟨k,
      (congrArg (fun g => k ≫ strict g) (split_slot dom d.toRealizationHypotheses).symm).trans sec,
      op.trans (congrArg (fun g => k ≫ strict g)
        (activeMap_corner dom c.viable_sig d.toRealizationHypotheses p a full arrow))⟩
  · exact ⟨(d.exists_binary A).some, fun p b e => (w ⟨p, b, e⟩).elim⟩

end OrdinaryActions

namespace OrdinaryActions
open BareComparison

variable {t : Site N} {s : Site M}

def ModelsUnary (d : ExtendedRealization G) (A : Context d.labelFamily True t s)
    (h : UnaryFunctor d.unrestrictedTransport.functorialAction A) : Prop :=
  ∀ (p : PhasedTangle.Unary t.boundary s.boundary) (big : NondegenerateInputs
      (fun _ : Unit => N) M),
    d.forgetfulLabels.term A =
      unary_context t.viable_sig s.viable_sig p big d.labelFamily →
    h.op.underlying.markedMap = strict (G.map (vertexUnary p).active_toArrow)

lemma realizeUnary (d : ExtendedRealization G) (A : Context d.labelFamily True t s) :
    ∃ h, ModelsUnary d A h := by
  by_cases w : ∃ (p : PhasedTangle.Unary t.boundary s.boundary) (big : NondegenerateInputs (fun _ : Unit => N) M),
      d.forgetfulLabels.term A = unary_context t.viable_sig s.viable_sig p big d.labelFamily
  · obtain ⟨p, big, e⟩ := w
    let a := unary t.viable_sig s.viable_sig p big
    have full (i) : i ∈ a.dom :=
      Subsingleton.elim 0 i ▸ mono_mem _ _
    obtain ⟨h, k⟩ := d.exists_unaryFunctor_of_stationaryOp A a full (by
      rw [e]
      exact fun _ => ⟨mono_join _ _ _, mono_partialContext _ _ _⟩)
    refine ⟨h, fun q _ e' => ?_⟩
    have same : p = q := weightZero_inj (e.symm.trans e')
    subst q
    refine k.trans (congrArg strict ?_)
    change G.map (Realization.project.strictOnSlots.preservesSlots.active (a.active full)) = _
    have pr : Realization.project.totalMap.map a.arrow = (vertexUnary p).toArrow :=
      unary_project ..
    simp only [pr]
  · exact ⟨(d.exists_unary A).some, fun p b e => (w ⟨p, b, e⟩).elim⟩

end OrdinaryActions

lemma forgetfulLabels_weightZero {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Boundary M} {t : ∀ i, WeightedTangle.Boundary (L i)}
    {X Y : Labels} (k : ForgetfulLabels X Y)
    (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s))
    (p : Insertion t s) (big : NondegenerateInputs L M) :
    k.term (Term.weightZero X dom cod p big) = Term.weightZero Y dom cod p big := by
  unfold Term.weightZero
  rw [k.pure, RegularOp.forgetWeights, RegularOp.pack_weightZero]

structure Certified (d : OrdinaryRealization G) : Prop where
  unary {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} (p : PhasedTangle.Unary t s)
    (big : NondegenerateInputs (fun _ : Unit => N) M)
    (dom : Nonempty (DecoratedTangle t)) (cod : Nonempty (DecoratedTangle s)) :
    (d.theory.unary (Term.weightZero d.theory.labels (fun _ => dom) cod p big)).op.underlying.markedMap =
      strict (G.map (vertexUnary p).active_toArrow)
  binary {M : Manifold.Collars.CollaredPiece 2} {L : Bool → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
    {t : ∀ i, WeightedTangle.Boundary (L i)} (p : Insertion t s)
    (big : NondegenerateInputs L M) (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s)) :
    OrdinaryActions.Correct G p
      (d.theory.binary (Term.weightZero d.theory.labels dom cod p big)).op.underlying.markedMap

lemma ExtendedRealization.exists_certified (d : ExtendedRealization G)
    (hit : LabelSurjective d.underlying.interpretation) :
    ∃ e : OrdinaryRealization G, Certified e := by
  refine ⟨⟨d, hit,
    fun A => (OrdinaryActions.realizeUnary d A).choose,
    fun A => (OrdinaryActions.realizeBinary d A).choose⟩, ?_, ?_⟩
  · intro _ _ _ _ p big dom cod
    exact (OrdinaryActions.realizeUnary d (.weightZero d.labelFamily
          (fun _ => dom) cod p big)).choose_spec
      p big (forgetfulLabels_weightZero ..)
  · intro _ _ _ _ p big dom cod
    exact (OrdinaryActions.realizeBinary d (.weightZero d.labelFamily dom cod p big)).choose_spec
      p big (forgetfulLabels_weightZero ..)

end

end OAI.Geometry.Skein.WeightedTangle.Realization

/-! Actual arrows, their movement, and push along unary placements, in the ordinary evaluation. -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding ordinaryUnary CompatibleAt

open OAI.CategoryTheory.DG _root_.CategoryTheory Category PortAction SpatialAlgebra
open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.DG.CoherentSections hiding Component

attribute [local instance] DGCat.relativeDK
open MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {F G H : GlobalDiagram .bare}
open BareComparison
namespace MoritaEmbedding

variable (d : OrdinaryRealization G) (σ : IsLocal F) (u : F ⟶ G) {s : WeightedTangle.Boundary M}
  {x y : DecoratedTangle s}

abbrev raw (u : F ⟶ G) (s : WeightedTangle.Boundary M) :=
  inducedFunctor u s ≫ actualInclusion G s

include σ in
lemma integralImage (w : ∀ z, DGCat.MoritaEquivalence (u.app z)) (s : WeightedTangle.Boundary M) :
    DGCat.MoritaEquivalence (raw u s) := by
  have hh : DGCat.DKEquivalence (actualInclusion F s) :=
    WeakEq.comp (WeakEq.iso (toVertexFiber F s)) (dk_fiberInclusion σ.labelsEssSurj (vertex s))
  rw [raw, inducedFunctor_actualInclusion]
  exact ⟨hh.morita.1.comp (w _).1, hh.morita.2.comp (w _).2⟩

lemma comparisonIso (x : DecoratedTangle s) :
    IsoFromTo (d.β x) ((raw u s).obj x) (d.underlying.eval (.weightZero _ x)) :=
  d.isoFromTo_β x

def embedding : BareEmbedding (bareTheory σ) d.theory where
  enter s _ := functorConjugate (raw u s) (comparisonIso d u)

lemma via (s : WeightedTangle.Boundary M) (h) :
    MarkedDG.Comparison (strict (raw u s)) ((embedding d σ u).enter s h).markedMap
      (fun x => ArrowUnit.ofIso (comparisonIso d u x).iso) :=
  MarkedDG.comparison_relabel (fieldGraph (raw u s)) _ _

lemma ff (w : ∀ z, DGCat.MoritaEquivalence (u.app z)) (s : WeightedTangle.Boundary M) (h) :
    ((embedding d σ u).enter s h).FullyFaithful :=
  (via d σ u s h).qff ((MarkedDG.qff_strict _).mpr (integralImage σ u w s).1)

include σ in
lemma gen (w : ∀ z, DGCat.MoritaEquivalence (u.app z)) (s : WeightedTangle.Boundary M) (h) :
    (d.theory.interpretation.category (Site.weightZero s h)).Generates
      (fun x => d.theory.interpretation.eval (.weightZero _ x)) := by
  apply Morita.BundledCategory.generates_iff.mpr
  intro z
  refine (Morita.BundledCategory.Generates.builtFrom (integralImage σ u w s).2 z).bind ?_
  rintro _ ⟨x, rfl⟩
  exact (Morita.BundledCategory.BuiltFrom.of ⟨x, rfl⟩).isomorphic
    (comparisonIso d u x).isomorphic.symm

lemma hit :
    (embedding d σ u).map (x := x) (y := y) =
      BareComparison.mapConjugate (raw u s) (comparisonIso d u x) (comparisonIso d u y) := by
  exact DFunLike.ext _ _ (functorConjugate_h (raw u s) (comparisonIso d u))

lemma naturality (z : GrassmannH ((actual F s).homComplex x y)) :
    CommSquare ((BundledGrassmannHom.put (A := (actual F s).toCategory) (x := x) (y := y) z).map
        (raw u s))
      (d.underlying.bundledHom (.weightZero _ x) (.weightZero _ y)
        (GrassmannH.map ((embedding d σ u).map (x:=x) (y:=y)) z)) (d.β x) (d.β y) := by
  rw [hit]
  exact mapConjugate_naturality (raw u s) (comparisonIso d u x) (comparisonIso d u y) z

lemma compare {A : DGCat} {X : Labels} {C : Interpretation X} {t : Site M}
    {f g : A ⟶ (C.category t).underlying.toCategory} {a a' b b' : ClosedTerm X True t} {i j : A.Obj}
    {p p' q q' : BundledGrassmannHom (C.category t).underlying.toCategory}
    (m : IsoFromTo p (f.obj i) (C.eval a)) (n : IsoFromTo q (f.obj j) (C.eval b))
    (m' : IsoFromTo p' (g.obj i) (C.eval a')) (n' : IsoFromTo q' (g.obj j) (C.eval b'))
    (z : BarGluing.DGHom A i j)
    (arr : f = g) (ea : a = a') (eb : b = b') (ep : p = p') (eq : q = q') :
    C.arrow a b (BareComparison.mapConjugate f m n z) =
      C.arrow a' b' (BareComparison.mapConjugate g m' n' z) := by
  cases arr; cases ea; cases eb; cases ep; cases eq
  rfl

lemma bareValue_β (d : ExtendedRealization G) (x : DecoratedTangle s) :
    bareValue d.evaluationLaw x = d.β x := by
  unfold bareValue nullaryValue
  apply d.opIso_β
  exact constantSweep_join (finite_at_weightZero x) _

abbrev comparison := bareComparison u d.fuel

lemma definedWithoutPorts : (comparison d u).DefinedWithoutPorts := bareComparison_ready u d.fuel

open BareComparison.PartialComparison

lemma mapArrow_eq (z : (actual F s).cohomHom x y) :
    d.underlyingComparison.mapArrow ((embedding d σ u).mapArrow (x := x) (y := y) z) =
      comparisonArrow (definedWithoutPorts d u) d.evaluationLaw (x := x) (y := y) z := by
  rw [BareEmbedding.mapArrow, hit]
  let a := d.forgetfulLabels.closedTerm (.weightZero _ x)
  let b := d.forgetfulLabels.closedTerm (.weightZero _ y)
  exact compare (A := (actual F s).toCategory) (C := d.evaluation.interpretation)
    (t := Site.weightZero s ⟨x⟩)
    (f := raw u s) (a := a) (b := b) (i := x) (j := y)
    (comparisonIso d u x) (comparisonIso d u y)
    ((comparison d u).image d.evaluationLaw x ((definedWithoutPorts d u).weightZero x))
    ((comparison d u).image d.evaluationLaw y ((definedWithoutPorts d u).weightZero y))
    z (inducedFunctor_actualInclusion u s) (NullaryTerms.forgetWeight d.forgetfulLabels x) (NullaryTerms.forgetWeight d.forgetfulLabels y)
    (bareValue_β ..).symm (bareValue_β ..).symm

section Motion
variable {t : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (t p)}
  (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y) (p q : P)

lemma closedPath_forgetWeight :
    d.forgetfulLabels.termMap.closedPath (.weightZero _ a p q) = .weightZero _ a p q :=
  TermPath.ext (funext fun _ => NullaryTerms.forgetWeight d.forgetfulLabels _)

lemma move (z : (actual F (t p)).cohomHom (x p) (y p)) :
    (embedding d σ u).map ((bareTheory σ).move a b p q z) =
      d.theory.transport.move (.weightZero _ a p q) (.weightZero _ b p q)
        ((embedding d σ u).map (x := x p) (y := y p) z) := by
  let x' : ClosedPath d.labelFamily True _ p q := .weightZero _ a p q
  let y' : ClosedPath d.labelFamily True _ p q := .weightZero _ b p q
  let w := (embedding d σ u).map (x := x p) (y := y p) z
  apply (d.resolvedTangleUnderlyingComparison x'.hi y'.hi).1
  apply d.evaluation.interpretation.arrow_injective
  refine (mapArrow_eq d σ u ((bareTheory σ).move a b p q z)).trans ?_
  symm
  refine (congrArg (d.evaluation.interpretation.arrow _ _)
      (d.law.closedPath x' y' w x'.hasFiniteFibers_false y'.hasFiniteFibers_false)).trans ?_
  refine (PullbackAction.pathMove (F := d.forgetfulLabels.termMap) d.finiteTransport
    (closedPath_forgetWeight d a p q) (closedPath_forgetWeight d b p q)
    (mapArrow_eq d σ u (x := x p) (y := y p) z)).trans ?_
  exact congrArg (d.evaluation.interpretation.arrow _ _)
    (move_mapHom (definedWithoutPorts d u) a b σ d.apt p q z)

end Motion

lemma push {t : WeightedTangle.Boundary N} (p : PhasedTangle.Unary t s)
    (big : NondegenerateInputs (fun _ : Unit => N) M)
    {x y : DecoratedTangle t} (z : (actual F t).cohomHom x y)
    (dom : Nonempty (DecoratedTangle t)) (cod : Nonempty (DecoratedTangle s)) :
    d.theory.action.applyContext (unary_context dom cod p big d.labelFamily)
      ((embedding d σ u).mapArrow (x := x) (y := y) z) =
      (embedding d σ u).mapArrow (((bareTheory σ).unary p).mapCohomology z) := by
  let A := unary_context dom cod p big d.labelFamily
  let g := (embedding d σ u).mapArrow (x := x) (y := y) z
  have e : d.forgetfulLabels.termMap.context A = A :=
    forgetfulLabels_weightZero d.forgetfulLabels _ _ p big
  refine PullbackAction.recover d.resolvedTangleUnderlyingComparison (applyOp_fill dom cod p big x)
    (applyOp_fill dom cod p big y) ?_
  refine (d.law.action A g A.hasFiniteFibers_false g.hasFiniteFibers_false).trans ?_
  refine Eq.trans ?_ (mapArrow_eq d σ u _).symm
  have h :
      d.underlyingComparison.mapArrow g = comparisonArrow (definedWithoutPorts d u) d.evaluationLaw
        (x := x) (y := y) z :=
    mapArrow_eq d σ u z
  rw [e, h]
  exact push_mapHom dom cod p big (definedWithoutPorts d u) σ d.apt.valid z

open OAI.CategoryTheory.DG.UnmarkedDG (U forgetMarks)

section Pair
variable {A B C D E A' B' C' D' A'' B'' C'' : DGCat}

def CommutesWithBinary (a : (A ⊗ B).marked ⟶ C.marked) (b : (A' ⊗ B').marked ⟶ C'.marked)
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') : Prop :=
  U.map a ≫ forgetMarks.map h = forgetMarks.map (f ⊗ₘ g) ≫ U.map b

variable {a : (A ⊗ B).marked ⟶ C.marked}
  {b : (A' ⊗ B').marked ⟶ C'.marked}
  {c : (A'' ⊗ B'').marked ⟶ C''.marked}
  {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}

lemma CommutesWithBinary.then {f' : A' ⟶ A''} {g' : B' ⟶ B''} {h' : C' ⟶ C''}
    (k : CommutesWithBinary a b f g h) (l : CommutesWithBinary b c f' g' h') :
    CommutesWithBinary a c (f ≫ f') (g ≫ g') (h ≫ h') := by
  unfold CommutesWithBinary at *
  rw [← tensorHom_comp_tensorHom, forgetMarks.map_comp, forgetMarks.map_comp,
    ← assoc, k, assoc, l, assoc]

lemma CommutesWithBinary.of (p : a ≫ strict h = (strict f ⊗ₘ strict g) ≫ b) :
    CommutesWithBinary a b f g h := by
  rw [← MarkedDG.strict_tensor] at p
  exact congrArg U.map p

def CommutesWithUnary (a : D.marked ⟶ E.marked) (s : C ⟶ D) (t : C ⟶ E) : Prop :=
  forgetMarks.map s ≫ U.map a = forgetMarks.map t

lemma commutesWithUnary_section (s : D ⟶ A) (t : D ⟶ B) (w : DGCat.DKEquivalence s)
    (k : A.marked ⟶ D.marked) (sec : k ≫ strict s = 𝟙 _) :
    CommutesWithUnary (k ≫ strict t) s t := by
  have := UnmarkedDG.strict_iso w
  have post : U.map k ≫ forgetMarks.map s = 𝟙 _ := congrArg U.map sec
  have pre : forgetMarks.map s ≫ U.map k = 𝟙 _ := by
    rw [← cancel_mono (forgetMarks.map s), assoc, post, Category.id_comp]
    exact Category.comp_id (forgetMarks.map s)
  rw [CommutesWithUnary, U.map_comp, ← assoc, pre, Category.id_comp]; rfl

lemma CommutesWithUnary.commutesWithBinary {s : D ⟶ A ⊗ B} {t : D ⟶ C}
    {s' : D' ⟶ A' ⊗ B'} {t' : D' ⟶ C'}
    (k : CommutesWithUnary a s t) (k' : CommutesWithUnary b s' t') (w : DGCat.DKEquivalence s)
    {v : D ⟶ D'}
    (l : v ≫ s' = s ≫ (f ⊗ₘ g)) (n : t ≫ h = v ≫ t') :
    CommutesWithBinary a b f g h := by
  have := UnmarkedDG.strict_iso w
  unfold CommutesWithUnary at k k'
  unfold CommutesWithBinary
  rw [← cancel_epi (forgetMarks.map s), ← assoc, k, ← assoc,
    ← forgetMarks.map_comp, ← forgetMarks.map_comp, ← l, forgetMarks.map_comp v, assoc, k',
    ← forgetMarks.map_comp, n]

end Pair

section Pair
open OrdinaryActions
variable {L : Bool → Manifold.Collars.CollaredPiece 2} {t : ∀ i, WeightedTangle.Boundary (L i)}

lemma raw_leg (s : WeightedTangle.Boundary M) :
    raw u s = toVertexFiber F s ≫ enterFiber F _ ≫ (labelInclusion F ≫ u).app _ := by
  rw [raw, inducedFunctor_actualInclusion, actualInclusion, fiberInclusion, assoc, assoc]
  rfl

include d in
lemma skips (p : Insertion t s)
    {a : (OrdinaryActions.binaryInputTensor G t).marked ⟶ (G.obj (stand s)).marked}
    (c : Correct G p a) :
    CommutesWithBinary (σ.pair p) a (raw u (t false)) (raw u (t true)) (raw u s) := by
  have right : CommutesWithUnary a (G.split (cuts t)) (G.map (active p)) := by
    obtain ⟨k, sec, rfl⟩ := c
    exact commutesWithUnary_section _ _ (d.completeSegal.segal _) k sec
  have left : CommutesWithUnary (σ.labeledPair (binaryAtVertex p))
      ((labelledDiagram F).split (cuts t)) ((labelledDiagram F).map (active p)) :=
    congrArg U.map (σ.labeledPair_pre (binaryAtVertex p))
  rw [raw_leg, raw_leg, raw_leg]
  exact CommutesWithBinary.then (.of (σ.pair_enter p))
    (.then (.of (σ.fiberPair_enter (binaryAtVertex p)))
    (left.commutesWithBinary right (σ.labelledDiagram.segal _) ((labelInclusion F ≫ u).split _) ((labelInclusion F ≫ u).natural _)))

end Pair

lemma trace_enter (s : WeightedTangle.Boundary M) (h) :
    ((embedding d σ u).enter s h).unmarked = forgetMarks.map (raw u s) :=
  (via d σ u s h).unmarkedDG.symm

lemma binary (c : Certified d)
    {L : Bool → Manifold.Collars.CollaredPiece 2} {t : ∀ i, WeightedTangle.Boundary (L i)}
      (p : Insertion t s) (big : NondegenerateInputs L M)
    (dom : ∀ i, Nonempty (DecoratedTangle (t i))) (cod : Nonempty (DecoratedTangle s)) :
    (((bareTheory σ).binary p).compose ((embedding d σ u).enter s cod)).unmarked =
      ((((embedding d σ u).enter _ (dom false)).tensor ((embedding d σ u).enter _
              (dom true))).compose
        (d.theory.binary (Term.weightZero d.theory.labels dom cod p big)).op.underlying).unmarked := by
  rw [UnmarkedDG.thenA, UnmarkedDG.thenA, UnmarkedDG.box,
    trace_enter, trace_enter, trace_enter, ← UnmarkedDG.strict_tensor,
    Morita.QuasiFunctor.unmarked, bareTheory_two]
  exact skips d σ u p (c.binary p big dom cod)

lemma raw_natural {t : WeightedTangle.Boundary N} (p : PhasedTangle.Unary t s) :
    SpatialAlgebra.push F p ≫ raw u s = raw u t ≫ G.map (vertexUnary p).active_toArrow := by
  rw [raw, raw, PortAction.inducedFunctor_push_assoc, push_actualInclusion, assoc]

lemma unary (c : Certified d)
    {t : WeightedTangle.Boundary N} (p : PhasedTangle.Unary t s) (big : NondegenerateInputs
        (fun _ : Unit => N) M)
    (dom : Nonempty (DecoratedTangle t)) (cod : Nonempty (DecoratedTangle s)) :
    (((bareTheory σ).unary p).compose ((embedding d σ u).enter s cod)).unmarked =
      (((embedding d σ u).enter t dom).compose
        (d.theory.unary (Term.weightZero d.theory.labels (fun _ => dom) cod p big)).op.underlying).unmarked := by
  rw [UnmarkedDG.thenA, UnmarkedDG.thenA, trace_enter, trace_enter,
    Morita.QuasiFunctor.unmarked, bareTheory_one, Morita.QuasiFunctor.unmarked, c.unary]
  change forgetMarks.map (SpatialAlgebra.push F p) ≫ _ = _ ≫ forgetMarks.map
    (G.map (vertexUnary p).active_toArrow)
  rw [← forgetMarks.map_comp, ← forgetMarks.map_comp, raw_natural]

def denseEmbedding (w : ∀ z, DGCat.MoritaEquivalence (u.app z)) (c : Certified d) :
    DenseEmbedding (bareTheory σ) d.theory where
  toBareEmbedding := embedding d σ u
  ff := ff d σ u w
  gen := gen d σ u w
  move := move d σ u
  push p big x _ z := MoritaEmbedding.push d σ u p big z ⟨x⟩ ⟨p.insert (fun _ => x)⟩
  unary p big dom cod := UnmarkedDG.eq_iff_bimoduleIso.mp (MoritaEmbedding.unary d σ u c p big dom cod)
  binary p big dom cod := UnmarkedDG.eq_iff_bimoduleIso.mp (binary d σ u c p big dom cod)

end MoritaEmbedding

def OrdinaryRealization.completedTheory (d : OrdinaryRealization G) (c : Certified d) :
    MoritaRealization G where
  toOrdinaryRealization := d
  denseEmbedding σ u w := MoritaEmbedding.denseEmbedding d σ u w c
  naturality σ u _ _ _ _ _ z := MoritaEmbedding.naturality d σ u z

theorem realizationPrinciple [EvaluationPrinciple.{1}] [ExtensionPrinciple.{1, 1}] :
    RealizationPrinciple where
  moritaRealization G glaze steps := by
    obtain ⟨wood⟩ := (RealizationHypotheses.mk glaze steps).hasFiniteRealization
    obtain ⟨leaf⟩ := wood.buildsLeaf
    obtain ⟨d, c⟩ := leaf.exists_certified leaf.labelSurjective
    exact ⟨d.completedTheory c⟩
  ordinaryComparison d e f := MoritaRealization.canLine d e f
  oppositeEquivalence d m c a := by
    obtain ⟨j⟩ := MoritaRealization.canReflectionComparison d m c a
    exact ⟨j.oppositeEquivalence⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization
