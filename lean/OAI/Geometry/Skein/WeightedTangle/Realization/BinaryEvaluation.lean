import OAI.Geometry.Skein.WeightedTangle.Realization.QuiverDiagrams

/-!
The two projections of a binary input context identify the unary and binary functors of an extended
realization.
-/

/-! ## Enhancement tested by small diagrams -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

open QuiverEvaluation

namespace BinaryEvaluation

variable {S : SectionSystem SiteContexts} {X : Labels} (E : TermEvaluation S X)
  {s : Site M} {t : Site N}
  {L : Bool → Manifold.Collars.CollaredPiece 2} {r : ∀ i, Site (L i)}

/-- A single test edge. -/
structure InputArrow (t : Site N) where
  x : ClosedTerm X True t
  y : ClosedTerm X True t
  val : GrassmannH (E.interpretation.complex x y)

def unaryQuiver (t : Site N) : QuiverEvaluation.Shape where
  Vert := ClosedTerm X True t
  Edge := InputArrow E t
  left := InputArrow.x
  right := InputArrow.y

def evalTerm (t : Site N) : QuiverEvaluation.Diagram (unaryQuiver E t) (categoryAt S t) where
  val := E.eval
  bundledHom e := E.bundledHom e.x e.y e.val
  src _ := rfl
  dst _ := rfl

def evalUnary (W : ContextAction E.interpretation) (A : Context X True t s) :
    QuiverEvaluation.Diagram (unaryQuiver E t) (categoryAt S s) where
  val x := E.eval (A.fill x)
  bundledHom e := contextArrow (x := e.x) (y := e.y) W A e.val
  src _ := rfl
  dst _ := rfl

lemma rep_map {A B : MarkedDG} (f : A ⟶ B) {i j} :
    (f.rep.mapCohomology (i := i) (i' := j)) = f.map := by
  exact congrArg (MarkedArrowClass.map (i := i) (j := j)) f.cls.rep_opClass

lemma unaryFunctor {W : FunctorialAction E.interpretation} (A : Context X True t s)
    {f : (categoryAt S t).marked ⟶ (categoryAt S s).marked}
    (p : QuiverEvaluation.MapsTo (evalTerm E t) (evalUnary E W.toContextAction A) f) :
    ∃ h : UnaryFunctor W A, h.op.underlying.markedMap = f := by
  obtain ⟨m, k, g⟩ := p
  have sq {x y : ClosedTerm X True t} (u : E.interpretation.homology x y) :
      W.act (x := x) (y := y) A u ⋄ (k x).val =
        (k y).val ⋄ f.rep.mapCohomology u := by
    rw [rep_map]
    exact (square_iff_natural (k x) (k y) f.map (W.act (x := x) (y := y) A)).mp
      (fun z => g ⟨x, y, z⟩) u
  exact ⟨⟨⟨_, f.rep⟩, fun x => (k x).iso, sq⟩, MarkedDG.rep_marked f⟩

section

variable (r : ∀ i, Site (L i))

inductive VaryingInput
  | high (x : ClosedTerm X True (r false)) (e : InputArrow E (r true))
  | low (e : InputArrow E (r false)) (y : ClosedTerm X True (r true))

def pairQuiver : QuiverEvaluation.Shape where
  Vert := ClosedTerm X True (r false) × ClosedTerm X True (r true)
  Edge := VaryingInput E r
  left
    | .high x e => (x,e.x)
    | .low e y => (e.x,y)
  right
    | .high x e => (x,e.y)
    | .low e y => (e.y,y)

def ordinaryTheory : QuiverEvaluation.Diagram (pairQuiver E r) (categoryAt S (r true)) where
  val p := E.eval p.2
  bundledHom
    | .high _ e => E.bundledHom e.x e.y e.val
    | .low _ y => .one (E.eval y)
  src e := by cases e <;> rfl
  dst e := by cases e <;> rfl

def leftDiagram : QuiverEvaluation.Diagram (pairQuiver E r) (categoryAt S (r false)) where
  val p := E.eval p.1
  bundledHom
    | .high x _ => .one (E.eval x)
    | .low e _ => E.bundledHom e.x e.y e.val
  src e := by cases e <;> rfl
  dst e := by cases e <;> rfl

end

def evaluatedPair (W : ContextAction E.interpretation) (A : Term X True r s) :
    QuiverEvaluation.Diagram (pairQuiver E r) (categoryAt S s) where
  val p := E.eval (A.binaryFunctor p.1 p.2)
  bundledHom
    | .high x e => contextArrow (x:=e.x) (y:=e.y) W (A.high x) e.val
    | .low e y => contextArrow (x:=e.x) (y:=e.y) W (A.low y) e.val
  src
    | .high x e => congrArg E.eval (A.fill_high x e.x)
    | .low e y => congrArg E.eval (A.fill_low e.x y)
  dst
    | .high x e => congrArg E.eval (A.fill_high x e.y)
    | .low e y => congrArg E.eval (A.fill_low e.y y)

lemma transfer {x y x' y' : ClosedTerm X True s} {D : Cochain}
    {a b : (categoryAt S s).Obj} {m n : BundledGrassmannHom (categoryAt S s)}
    (k : IsoFromTo m a (E.eval x)) (l : IsoFromTo n b (E.eval y))
    (f : Morita.CohomologyMap D ((categoryAt S s).homComplex a b))
    (g : Morita.CohomologyMap D (E.interpretation.complex x' y')) (hx : x' = x) (hy : y' = y)
    (p : ∀ z, CommSquare (mapBundled f z)
      (mapBundled (A := categoryAt S s) (x := E.eval x') (y := E.eval y') g z) m n)
    (u) :
    E.interpretation.arrow x' y' (g u) = E.interpretation.arrow x y (l.val ⋄ f u ⋄ k.iso.inv) := by
  subst x' y'
  rw [← Morita.cohomComp_assoc, ← (square_iff_natural k l f g).mp p u, Morita.cohomComp_assoc]
  have e : k.val ⋄ k.iso.inv = _ := k.iso.inverse_laws.1
  rw [e, Morita.cohomComp_id]

section

variable {A B C : DGCat} {x x' : A.Obj} {y y' : B.Obj}

def onHigh (f : (A ⊗ B).marked ⟶ C.marked) (x : A.Obj) (y y' : B.Obj) :
    Morita.CohomologyMap (B.homComplex y y') (C.homComplex (f.obj (x, y)) (f.obj (x, y'))) :=
  f.rep.mapCohomology.comp (Morita.CohomologyMap.atLeft (product _ _)
      (A.bundled.underlying.one_degree x))

lemma mapBundled_right (f : (A ⊗ B).marked ⟶ C.marked) (z : GrassmannH (B.homComplex y y')) :
    mapBundled (onHigh f x y y') z =
    mapBundled (MarkedDG.Hom.map f (i := (x, y)) (j := (x, y')))
      (GrassmannH.pair (GrassmannH.ident A x) z) := by
  unfold mapBundled onHigh
  rw [GrassmannH.map_comp, rep_map,
    ← GrassmannH.post_pure_left (product _ _) (A.bundled.underlying.one_degree x), GrassmannH.post_product]
  rfl

def onLow (f : (A ⊗ B).marked ⟶ C.marked) (x x' : A.Obj) (y : B.Obj) :
    Morita.CohomologyMap (A.homComplex x x') (C.homComplex (f.obj (x, y)) (f.obj (x', y))) :=
  f.rep.mapCohomology.comp (Morita.CohomologyMap.atRight (product _ _)
      (B.bundled.underlying.one_degree y))

lemma mapBundled_left (f : (A ⊗ B).marked ⟶ C.marked) (z : GrassmannH (A.homComplex x x')) :
    mapBundled (onLow f x x' y) z =
    mapBundled (MarkedDG.Hom.map f (i := (x, y)) (j := (x', y)))
      (GrassmannH.pair z (GrassmannH.ident B y)) := by
  unfold mapBundled onLow
  rw [GrassmannH.map_comp, rep_map,
    ← GrassmannH.post_pure_right (product _ _) _ (B.bundled.underlying.one_degree y), GrassmannH.post_product]
  rfl

end

lemma binaryFunctor {W : FunctorialAction E.interpretation} (A : Term X True r s)
    {f : (categoryAt S (r false) ⊗ categoryAt S (r true)).marked ⟶
      (categoryAt S s).marked}
    (p : QuiverEvaluation.MapsTo ((leftDiagram E r).pair (ordinaryTheory E r))
        (evaluatedPair E W.toContextAction A) f) :
    ∃ h : BinaryFunctor W A, h.op.underlying.markedMap = f := by
  obtain ⟨m, k, g⟩ := p
  refine ⟨⟨⟨_, f.rep⟩, fun x y => (k (x, y)).iso, ?_, ?_⟩, MarkedDG.rep_marked _⟩
  · intro x y y' u
    refine transfer E (k (x, y)) (k (x, y'))
      (onHigh f (E.eval x) (E.eval y) (E.eval y'))
      (W.act (x := y) (y := y') (A.high x)) (A.fill_high ..) (A.fill_high ..)
      (fun z => ?_) u
    rw [mapBundled_right]
    exact g (.high x ⟨y, y', z⟩)
  · intro y x x' u
    refine transfer E (k (x, y)) (k (x', y))
      (onLow f (E.eval x) (E.eval x') (E.eval y))
      (W.act (x := x) (y := x') (A.low y)) (A.fill_low ..) (A.fill_low ..)
      (fun z => ?_) u
    rw [mapBundled_left]
    exact g (.low ⟨x, x', z⟩ y)

end BinaryEvaluation

lemma mapBundled_arrow {S : SectionSystem SiteContexts} {X : Labels} (E : TermEvaluation S X)
    {s : Site M} {x y x' y' : ClosedTerm X True s} {D : Cochain}
    (f : Morita.CohomologyMap D (E.interpretation.complex x y))
    (g : Morita.CohomologyMap D (E.interpretation.complex x' y'))
    (h : ∀ u, E.interpretation.arrow x y (f u) = E.interpretation.arrow x' y' (g u))
      (z : GrassmannH D) :
    mapBundled (A := categoryAt S s) (x := E.eval x) (y := E.eval y) f z =
    mapBundled (A := categoryAt S s) (x := E.eval x') (y := E.eval y') g z := by
  cases show x = x' from congrArg Arrow.src (h 0)
  cases show y = y' from congrArg Arrow.tgt (h 0)
  cases DFunLike.ext f g (fun u => E.interpretation.arrow_injective _ _ (h u))
  rfl

namespace ExtendedRealization

variable (d : ExtendedRealization G)
  {s : Site M} {t : Site N} {L : Bool → Manifold.Collars.CollaredPiece 2} {r : ∀ i, Site (L i)}

lemma finite_fibers_forget (x : ClosedTerm d.labelFamily True t) :
    (d.forgetfulLabels.closedTerm x).HasFiniteFibers True :=
  d.law.preservesFiniteness x.hasFiniteFibers_false

lemma finite_fibers_forgetTerm (A : Term d.labelFamily True r s) :
    (d.forgetfulLabels.term A).HasFiniteFibers True :=
  (d.forgetfulLabels.holdsHasFiniteFibers False True).term A.hasFiniteFibers_false

lemma map_context_forget (A : Context d.labelFamily True t s)
    {x y : ClosedTerm d.labelFamily True t}
    (z : GrassmannH (d.underlying.interpretation.complex x y)) :
    contextArrow d.finiteTransport.toContextAction (d.forgetfulLabels.term A)
      (x := d.forgetfulLabels.closedTerm x) (y := d.forgetfulLabels.closedTerm y) z =
      contextArrow d.unrestrictedTransport.toContextAction (x := x) (y := y) A z :=
  mapBundled_arrow d.evaluation (x' := d.forgetfulLabels.closedTerm (A.fill x))
    (y' := d.forgetfulLabels.closedTerm (A.fill y))
    (d.finiteTransport.act (x := d.forgetfulLabels.closedTerm x)
        (y := d.forgetfulLabels.closedTerm y) (d.forgetfulLabels.term A))
    (d.unrestrictedTransport.act (x := x) (y := y) A)
    (fun u => (d.law.action A (d.underlying.interpretation.arrow x y u) A.hasFiniteFibers_false
          (Arrow.hasFiniteFibers_false _)).symm)
    z

abbrev forgetInputs (x : ClosedTerm d.labelFamily True (r false))
    (y : ClosedTerm d.labelFamily True (r true)) (i) :=
  d.forgetfulLabels.closedTerm (both (X := fun j => ClosedTerm d.labelFamily True (r j)) x y i)

variable (A : Term d.labelFamily True r s)
  (x : ClosedTerm d.labelFamily True (r false)) (y : ClosedTerm d.labelFamily True (r true))

lemma shadeJoin :
    (d.forgetfulLabels.term A).plug (d.forgetInputs (r := r) x y) =
      d.forgetfulLabels.closedTerm (A.binaryFunctor x y) :=
  (d.forgetfulLabels.plug A (both x y)).symm

lemma shadeHigh :
    (d.forgetfulLabels.term A).partialSubstitution (d.forgetInputs (r := r) x y) true =
      d.forgetfulLabels.term (A.high x) := by
  rw [Term.high, d.forgetfulLabels.partialSubstitution]
  exact Term.partialSubstitution_eq _ _ _ _ (fun | false,_ => rfl | true,n => (n rfl).elim)

lemma shadeLow :
    (d.forgetfulLabels.term A).partialSubstitution (d.forgetInputs (r := r) x y) false =
      d.forgetfulLabels.term (A.low y) := by
  rw [Term.low, d.forgetfulLabels.partialSubstitution]
  exact Term.partialSubstitution_eq _ _ _ _ (fun | true,_ => rfl | false,n => (n rfl).elim)

end ExtendedRealization

lemma lrCutsAux {K : Type _} [SubstitutionSystem K] (t : Fin 2 → K) :
    let x : TermContext K := ⟨2, t⟩
    Cuts (x.singleton 0).map (x.singleton 1).map := by
  intro x
  refine ⟨(x.singleton 0).good, (x.singleton 1).good, ?_⟩
  have g (k : Fin 2) : live (x.singleton k).map = {k} := by
    change live (x.pick (fun _ : Fin 1 => k) (fun _ _ _ => Subsingleton.elim ..)) = _
    rw [TermContext.pick_live, range_const]
  rw [g, g]
  change ({1} : Set (Fin 2)) = _
  ext i
  fin_cases i <;> simp

lemma lrCuts {L : Fin 2 → Manifold.Collars.CollaredPiece 2} (t : ∀ i, Site (L i)) :
    Cuts (slotAt t 0) (slotAt t 1) :=
  (Grothendieck.strictOnSlots_fiberInclusion (IndexedSubstitution.indexedCat SitePresheaf)
      (Opposite.op Topology.Prism.unit)).preservesSlots.cuts
    (lrCutsAux (fun i => SiteFamily.const (t i)))

lemma slot_oneSite (s : Site M) (i : Fin 1) :
    slotAt (fun _ : Fin 1 => s) i = 𝟙 _ :=
  Families.slotAt_unique _ _

open BinaryEvaluation

namespace ExtendedRealization

variable (d : ExtendedRealization G)
  {s : Site M} {t : Site N} {L : Bool → Manifold.Collars.CollaredPiece 2} {r : ∀ i, Site (L i)}

lemma exists_unaryFunctor_of_stationaryOp (A : Context d.labelFamily True t s)
    (a : StationaryOp (fun _ : Fin 1 => t.forgetWeights) s.forgetWeights)
    (full : ∀ i, i ∈ a.dom)
    (spec : ∀ x,
      a.join (fun _ => x) = Context.fill (d.forgetfulLabels.term A) x ∧
      a.partialContext (fun _ => x) ⟨0, full 0⟩ = d.forgetfulLabels.term A) :
    ∃ h : UnaryFunctor d.unrestrictedTransport.functorialAction A, h.op.underlying.markedMap =
      strict (d.evaluator.activeMap (a.active full)) := by
  let script :=
    fun (x : ClosedTerm d.labelFamily True t) (_ : Fin 1) => d.forgetfulLabels.closedTerm x
  have cert :
      OperationDiagram d.finiteTransport.toContextAction a script (fun _ => evalTerm d.underlying t)
      (evalUnary (s := s) d.underlying d.unrestrictedTransport.toContextAction A) := by
    refine ⟨(fun _ _ => d.finite_fibers_forget _), (fun _ _ => rfl), ?_, ?_⟩
    · exact fun x => congrArg d.evaluation.eval
        ((spec _).1.trans (d.forgetfulLabels.fill A x).symm)
    intro e
    refine ⟨⟨0, full 0⟩, fun _ ne => (ne (Subsingleton.elim ..)).elim, e.val, rfl, ?_⟩
    unfold script
    rw [(spec _).2]
    exact d.map_context_forget A (x := e.x) (y := e.y) e.val
  obtain ⟨b, slots⟩ :=
    LiftedDiagram.array (S := d.evaluator) (t := fun _ : Fin 1 => t.forgetWeights)
    (fun _ => evalTerm d.underlying t)
  apply unaryFunctor d.underlying
  unfold QuiverEvaluation.MapsTo
  rw [Diagram.send_strict]
  have hb := slots 0
  unfold LiftedDiagram.slot at hb
  rw [slot_oneSite, b.atArrow_id] at hb
  rw [← hb]
  exact cert.comparableResolvedTangle d.apt.valid full b slots

abbrev bareSites (r : ∀ i, Site (L i)) (i : Fin 2) :=
  (r (i == 1)).forgetWeights

lemma exists_binaryFunctor_of_stationaryOp (A : Term d.labelFamily True r s)
    (a : StationaryOp (bareSites r) s.forgetWeights) (full : ∀ i, i ∈ a.dom)
    (spec : ∀ x : ∀ i, ClosedTerm d.labelFamily True (r i).forgetWeights,
      let z := fun i : Fin 2 => x (i == 1)
      a.join z = (d.forgetfulLabels.term A).plug x ∧
      a.partialContext z ⟨0, full 0⟩ = (d.forgetfulLabels.term A).partialSubstitution x false ∧
      a.partialContext z ⟨1, full 1⟩ = (d.forgetfulLabels.term A).partialSubstitution x true) :
    ∃ (h : BinaryFunctor d.unrestrictedTransport.functorialAction A)
      (k : (categoryAt d.evaluator (r false) ⊗ categoryAt d.evaluator (r true)).marked ⟶
            (d.evaluator.dgFiber (inputContext (bareSites r))).marked),
      k ≫ strict (QuiverEvaluation.split d.toRealizationHypotheses (lrCuts (bareSites r))) = 𝟙 _ ∧
      h.op.underlying.markedMap = k ≫ strict (d.evaluator.activeMap (a.active full)) := by
  let scripts := fun p : (pairQuiver d.underlying r).Vert => d.forgetInputs (r := r) p.1 p.2
  let feed :
      ∀ i, QuiverEvaluation.Diagram (pairQuiver d.underlying r) (categoryAt d.evaluator (r i)) :=
    both (leftDiagram d.underlying r) (ordinaryTheory d.underlying r)
  have cert : OperationDiagram d.finiteTransport.toContextAction a (fun p i => scripts p (i == 1))
      (fun i => feed (i == 1)) (evaluatedPair (s := s) d.underlying d.unrestrictedTransport.toContextAction A) := by
    refine ⟨(fun _ _ => d.finite_fibers_forget _), ?_, ?_, ?_⟩
    · intro i p
      fin_cases i <;> rfl
    · exact fun p => congrArg d.evaluation.eval
        ((spec _).1.trans (d.shadeJoin A p.1 p.2))
    intro e
    cases e with
    | high x e =>
      refine ⟨⟨1, full 1⟩, ?_, e.val, rfl, ?_⟩
      · intro i ne
        fin_cases i
        · exact ⟨rfl, rfl⟩
        · exact (ne rfl).elim
      unfold scripts
      rw [(spec _).2.2, d.shadeHigh]
      exact d.map_context_forget (A.high x) (x := e.x) (y := e.y) e.val
    | low e y =>
      refine ⟨⟨0, full 0⟩, ?_, e.val, rfl, ?_⟩
      · intro i ne
        fin_cases i
        · exact (ne rfl).elim
        · exact ⟨rfl, rfl⟩
      unfold scripts
      rw [(spec _).2.1, d.shadeLow]
      exact d.map_context_forget (A.low y) (x := e.x) (y := e.y) e.val
  obtain ⟨b, slots⟩ := LiftedDiagram.array (S := d.evaluator) (t := bareSites r)
    (fun i => feed (i == 1))
  obtain ⟨k, hk⟩ :=
    (surjectiveEquivalence_split d.toRealizationHypotheses (lrCuts (bareSites r))).lift (𝟙 _)
  have p :
      QuiverEvaluation.MapsTo ((leftDiagram d.underlying r).pair (ordinaryTheory d.underlying r))
        b.diagram k := by
    change QuiverEvaluation.MapsTo ((feed ((0 : Fin 2) == 1)).pair (feed ((1 : Fin 2) == 1))) _ _
    rw [← slots, ← slots]
    exact b.tie d.toRealizationHypotheses _ _ hk
  obtain ⟨h, g⟩ := binaryFunctor (W := d.unrestrictedTransport.functorialAction) d.underlying A
    ((p.run _).isomorphic (cert.comparableResolvedTangle d.apt.valid full b slots))
  exact ⟨h, k, hk, g⟩

lemma exists_unary (A : Context d.labelFamily True t s) :
    Nonempty (UnaryFunctor d.unrestrictedTransport.functorialAction A) := by
  obtain ⟨z, a, full, spec⟩ :=
    Realization.exists_stationaryOp_of_context (x := d.forgetfulLabels.term A) (d.law.context A.hasFiniteFibers_false)
  let script :=
    fun x : ClosedTerm d.labelFamily True t => addLine (d.forgetfulLabels.closedTerm x) z.line
  let feed : ∀ i, QuiverEvaluation.Diagram (unaryQuiver d.underlying t)
      (categoryAt d.evaluator (addSite t.forgetWeights z.site i)) :=
    Fin.cases (evalTerm d.underlying t) (fun i => .freeze (d.evaluation.eval (z.line i)))
  have cert : OperationDiagram d.finiteTransport.toContextAction a script feed
      (evalUnary (s := s) d.underlying d.unrestrictedTransport.toContextAction A) := by
    refine ⟨(fun j => addLine_hasFiniteFibers (d.finite_fibers_forget j)
          (fun _ => Term.HasFiniteFibers.atom _)),
      Fin.cases (fun _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
    · exact fun x => congrArg d.evaluation.eval
        ((spec _).1.trans (d.forgetfulLabels.fill A x).symm)
    intro e
    refine ⟨⟨0, full 0⟩, Fin.cases (fun n => (n rfl).elim) (fun _ _ => ⟨rfl, rfl⟩),
      e.val, rfl, ?_⟩
    unfold script
    rw [(spec _).2]
    exact d.map_context_forget A (x := e.x) (y := e.y) e.val
  obtain ⟨b, slots⟩ := LiftedDiagram.array feed
  have p : Reaches (evalTerm d.underlying t) b.diagram := by
    change Reaches (feed 0) _
    rw [← slots]
    refine b.reaches_of_one_variable d.toRealizationHypotheses (fun i => ?_)
    rw [slots]
    exact ⟨_, Isomorphic.refl _⟩
  obtain ⟨_, hp⟩ := p
  obtain ⟨h, _⟩ := unaryFunctor (W := d.unrestrictedTransport.functorialAction) d.underlying A
    ((hp.run _).isomorphic (cert.comparableResolvedTangle d.apt.valid full b slots))
  exact ⟨h⟩

lemma exists_binary (A : Term d.labelFamily True r s) :
    Nonempty (BinaryFunctor d.unrestrictedTransport.functorialAction A) := by
  obtain ⟨_, _, v, z, a, full, fz, lay⟩ := binary_layout (d.finite_fibers_forgetTerm A)
    (show false ≠ true by decide)
    (fun i => .of _ ((r i).forgetWeights.exists_regularTangle.some))
    (by intro i h k; cases i <;> contradiction)
  let scripts := fun p : (pairQuiver d.underlying r).Vert => d.forgetInputs (r := r) p.1 p.2
  let script := fun p => addLine (scripts p false) (addLine (scripts p true) z)
  let feed : ∀ i, QuiverEvaluation.Diagram (pairQuiver d.underlying r)
      (categoryAt d.evaluator (addSite (r false).forgetWeights (addSite (r true).forgetWeights v) i)) :=
    Fin.cases (leftDiagram d.underlying r) (Fin.cases (ordinaryTheory d.underlying r)
      (fun i => .freeze (d.evaluation.eval (z i))))
  have spec p := lay (scripts p) (by intro i h k; cases i <;> contradiction)
  have cert : OperationDiagram d.finiteTransport.toContextAction a script feed
      (evaluatedPair (s := s) d.underlying d.unrestrictedTransport.toContextAction A) := by
    refine ⟨fun p => addLine_hasFiniteFibers (d.finite_fibers_forget p.1)
        (addLine_hasFiniteFibers (d.finite_fibers_forget p.2) fz),
      Fin.cases (fun _ => rfl) (Fin.cases (fun _ => rfl) (fun _ _ => rfl)), ?_, ?_⟩
    · exact fun p => congrArg d.evaluation.eval
        ((spec _).1.trans (d.shadeJoin A p.1 p.2))
    intro e
    cases e with
    | high x e =>
      refine ⟨⟨Fin.succ 0, full _⟩,
        Fin.cases (fun _ => ⟨rfl, rfl⟩)
          (Fin.cases (fun n => (n rfl).elim) (fun _ _ => ⟨rfl, rfl⟩)), e.val, rfl, ?_⟩
      unfold script
      rw [(spec _).2.2]
      unfold scripts
      rw [d.shadeHigh]
      exact d.map_context_forget (A.high x) (x := e.x) (y := e.y) e.val
    | low e y =>
      refine ⟨⟨0, full _⟩,
        Fin.cases (fun n => (n rfl).elim)
          (Fin.cases (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)), e.val, rfl, ?_⟩
      unfold script
      rw [(spec _).2.1]
      unfold scripts
      rw [d.shadeLow]
      exact d.map_context_forget (A.low y) (x := e.x) (y := e.y) e.val
  obtain ⟨b, slots⟩ := LiftedDiagram.array feed
  have p :
      Reaches ((leftDiagram d.underlying r).pair (ordinaryTheory d.underlying r)) b.diagram := by
    change Reaches ((feed 0).pair (feed (Fin.succ 0))) _
    rw [← slots, ← slots]
    refine b.reaches_of_two_variables d.toRealizationHypotheses (fun i => ?_)
    rw [slots]
    exact ⟨_, Isomorphic.refl _⟩
  obtain ⟨_, hp⟩ := p
  obtain ⟨h, _⟩ := binaryFunctor (W := d.unrestrictedTransport.functorialAction) d.underlying A
    ((hp.run _).isomorphic (cert.comparableResolvedTangle d.apt.valid full b slots))
  exact ⟨h⟩

end ExtendedRealization

end

end OAI.Geometry.Skein.WeightedTangle.Realization
