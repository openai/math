import OAI.CategoryTheory.WeightedDiagram.CompletionMaps
import OAI.Geometry.Skein.WeightedTangle.LiftedTerms.Comparison
import OAI.Geometry.Skein.WeightedTangle.PoleClearing
import OAI.Geometry.Skein.WeightedTangle.Realization.TwistSymmetries

/-!
A Morita comparison lifts constant arrows to the enhanced twist. Conjugating by the comparison
identifies their reductions.
-/

namespace OAI.Geometry.Skein.WeightedTangle.LiftedTerms

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

open Realization EnhancedComparison
open SpatialAlgebra OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved

section
open OAI.CategoryTheory.DG.DGCat
variable {X Y : DGCat}

/-- Isomorphic up to a shift. -/
def ShiftEquivalent (X : DGCat) (x y : X.Obj) : Prop :=
  ∃ d, Nonempty (X.bundled.ShiftedIso x y d)

namespace ShiftEquivalent
variable {x y z : X.Obj}

lemma iso (h : X.bundled.Isomorphic x y) : ShiftEquivalent X x y :=
  ⟨_, ⟨h.some.change⟩⟩

lemma symm (h : ShiftEquivalent X x y) : ShiftEquivalent X y x := by
  obtain ⟨_, ⟨f⟩⟩ := h
  exact ⟨_, ⟨f.symm⟩⟩

lemma trans (h : ShiftEquivalent X x y) (k : ShiftEquivalent X y z) : ShiftEquivalent X x z := by
  obtain ⟨_, ⟨f⟩⟩ := h; obtain ⟨_, ⟨g⟩⟩ := k
  exact ⟨_, ⟨f.trans g⟩⟩

lemma map (f : X ⟶ Y) (h : ShiftEquivalent X x y) : ShiftEquivalent Y (f.obj x) (f.obj y) := by
  obtain ⟨_, ⟨a⟩⟩ := h
  exact ⟨_, ⟨a.map (quasiFunctor f)⟩⟩

lemma lift (f : X ⟶ Y) (done : X.bundled.IsComplete) (t : Y.Obj)
    (h : ShiftEquivalent Y (f.obj x) t) :
    ∃ w, Y.bundled.Isomorphic (f.obj w) t := by
  obtain ⟨d, ⟨g⟩⟩ := h
  obtain ⟨s⟩ := done.shift
  refine ⟨s.obj d x, ⟨Morita.BundledCategory.ShiftedIso.iso ?_⟩⟩
  rw [← add_neg_cancel d]
  exact ((s.iso d x).map (quasiFunctor f)).symm.trans g

end ShiftEquivalent

variable {P Q : WithPotential}

/-- Lifting across a `QuasiFullyFaithful` map of potentials. -/
lemma bridge (f : P ⟶ Q) (ff : QuasiFullyFaithful f.hom) (d : P.cat.bundled.IsComplete)
    (x : P.cat.Obj) (y : (twist.obj Q).Obj)
    (h : ShiftEquivalent Q.cat (f.hom.obj x) y.obj) :
    ∃ u, (twist.obj Q).bundled.Isomorphic ((twist.map f).obj u) y := by
  obtain ⟨w, ⟨e⟩⟩ := h.lift _ d _
  obtain ⟨α, mc, a, ag, ai, _⟩ := f.sends.pull (y := y) e.degree ⟨_, e.inverse_laws⟩
    ((quasi_iff_total _).mp (ff w w))
  exact ⟨⟨w, α, mc⟩, iso_of_homologyInverse ag ai⟩

abbrev reduce (r : X ⟶ twist.obj P) : X ⟶ P.cat := r ≫ WithPotential.specialize.app _

/-- A strict square over the drop factors through twist of a map of potentials. -/
structure CommutesAfterTwisting (e : X ⟶ Y) (f : P ⟶ Q)
    (r : X ⟶ twist.obj P) (s : Y ⟶ twist.obj Q) : Prop where
  square : r ≫ twist.map f = e ≫ s
  left : MoritaEquivalence (reduce r)
  right : QuasiFullyFaithful (reduce s)
  complete : P.cat.bundled.IsComplete

namespace CommutesAfterTwisting
variable {e : X ⟶ Y} {f : P ⟶ Q} {r : X ⟶ twist.obj P} {s : Y ⟶ twist.obj Q}
  (g : CommutesAfterTwisting e f r s)
include g

lemma plain : reduce r ≫ f.hom = e ≫ reduce s := by
  unfold reduce
  erw [Category.assoc, ← WithPotential.specialize.naturality f, ← Category.assoc, g.square,
    Category.assoc]

lemma ff (h : QuasiFullyFaithful e) : QuasiFullyFaithful f.hom :=
  QuasiFullyFaithful.right (by rw [g.plain]; exact h.comp g.right) g.left

lemma strong (h : QuasiFullyFaithful e) : QuasiFullyFaithful (twist.map f) :=
  twist_ff (g.ff h) _

lemma exists_preimage (h : QuasiFullyFaithful e) (x : X.Obj) (y : (twist.obj Q).Obj)
    (l : ShiftEquivalent Q.cat ((reduce s).obj (e.obj x)) y.obj) :
    ∃ u, (twist.obj Q).bundled.Isomorphic ((twist.map f).obj u) y :=
  bridge f (g.ff h) g.complete ((reduce r).obj x) y (by
    change ShiftEquivalent _ ((reduce r ≫ f.hom).obj x) _
    rw [g.plain]
    exact l)

end CommutesAfterTwisting

lemma transfer_comp {Z : DGCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x y : X.Obj} (v : BarGluing.DGHom X x y) :
    transfer (f ≫ g) v = transfer g (transfer f v) := by
  change mapH (CochainMap.comp _ _) _ = _
  rw [mapH_comp]
  rfl

abbrev carry (f : X ⟶ Y) {x y : X.Obj} {a b : Y.Obj} (p : f.obj x = a) (q : f.obj y = b)
    (u : BarGluing.DGHom X x y) : BarGluing.DGHom Y a b :=
  mapH (DGCat.on f p q) u

abbrev w₁ (a : (twist.obj P).Obj) : BarGluing.DGHom (twist.obj P) a a :=
  parameterClass (l := false) (P := P.P) a (-1) AllowedPole.w

lemma peel (r : X ⟶ twist.obj P) (ff : QuasiFullyFaithful (reduce r))
    {x y : X.Obj} {a b : (twist.obj P).Obj} (p : r.obj x = a) (q : r.obj y = b)
    (u : BarGluing.DGHom (twist.obj P) a b) :
    ∃ z, ∃ (v : BarGluing.DGHom (twist.obj P) a b), u = carry r p q z + w₁ b ⋄ v := by
  cases p; cases q
  obtain ⟨z, h⟩ := transfer_surj _ ff x y (transfer (WithPotential.specialize.app _) u)
  obtain ⟨v, e⟩ := PoleClearing.divides (u - transfer r z) (by
    change transfer (WithPotential.specialize.app _) _ = 0
    rw [map_sub, ← transfer_comp, ← h]; exact sub_self _)
  exact ⟨z, v, sub_eq_iff_eq_add'.mp e⟩

end

section
variable {A B C : DGCat} {x y : A.Obj}
    {m n m' n' : BundledGrassmannHom B} {i j : B.Obj}

def conjugateReduction (f : A ⟶ B) (p : IsoFromTo m (f.obj x) i) (q : IsoFromTo n (f.obj y) j) :
    Morita.CohomologyMap (A.bundled.homComplex x y) (B.bundled.homComplex i j) :=
  (Morita.CohomologyMap.atRight (Morita.IndexedCategory.compPair ..) p.iso.inv_degree).comp
    ((Morita.CohomologyMap.atLeft (Morita.IndexedCategory.compPair ..) q.gr).comp (transfer f))

lemma conjugateReduction_apply (f : A ⟶ B) (p : IsoFromTo m (f.obj x) i)
    (q : IsoFromTo n (f.obj y) j)
    (u : BarGluing.DGHom A x y) :
    conjugateReduction f p q u = q.val ⋄ transfer f u ⋄ p.iso.inv :=
  Morita.cohomComp_assoc ..

lemma conjugateReduction_comp (r : A ⟶ C) (f : C ⟶ B)
    {a b : C.Obj} (α : r.obj x = a) (β : r.obj y = b)
    (p : IsoFromTo m (f.obj a) i) (q : IsoFromTo n (f.obj b) j)
    (u : BarGluing.DGHom A x y) :
    conjugateReduction f p q (carry r α β u) = conjugateReduction (r ≫ f) (α.symm ▸ p)
      (β.symm ▸ q) u := by
  cases α; cases β
  rw [conjugateReduction_apply, conjugateReduction_apply, transfer_comp]
  rfl

lemma conjugateReduction_congr {f g : A ⟶ B}
    {p : IsoFromTo m (f.obj x) i} {q : IsoFromTo n (f.obj y) j}
    {p' : IsoFromTo m' (g.obj x) i} {q' : IsoFromTo n' (g.obj y) j}
    (e : f = g) (h : m = m') (k : n = n') (u : BarGluing.DGHom A x y) :
    conjugateReduction f p q u = conjugateReduction g p' q' u := by
  cases e; cases h; cases k; rfl

end

namespace CommutesAfterTwisting
variable {P Q : WithPotential} {f : P ⟶ Q} {a b : (twist.obj P).Obj}
    {m n m' n' : BundledGrassmannHom (twist.obj Q)} {i j : (twist.obj Q).Obj}
    (p : IsoFromTo m ((twist.map f).obj a) i) (q : IsoFromTo n ((twist.map f).obj b) j)

lemma conjugateReduction_w₁ (v : BarGluing.DGHom (twist.obj P) a b) :
    conjugateReduction (twist.map f) p q (w₁ b ⋄ v) = w₁ j ⋄ conjugateReduction
      (twist.map f) p q v := by
  have h : transfer (twist.map f) (w₁ b) = w₁ _ := WithPotential.Tw_parameterClass ..
  have k : w₁ j ⋄ q.val = q.val ⋄ w₁ _ := parameterClass_comm ..
  rw [conjugateReduction_apply, conjugateReduction_apply, transfer_mul, h, Morita.cohomComp_assoc,
      ← Morita.cohomComp_assoc (w₁ j), k, Morita.cohomComp_assoc]

variable {A B : DGCat} {e : A ⟶ B} {r : A ⟶ twist.obj P} {s : B ⟶ twist.obj Q}

lemma lift_hom (g : CommutesAfterTwisting e f r s)
    {x y : A.Obj} (α : r.obj x = a) (β : r.obj y = b)
    (p' : IsoFromTo m' (s.obj (e.obj x)) i) (q' : IsoFromTo n' (s.obj (e.obj y)) j)
    (h : m = m') (k : n = n')
    (u : BarGluing.DGHom (twist.obj P) a b) :
    ∃ v z, conjugateReduction (twist.map f) p q u =
      q'.val ⋄ transfer s (transfer e z) ⋄ p'.iso.inv +
        w₁ j ⋄ conjugateReduction (twist.map f) p q v := by
  obtain ⟨z, v, rfl⟩ := peel _ g.left.1 α β u
  refine ⟨v, z, ?_⟩
  rw [map_add, conjugateReduction_w₁, ← conjugateReduction_apply]
  conv_rhs => rw [show transfer e z = carry e rfl rfl z from rfl]
  rw [conjugateReduction_comp, conjugateReduction_comp]
  rw [conjugateReduction_congr g.square h k]

end CommutesAfterTwisting

open Realization.BareComparison Realization.BareComparison.PartialComparison Realization.Twisting
universe w w'
variable {c : EnhancedBoundary}

section
variable {A : OrdinaryTheory} {T : TwistedTheory A} {S : SectionSystem.{w} SiteContexts}
  {V : SectionSystem.{w'} EnhancedInputs}
variable (L : ComparisonSpan T S V)

lemma ComparisonSpan.forget_eq_bareValue (x : DecoratedTangle c.boundary)
    {q : OperationEvaluation L.evaluation True} (ext : ExtendEvaluation.Extends q L.opEvaluation) :
    (L.actual x).comparison = bareValue q x.forget := by
  rw [L.actual_comparison, ext _ nilUp]
  refine opIso_nullaryValue _ _ _ ?_ _ _
  let a : ∀ i, MarkedLift T (zero i).boundary := fun i => Fin.elim0 i
  rw [show (fun i => Fin.elim0 i) = fun i => (a i).x by
        funext i; exact Fin.elim0 i, ← EnhancedOp.x_applyToLifts, form_nullaryOp]
  rfl

/-- `EnhancedInputs` pullback. -/
abbrev pullToEnhanced := enhancedFunctor_tight.toPreservesCuts.pull DGCat

lemma actOnObjects_nullaryOp (x : DecoratedTangle c.boundary) (m) :
    actOnObjects (enhancedFunctor.map (nullaryOp x).singletonOp) m = (ofObject x).singleton :=
  rfl

variable {F : GlobalDiagram .lifted}

def inducedMap (g : PartialComparison (pullToEnhanced.obj F) V) (c : EnhancedBoundary)
    (h : g.Good (singletonInput c)) :
    (actual F c.boundary).toCategory ⟶ enhancedCategory V c :=
  actualInclusion F c.boundary ≫ g.app h

lemma ComparisonSpan.actual_inducedMap (g : PartialComparison (pullToEnhanced.obj F) V)
    (h : g.Good (singletonInput c))
    (x : DecoratedTangle c.boundary) :
    (L.actual x).seed = (LiftedTerms.inducedMap g c h).obj x :=
  g.exposes (c := enhancedFunctor_tight.toPreservesCuts) (nullaryOp x).singletonOp
    (inferInstanceAs (IsEmpty (Fin 0))) _ h (actOnObjects_nullaryOp x) L.emptyEntry

end

variable {G : GlobalDiagram .bare} {d : MoritaRealization G} {K : TwistData d}
  {S : PhasePair} {i : S.globalDiagram .bare ⟶ G}
  {U : SectionSystem.{w} EnhancedInputs} {V : TwistedSystem U}

abbrev forgetfulEmbedding (K : TwistData d) (i : S.globalDiagram .bare ⟶ G)
    (c : EnhancedBoundary) :=
  (twistedComparison i K.works).composite c.profile ((twistedComparison_ready i K.works).ok _
      c.forgetWeights_nonempty)

structure ComparisonLift (V : TwistedSystem U) (K : TwistData d) (i : S.globalDiagram .bare ⟶
      G) where
  comparison : PartialComparison (pullToEnhanced.obj (S.globalDiagram .lifted)) V.twistSystem
  all (c : EnhancedBoundary) : comparison.Good (singletonInput c)
  app (x : EnhancedInputs) : V.curvedFiber x ⟶ K.twistDiagram.curvedFiber (forgetfulFunctor.obj x)
  cable : SystemMapOn false forgetfulFunctor V.twistSystem K.twistDiagram.twistSystem (fun x => twist.map (app x))
  commutesAfterTwisting (c : EnhancedBoundary) :
    CommutesAfterTwisting (S.forgetPhaseBackground c.boundary) (app (singletonInput c)) (LiftedTerms.inducedMap comparison c (all c)) (forgetfulEmbedding K i c)

namespace ComparisonLift
variable (a : ComparisonLift V K i)
variable (r : LocalizedEvaluation K)

abbrev comparisonSpan : ComparisonSpan r.theory K.twistDiagram.twistSystem V.twistSystem where
  forgetful := a.cable.systemMap
  evaluation := r.twistedEvaluation
  opEvaluation := r.extendedOpEvaluation

def identityComparison :
    EvaluationComparison r.theory r.twistedEvaluation r.twisted.transport.toContextAction where
  map := .id _
  map_one _ := rfl
  map_mul _ _ := rfl
  act _ _ _ _ := rfl

lemma ff (h : (WeightedTangle.forgetEnhancement S).FF c.boundary) :
    DGCat.QuasiFullyFaithful (S.forgetPhaseBackground c.boundary) :=
  fun x y => (quasi_iff_total _).mpr (h x y)

lemma fullyFaithful : (a.comparisonSpan r).FullyFaithful (WeightedTangle.forgetEnhancement S) :=
  fun _ h => (a.commutesAfterTwisting _).strong (ff h)

lemma image (x : DecoratedTangle c.boundary) :
    IsoFromTo (bareValue r.twisted.opIso x.forget) ((forgetfulEmbedding K i c).obj x.forget)
      (r.twistedEvaluation.eval (.weightZero K.labels x.forget)) :=
  (twistedComparison i K.works).image r.twisted.opIso x.forget _

lemma lifts_reductions :
    (a.comparisonSpan r).HasReducingLifts (WeightedTangle.forgetEnhancement S) := by
  intro c z h fits
  apply (a.commutesAfterTwisting c).exists_preimage (ff h) z.w
  have image := ComparisonLift.image (i := i) r z.w
  refine ((ShiftEquivalent.iso ⟨image.iso⟩).map (K.twistDiagram.reduction.app _)).trans ?_
  change ShiftEquivalent _ ((K.twistDiagram.entry _).obj (d.theory.interpretation.eval
        (K.forgetfulLabels.closedTerm (.weightZero K.labels z.w.forget))))
    ((K.twistDiagram.entry _).obj (d.theory.interpretation.eval (K.forgetfulLabels.closedTerm z.x)))
  erw [Twisting.forgetWeight K.forgetfulLabels z.w.forget]
  exact ShiftEquivalent.map _ (ShiftEquivalent.symm fits)

section
variable {A : OrdinaryTheory} {G₀ : BareTheory} {R : DenseEmbedding G₀ A} {T : TwistedTheory A}
  {D : ForgetfulTheory G₀}
    {I : IntegralConstants R T} {H : LaurentExpansion R T}
    {x y : DecoratedTangle c.boundary}

def PreservesConstants (D : ForgetfulTheory G₀) (I : IntegralConstants R T) {X : Type}
    (pass : X → T.integralHom x.forget y.forget) : Prop :=
  ∀ u, ∃ v z, pass u = I.const (D.map (a := x) (b := y) z) +
    T.inversePower false _ _ AllowedPole.w ⋄ pass v

lemma coefficient_in_range (al : I.Align H)
    {X : Type} (pass : X → T.integralHom x.forget y.forget)
    (sw : PreservesConstants (x := x) (y := y) D I pass) (u : X) (n) :
    H.expand (T.localizeHom (pass u)) n ∈ range (D.map (a := x) (b := y)) := by
  refine Image_of_repeated_lift D H (fun v => v ∈ range pass) ?_ (pass u) ⟨u, rfl⟩ n
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, z, e⟩ := sw u
  refine ⟨pass v, z, ⟨v, rfl⟩, ?_⟩
  rw [e, map_add]
  erw [T.localization.map_mul, T.localizesPower]
  rw [al]
  rfl

end

abbrev follow (x y : DecoratedTangle c.boundary)
    (u : (a.comparisonSpan r).seedArrow ((a.comparisonSpan r).actual x)
        ((a.comparisonSpan r).actual y)) :
    r.theory.integralHom x.forget y.forget :=
  (a.comparisonSpan r).pass ((a.comparisonSpan r).actual x) ((a.comparisonSpan r).actual y) u

variable (ki : ∀ j, DGCat.MoritaEquivalence (i.app j))

lemma preservesConstants (x y : DecoratedTangle c.boundary) :
    PreservesConstants (x := x) (y := y) (WeightedTangle.forgetEnhancement S)
      (r.integralConstants i (S.isLocal .bare) ki) (a.follow r x y) :=
  let L := a.comparisonSpan r
  (a.commutesAfterTwisting c).lift_hom (L.actual x).isIso (L.actual y).isIso
    (L.actual_inducedMap _ _ x).symm (L.actual_inducedMap _ _ y).symm
    (ComparisonLift.image r x) (ComparisonLift.image r y)
    (L.forget_eq_bareValue x r.prolong) (L.forget_eq_bareValue y r.prolong)

variable {H : LaurentExpansion (d.denseEmbedding (S.isLocal .bare) i ki) r.theory}

lemma preservesExpansion (al : (r.integralConstants i (S.isLocal .bare) ki).Align H) :
    (a.comparisonSpan r).PreservesExpansion (ComparisonLift.identityComparison r)
      (WeightedTangle.forgetEnhancement S) H := by
  intro c x y v f eq
  have ef : f = a.follow r x y v := eq
  rw [ef]
  exact coefficient_in_range al _ (a.preservesConstants r ki x y) v

include a in
def comparisonIso (al : (r.integralConstants i (S.isLocal .bare) ki).Align H) :
    LiftCompatibility (WeightedTangle.forgetEnhancement S) H := by
  let n := (a.comparisonSpan r).enhancedRealization (ComparisonLift.identityComparison r) r.valid
    (a.lifts_reductions r) (a.fullyFaithful r) (a.preservesExpansion r ki al)
  exact n.liftCompatibility (fun u => r.localizationAtW.clears u)

end ComparisonLift

namespace ConstantLift
open Category OAI.CategoryTheory.WeightedDiagram OAI.CategoryTheory.DG.DGCat
variable {h : EnhancedSewing.PhaseMode} {F F' : GlobalDiagram h}
  {M : Manifold.Collars.CollaredPiece 2}

abbrev includeAt (f : F ⟶ F') (b : Background h M) :
    (actual F b).toCategory ⟶ F'.obj (SpatialAlgebra.singleton (vertex b)) :=
  actualInclusion F b ≫ f.app _

lemma morita_comp {X Y Z : DGCat} {f : X ⟶ Y} {g : Y ⟶ Z}
    (kf : MoritaEquivalence f) (kg : MoritaEquivalence g) : MoritaEquivalence (f ≫ g) :=
  ⟨kf.1.comp kg.1, kf.2.comp kg.2⟩

lemma morita (k : IsLocal F) (f : F ⟶ F') (m : ∀ x, MoritaEquivalence (f.app x))
    (b : Background h M) : MoritaEquivalence (includeAt f b) :=
  morita_comp (morita_comp (dk_iso (toVertexFiber F b)).morita
    (dk_fiberInclusion k.labelsEssSurj (vertex b)).morita) (m _)

lemma erase_micro (e : ForgetPhase F G) (b : Background h M) :
    e.forgetPhase b ≫ actualInclusion G b.forget = actualInclusion F b ≫ e.app _ := by
  unfold actualInclusion fiberInclusion
  erw [e.forgetPhase_enter_assoc, e.fiberArrow_enter_assoc, e.labelledDiagramArrow_ptr]
  simp only [Category.assoc]

def restrictEnhanced {F : GlobalDiagram .lifted} (e : ForgetPhase F G) :
    pullToEnhanced.obj F ⟶ forgetfulFunctor_tight.toPreservesCuts.pullObj
      (RealizationHypotheses.sitePresheaf G) where
  app x := e.app (enhancedFunctor.obj x)
  natural a := by
    refine (e.natural (enhancedFunctor_tight.active a)).trans ?_
    change _ ≫ G.map _ = _ ≫ G.map _
    simp only [balance_map]
  unit z := e.unit (enhancedFunctor_tight.blank _ z)
  split c := by
    refine Eq.trans ?_ (e.split (enhancedFunctor_tight.cuts c))
    change _ ≫ G.split _ = _ ≫ G.split _
    simp only [balance_map]

lemma square (g : MarkedCompletion i) (c : EnhancedBoundary) :
    includeAt g.g c.boundary ≫ (restrictEnhanced g.erase).app (singletonInput c) =
      S.forgetPhaseBackground c.boundary ≫ includeAt i c.boundary.forget := by
  have e := congrArg (fun n => n.app (SpatialAlgebra.singleton (vertex c.boundary))) g.square
  unfold includeAt
  erw [← Category.assoc (S.forgetPhaseBackground c.boundary), erase_micro]
  simp only [Category.assoc]
  exact congrArg (actualInclusion (S.globalDiagram .lifted) c.boundary ≫ ·) e

section
universe j k
variable {J : Type j} [Category.{k} J] [HasProjections J]
    {N : SectionSystem.{w} J} (B : TwistedSystem N)
    {x : J} (p : (B.curvedFiber x).P.IsZero)

lemma morita_reduction {A : DGCat} (u : A ⟶ N.dgFiber x)
    (m : MoritaEquivalence u) (h : B.Compatible) :
    MoritaEquivalence (reduce (u ≫ constantEmbedding B p)) := by
  have k : p.entry false ≫ WithPotential.specialize.app _ = 𝟙 _ := rfl
  unfold reduce constantEmbedding
  erw [Category.assoc, Category.assoc, k, Category.comp_id]
  exact morita_comp m (h.dk _).morita

variable {W : SectionSystem.{w'} SiteContexts} {C : TwistedSystem W}
    (f : TwistedSystem.Map false forgetfulFunctor TwistComparison.identity V C)

lemma commutes_with_twist (x) : f.twistMap.app x = twist.map (f.app x) :=
  Category.comp_id _

lemma window_commutesAfterTwisting (x)
    (p : (V.curvedFiber x).P.IsZero) (q : (C.curvedFiber (forgetfulFunctor.obj x)).P.IsZero)
    {A B : DGCat} (u : A ⟶ U.dgFiber x) (v : B ⟶ W.dgFiber (forgetfulFunctor.obj x)) (e : A ⟶ B)
    (m : MoritaEquivalence u) (n : MoritaEquivalence v)
    (k : u ≫ f.sourceMap.app x = e ≫ v)
    (d : (U.dgFiber x).bundled.IsComplete) (h : V.Compatible) (l : C.Compatible) :
    CommutesAfterTwisting e (f.app x) (u ≫ constantEmbedding V p) (v ≫ constantEmbedding C q) where
  square := by
    rw [← commutes_with_twist]
    exact constantEmbedding_natural f preservesZeroPotential_ordinary x p q u v e k
  left := morita_reduction _ p u m h
  right := (morita_reduction _ q v n l).1
  complete := (h.dk _).morita.moritaComplete d

end

attribute [local instance] DGCat.relativeDK
variable (g : MarkedCompletion i)

lemma has_transport : SegalCondition (pullToEnhanced.obj g.L) :=
  g.completeSegal.segal.pull enhancedFunctor_tight.toPreservesCuts

structure TrivialPotentialLift (g : MarkedCompletion i) where
  twistDiagram : TwistedSystem (sections (has_transport g))
  validTwist : twistDiagram.Compatible
  forgetWeights (x : EnhancedInputs) : (twistDiagram.curvedFiber x).P.IsZero

variable {g}

namespace TrivialPotentialLift
variable (W : TrivialPotentialLift g)

def comparison :
    PartialComparison (pullToEnhanced.obj (S.globalDiagram .lifted)) W.twistDiagram.twistSystem :=
  ((BareComparison.negative (has_transport g)).applyTwist W.twistDiagram W.validTwist
      (fun {_} _ => W.forgetWeights _)).pre (pullToEnhanced.map g.g)

lemma all (x : EnhancedInputs) : W.comparison.Good x := ⟨trivial, W.forgetWeights _⟩

lemma inducedMap_eq (c : EnhancedBoundary) :
    LiftedTerms.inducedMap W.comparison c (W.all _) = includeAt g.g c.boundary ≫
      constantEmbedding W.twistDiagram (W.forgetWeights (singletonInput c)) :=
  rfl

lemma forgetfulEmbedding_eq (c : EnhancedBoundary) :
    forgetfulEmbedding K i c = includeAt i c.boundary.forget ≫ constantEmbedding K.twistDiagram
      (K.trivialWithoutPorts (x := oneSite c.profile) (fun _ _ => rfl)) :=
  rfl

structure Along (Z : TwistedSystem d.evaluator) where
  f : TwistedSystem.Map false forgetfulFunctor TwistComparison.identity W.twistDiagram Z
  eq (x : EnhancedInputs) : f.sourceMap.app x = (restrictEnhanced g.erase).app x

def comparisonLift (mi : ∀ j, MoritaEquivalence (i.app j)) (a : W.Along (d := d) K.twistDiagram) :
    ComparisonLift W.twistDiagram K i where
  comparison := W.comparison
  all _ := W.all _
  app := a.f.app
  cable := SystemMapOn.atApp a.f.twistMap (commutes_with_twist a.f)
  commutesAfterTwisting c := by
    rw [inducedMap_eq, forgetfulEmbedding_eq]
    refine window_commutesAfterTwisting a.f (singletonInput c) _ _ _ _ _
      (morita (S.isLocal _) _ g.morita _) (morita (S.isLocal _) _ mi _) ?_
      (g.completeSegal.completeAtUnary ?_) W.validTwist K.validTwist
    · rw [a.eq]
      exact square g c
    · change Nat.card (Fin 1) = 1
      exact Nat.card_fin _

end TrivialPotentialLift

lemma valid_zero_potential (g : MarkedCompletion i) :
    (Resolution.constant (pullToEnhanced.obj g.L)).SegalResolution :=
  Resolution.constant_segalResolution (has_transport g)

def trivialPotentialLift (g : MarkedCompletion i) : TrivialPotentialLift g where
  twistDiagram := (valid_zero_potential g).twistedSystem
  validTwist := (valid_zero_potential g).compatible
  forgetWeights _ := (valid_zero_potential g).curvatureZero (Resolution.constant_zeroAtVertex _ _)

lemma dark_forgetfulFunctor (x : EnhancedInputs) : Twisting.HasNoPorts (forgetfulFunctor.obj x) :=
  fun _ _ => rfl

def along (g : MarkedCompletion i) (d : MoritaRealization G)
    {X : Resolution (RealizationHypotheses.sitePresheaf G)}
    (f : X.SegalResolution) (hush : ∀ x, Twisting.HasNoPorts x → ZeroAtVertex (X.diagram.obj x)) :
    (trivialPotentialLift g).Along (d := d) f.twistedSystem where
  f := Resolution.Map.across forgetfulFunctor_tight
    (Resolution.fromConstant _ (restrictEnhanced g.erase) (fun x => hush _ (dark_forgetfulFunctor x)))
    (valid_zero_potential g) f
  eq _ := rfl

end ConstantLift

def liftViaMorita
    (r : LocalizedEvaluation K)
    (mi : ∀ j, DGCat.MoritaEquivalence (i.app j))
    (g : CategoryTheory.WeightedDiagram.MarkedCompletion i)
    {H : LaurentExpansion (d.denseEmbedding (S.isLocal .bare) i mi) r.theory}
    (al : (r.integralConstants i (S.isLocal .bare) mi).Align H)
    {X : Resolution (RealizationHypotheses.sitePresheaf G)}
    (f : X.SegalResolution)
    (hush : ∀ x, Twisting.HasNoPorts x → ZeroAtVertex (X.diagram.obj x))
    (boil : f.twistedSystem = K.twistDiagram) :
    LiftCompatibility (WeightedTangle.forgetEnhancement S) H := by
  let W := ConstantLift.trivialPotentialLift g
  let a : W.Along (d := d) K.twistDiagram := boil ▸ ConstantLift.along g d f hush
  exact (W.comparisonLift mi a).comparisonIso r mi al

end

end OAI.Geometry.Skein.WeightedTangle.LiftedTerms
