import OAI.CategoryTheory.BigradedDG.PerfectHulls
import OAI.Geometry.ExoticSphere.Excision.BinaryTransport
import OAI.Geometry.ExoticSphere.Holonomy.SheetEvaluation
import OAI.Geometry.ExoticSphere.SlotActions.CircleTranslations

/-!
The action of torus translations on skein objects agrees with holonomy along the meridian and
longitude.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Localization.Translation
open Excision.Monodromy SlotActions
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

open Skein.SpatialAlgebra Decomposition Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber

variable {h : PhaseMode} {X Y Z : Manifold.Collars.CollaredPiece 2}

abbrev phase (t : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * t)

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_one : phase 1 = 1 := by simp [phase]

lemma phase_ends (i) : phase (ends i).val = 1 := by
  cases i
  · exact phase_zero
  · exact phase_one

section
open Manifold.Gluing Manifold.Cutting Manifold.Surface Skein.FramedFamily

open scoped _root_.Manifold ContDiff

lemma phase_smooth :
    (vec ℝ).atlas.SmoothMap smoothCircle.atlas phase := by
  have h : ContMDiff 𝓘(ℝ, ℝ) smoothCircle.atlas.I ∞ Circle.exp :=
    Manifold.Orientation.positive_circ.regular.contMDiff
  exact h.comp ((show ContDiff ℝ ∞ (fun t => 2 * Real.pi * t) from
    contDiff_const.mul contDiff_id).contMDiff)

lemma spin_isotopy {A : Manifold.Collars.OrientedManifold 3} (s : TranslationLoop A) :
    PlacesFamilyOn (vec ℝ) unitInterval (fun t => s.path (phase t)) := by
  have h : ((vec ℝ).prod A.toOpenManifold).atlas.SmoothMap A.atlas
      (fun x => (s.path (phase x.1)).f x.2) :=
    ContMDiff.comp s.smooth
      (ContMDiff.prodMk (ContMDiff.comp phase_smooth contMDiff_fst) contMDiff_snd)
  exact fun x _ => (smoothAt_of_global h x).smoothGermWithin

end

local notation "I" => Topology.Prism.interval

abbrev spinOperation (h : PhaseMode) (s : TranslationLoop X.inside) (t : I) :=
  emptyInsertions.one h X X (s.path (phase t.val))

lemma spin_is_continuous (h : PhaseMode) (s : TranslationLoop X.inside) :
    InsertionPlot (fun t => Skein.PhasedTangle.phasedUnary (spinOperation h s t)) :=
  (emptyUnary_family h (spin_isotopy s)).family.plot

abbrev emptySite (h : PhaseMode) (X : Manifold.Collars.CollaredPiece 2) := site (nil h X)

abbrev vacuumAction (h : PhaseMode) (X : Manifold.Collars.CollaredPiece 2) :=
  decoratedTangle (emptyTangle (h := h) (M := X))

abbrev SiteMap (h : PhaseMode) (P : Topology.Prism) (X Y : Manifold.Collars.CollaredPiece 2) :=
  Skein.SpatialAlgebra.Unary (constantFamily P (emptySite h X)) (constantFamily P (emptySite h Y))

section
variable {P Q : Topology.Prism}

def PreservesVacuum (f : SiteMap h P X Y) :=
  f.apply (constantObject (vacuumAction h X) P) = constantObject (vacuumAction h Y) P

lemma unary_preservesVacuum (f : P → UnaryOp (nil h X) (nil h Y)) (hf)
    (a : ∀ t, (f t).obj emptyTangle = emptyTangle) : PreservesVacuum (unaryFamily f hf) :=
  ObjectFamily.ext fun _ => congrArg decoratedTangle (a _)

lemma PreservesVacuum.seq {f : SiteMap h P X Y} {g : SiteMap h P Y Z} (q : PreservesVacuum f)
    (r : PreservesVacuum g) :
    PreservesVacuum (f.seq g) :=
  (f.apply_seq g _).trans ((congrArg g.apply q).trans r)

lemma PreservesVacuum.pull {f : SiteMap h P X Y} (q : PreservesVacuum f) (l : Q ⟶ P) :
    PreservesVacuum (f.pull l) :=
  ObjectFamily.ext fun t => congrArg (fun x => ObjectFamily.get x (l t)) q

private lemma place_eq {A B : Manifold.Collars.OrientedManifold 3}
    {f g : Manifold.Collars.OrientedEmbedding A B} (e : ∀ x, f.f x = g.f x) :
    f = g := by cases f; cases g; congr; exact funext e

lemma PreservesVacuum.eq {f g : SiteMap h P X Y} (q : PreservesVacuum f) (r : PreservesVacuum g)
    (k : ∀ t x, (f.embedding t).f x = (g.embedding t).f x) :
    f = g :=
  path_seed _ (q.trans r.symm) (fun t => place_eq (k t))

lemma PreservesVacuum.eq_id {f : SiteMap h P X X} (q : PreservesVacuum f)
    (k : ∀ t x, (f.embedding t).f x = x) :
    f = Unary.id _ :=
  q.eq (g := Unary.id _) (Unary.apply_id _) k

end

variable (h : PhaseMode)

def spinMap (s : TranslationLoop X.inside) : SiteMap h I X X :=
  unaryFamily _ (spin_is_continuous h s)

lemma spin_preservesVacuum (s : TranslationLoop X.inside) : PreservesVacuum (spinMap h s) :=
  unary_preservesVacuum _ _ (fun _ => emptyInsertions.unary_empty ..)

lemma spin (s : TranslationLoop X.inside) (t : I) :
    (spinMap h s).embedding t = s.path (phase t.val) :=
  (emptyInsertions.unary_supported ..).1

def spinLoop (s : TranslationLoop X.inside) : Loop ends (emptySite h X) where
  path := spinMap h s
  endpoint_eq_id i := by
    refine ((spin_preservesVacuum h s).pull (endpoint ends i)).eq_id ?_
    intro _ x
    change ((spinMap h s).embedding (ends i)).f x = x
    rw [spin, phase_ends]
    exact s.one x

lemma spin_trivial (s : TranslationLoop X.inside) (e : ∀ z x, s.go z x = x) :
    (spinLoop h s).path = Unary.id _ :=
  (spin_preservesVacuum h s).eq_id (fun i x => by rw [spin]; exact e ..)

lemma spin_mul (s t u : TranslationLoop X.inside) (e : ∀ z x, s.go z x = t.go z (u.go z x)) :
    (spinLoop h s).path = (spinLoop h u).path.seq (spinLoop h t).path :=
  (spin_preservesVacuum h s).eq ((spin_preservesVacuum h u).seq (spin_preservesVacuum h t))
    (fun i x => by
    erw [Unary.embedding_seq, spin, spin h u, spin h t]
    exact e ..)

abbrev constantMap (p : Manifold.Collars.OrientedEmbedding X.inside Y.inside) : SiteMap h I X Y :=
  constantFamilyOperationFamily I (Skein.PhasedTangle.phasedUnary (emptyInsertions.one h X Y p))

lemma spin_unary {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside}
    {p : Manifold.Collars.OrientedEmbedding X.inside Y.inside}
    (e : s.Couples t p) :
    (spinLoop h s).path.seq (constantMap h p) = (constantMap h p).seq (spinLoop h t).path := by
  have q : PreservesVacuum (constantMap h p) :=
    ObjectFamily.ext fun _ => congrArg decoratedTangle (emptyInsertions.unary_empty h X Y p)
  refine ((spin_preservesVacuum h s).seq q).eq (q.seq (spin_preservesVacuum h t)) (fun i x => ?_)
  have sp : (constantMap h p).embedding i = p := (emptyInsertions.unary_supported h X Y p).1
  erw [Unary.embedding_seq, Unary.embedding_seq, sp, spin h s, spin h t]
  exact e ..

abbrev pairedLoops (s : TranslationLoop X.inside) (t : TranslationLoop Y.inside) :
    ∀ i, Loop ends (site (pairAt (nil h X) (nil h Y) i)) :=
  both (spinLoop h s) (spinLoop h t)

lemma spin_binary {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside}
    {u : TranslationLoop Z.inside}
    (p : BinaryOp (nil h X) (nil h Y) (nil h Z))
    (d : p.obj emptyTangle emptyTangle = emptyTangle)
    (l : s.Couples u p.leftEmbedding)
    (r : t.Couples u p.rightEmbedding) :
    ActiveMaps.BinaryCompatibility (pairedLoops h s t) (spinLoop h u) (phasedBinary p) := by
  let xx : ∀ i, ObjectFamily (constantFamily I (site (pairAt (nil h X) (nil h Y) i))) :=
    both (constantObject (vacuumAction h X) I) (constantObject (vacuumAction h Y) I)
  refine bow_volley (constantFamilyOperationFamily I (phasedBinary p)) _ _ xx ?_ ?_
  · have a : (fun i => (pairedLoops h s t i).path.apply (xx i)) = xx :=
      funext (both (spin_preservesVacuum h s) (spin_preservesVacuum h t))
    have b :
        (constantFamilyOperationFamily I (phasedBinary p)).evaluate xx =
          constantObject (vacuumAction h Z) I :=
      ObjectFamily.ext fun _ => congrArg decoratedTangle d
    rw [a, b]
    exact (spin_preservesVacuum h u).symm
  · intro i j
    erw [spin h u]
    cases j
    · erw [spin h s]
      exact place_eq (l _)
    · erw [spin h t]
      exact place_eq (r _)

variable (S : PhasePair)

abbrev chamber (X : Manifold.Collars.CollaredPiece 2) :=
  (phasedFiber (S.globalDiagram h) (nil h X)).toCategory

abbrev transport (s : TranslationLoop X.inside) :=
  (spinLoop h s).chamberLoop (S.isLocal h)

def rawAction (s : TranslationLoop X.inside) : NaturalLoop (chamber h S X).marked :=
  (transport h S s).monodromy

def perfectAction (s : TranslationLoop X.inside) : NaturalLoop (Perf.obj (chamber h S X)).marked :=
  (transport h S s).perfect.monodromy

lemma rawAction_isotopy (s : TranslationLoop X.inside) (x : PhasedTangle (nil h X)) :
    (rawAction h S s).line x =
      familyTransport (S.isLocal h) ends _ (unaryNaturality _ (spin_is_continuous h s) x) := rfl

lemma rawAction_vac (s : TranslationLoop X.inside) :
    (rawAction h S s).line emptyTangle = 1 := by
  let A := chamberCylinder (S.isLocal h) ends (nil h X)
  have e :
      (transport h S s).endomorphism.obj (A.constantPath.obj emptyTangle) =
        A.constantPath.obj emptyTangle :=
    spin_preservesVacuum h s
  exact (congrArg A.transport e).trans (A.transport_constantPath _)

attribute [local irreducible] Perf etaPerf

lemma perfectAction_trivial (s : TranslationLoop X.inside) (e : ∀ z x, s.go z x = x) (x) :
    (perfectAction h S s).line x = 1 := by
  apply CylinderLoop.id
  change Perf.map (fiberUnary (S.globalDiagram h) (spinLoop h s).path) = _
  rw [spin_trivial h s e, fiberUnary_id, Perf.map_id]
  rfl

lemma perfectAction_put (s : TranslationLoop X.inside) :
    (rawAction h S s).Intertwines (perfectAction h S s) (strict (etaPerf.app _)) :=
  (transport h S s).inclusion_intertwines.intertwines

lemma perfectAction_mul (s t u : TranslationLoop X.inside) (e : ∀ z x, s.go z x = t.go z (u.go z x))
    (x) :
    (perfectAction h S s).line x = (perfectAction h S u).line x * (perfectAction h S t).line x := by
  rw [(perfectAction h S t).natural ((perfectAction h S u).realizes_class x)]
  unfold perfectAction
  apply CylinderLoop.comp
  change Perf.map (fiberUnary (S.globalDiagram h) (spinLoop h u).path) ≫
      Perf.map (fiberUnary (S.globalDiagram h) (spinLoop h t).path) =
      Perf.map (fiberUnary (S.globalDiagram h) (spinLoop h s).path)
  rw [spin_mul h s t u e, fiberUnary_seq, Perf.map_comp]

private lemma morita_inclusion (A : DGCat) : DGCat.MoritaEquivalence (etaPerf.app A) :=
  DGCat.weakEq_etaPerf A

abbrev perfectChamber (X : Manifold.Collars.CollaredPiece 2) := (Perf.obj (chamber h S X)).marked

abbrev hullInclusion (X : Manifold.Collars.CollaredPiece 2) := strict (etaPerf.app (chamber h S X))

variable {h S} (R : S.Reflection)

lemma perfectAction_one (brush : MoritaCancellation)
    {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside}
      {p : Manifold.Collars.OrientedEmbedding X.inside Y.inside}
    (e : s.Couples t p)
    {f : perfectChamber h S X ⟶ perfectChamber h S Y}
    (sq : ∃ v, Comparison (hullInclusion h S X ≫ f)
      ((R.diskAction.one (emptyInsertions.one h X Y p)).markedMap ≫ hullInclusion h S Y) v) :
    (perfectAction h S s).Intertwines (perfectAction h S t) f :=
  (unarySpan R _ _ _ (spin_unary h e)).preserves_monodromy brush
    (transport h S s).inclusion_intertwines (transport h S t).inclusion_intertwines
      (morita_inclusion _) sq

lemma perfectAction_two (brush : MoritaCancellation)
    {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside} {u : TranslationLoop Z.inside}
    (p : BinaryOp (nil h X) (nil h Y) (nil h Z)) (d : p.obj emptyTangle emptyTangle = emptyTangle)
    (l : s.Couples u p.leftEmbedding) (r : t.Couples u p.rightEmbedding)
    {f : perfectChamber h S X ⊗ perfectChamber h S Y ⟶ perfectChamber h S Z}
    (sq : ∃ v, Comparison ((hullInclusion h S X ⊗ₘ hullInclusion h S Y) ≫ f)
      ((R.diskAction.binaryOp p).markedMap ≫ hullInclusion h S Z) v) :
    ((perfectAction h S s).pair (perfectAction h S t)).Intertwines (perfectAction h S u) f := by
  unfold perfectAction
  erw [← CylinderLoop.monodromy_pair]
  refine (span_two R _ _ p (spin_binary h p d l r)).preserves_monodromy brush
    ((transport h S s).inclusion_intertwines.tensor (transport h S t).inclusion_intertwines)
    (transport h S u).inclusion_intertwines ?_ ?_
  · exact WeakEq.tensor (DGCat.weakEq_etaPerf _) (DGCat.weakEq_etaPerf _)
  · rw [strict_tensor]
    exact sq

end Charge.Localization.Translation

end

end OAI.Geometry.ExoticSphere

/-! ## Translation operators -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Localization.Translation
open Excision.Monodromy SlotActions
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowMonoid
  OAI.CategoryTheory.DG.ArrowUnit

attribute [local irreducible] CategoryTheory.BigradedDG.tensor CategoryTheory.BigradedDG.Cochain.coh

open Skein.SpatialAlgebra Decomposition Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber

open OAI.Algebra.BigradedComplex

lemma coherence : MoritaCancellation :=
  fun {_ _ _} {_} hw _ _ => ((Q_morita _).mpr hw).cancel

section
variable {X : MarkedDG}

def componentIso (a : NaturalLoop X) (x : X.Obj) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso X.dg x x :=
  (a.realizes_class x).iso

lemma iso_represents_component (a : NaturalLoop X) (x) : ofIso (componentIso a x) = a.line x :=
  (a.realizes_class x).arrowUnit_iso

lemma component_natural (a : NaturalLoop X) {x y} (f : X.dg.cohomHom x y) :
    (componentIso a y).val ⋄ f = f ⋄ (componentIso a x).val := by
  apply tag_inj
  rw [tag_mul, tag_mul, ← val_ofIso, ← val_ofIso, iso_represents_component,
      iso_represents_component]
  simpa only [id_monoidMap] using (a.isNatural.natural (represents_tag f)).symm

def center (a : NaturalLoop X) : X.model.Center :=
  .mk (fun x => ⟨_, (componentIso a x).degree⟩) (fun {_ _} f => component_natural a f)

lemma unit (a : NaturalLoop X) : IsUnit (center a) :=
  (center a).unit_iff.mpr fun x =>
    isUnit_iff_exists.mpr ⟨⟨_, (componentIso a x).inv_degree⟩,
      CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.unique (componentIso a x).val_inv, CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.unique (componentIso a x).inv_val⟩

lemma center_vanish (a : NaturalLoop X) (x) (h : a.line x = 1) :
    (center a).cls x = X.dg.one x := by
  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_val]
  exact congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val
    (ofIso_inj ((iso_represents_component ..).trans (h.trans (ofIso_refl _).symm)))

lemma center_one (a : NaturalLoop X) (h : ∀ x, a.line x = 1) : center a = 1 :=
  CategoryTheory.BigradedDG.Morita.BundledCategory.Center.unique fun x => center_vanish a x (h x)

lemma center_mul (a b c : NaturalLoop X) (h : ∀ x, c.line x = b.line x * a.line x) :
    center c = center a * center b := by
  apply CategoryTheory.BigradedDG.Morita.BundledCategory.Center.unique
  intro x
  change (componentIso c x).val = ((componentIso b x).trans (componentIso a x)).val
  refine congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val (ofIso_inj ?_)
  rw [ofIso_trans, iso_represents_component, iso_represents_component, iso_represents_component, h]

end

section
variable {X Y Z : MarkedDG} {a : NaturalLoop X} {b : NaturalLoop Y} {c : NaturalLoop Z}

lemma center_h {f : X.Obj → Y.Obj} (u : CategoryTheory.BigradedDG.Morita.QuasiFunctor X.dg Y.dg f)
    (k : a.Intertwines b u.markedMap) (x) :
    (center b).cls (f x) = u.mapCohomology ((center a).cls x) := by
  symm
  refine map_of_tone u (componentIso a x) (componentIso b (f x)) ?_
  rw [iso_represents_component, iso_represents_component]
  exact k x

lemma center_h₂ {f : X.Obj × Y.Obj → Z.Obj}
    (u : CategoryTheory.BigradedDG.Morita.QuasiFunctor (X.dg ⊠ Y.dg) Z.dg f)
    (k : (a.pair b).Intertwines c u.markedMap) (x y) :
    (center c).cls (f (x, y)) = u.mapCohomology₂ ((center a).cls x) ((center b).cls y) := by
  symm
  refine map_of_tone u ((componentIso a x).tensor (componentIso b y)) (componentIso c (f (x, y))) ?_
  rw [← tensorCode_ofIso, iso_represents_component, iso_represents_component,
      iso_represents_component]
  exact k (x, y)

end

variable {S : PhasePair} (R : S.Reflection)

attribute [local irreducible] phasedFiber

variable (h : PhaseMode) {X Y Z : Manifold.Collars.CollaredPiece 2}

def perfectCenter (s : TranslationLoop X.inside) :
    (CategoryTheory.BigradedDG.perfectHulls.hull (R.diskAction.emptyBoundaryCategory h
          X)).category.Center :=
  center (perfectAction h S s)

def rawCenter (s : TranslationLoop X.inside) :
    (R.diskAction.emptyBoundaryCategory h X).bundled.Center :=
  center (rawAction h S s)

lemma perfectCenter_put (s : TranslationLoop X.inside) (x : PhasedTangle (nil h X)) :
    (perfectCenter R h s).cls ((CategoryTheory.BigradedDG.perfectHulls.hull _).includeObj x) =
      (CategoryTheory.BigradedDG.perfectHulls.hull (R.diskAction.emptyBoundaryCategory h
            X)).inclusion.mapCohomology ((rawCenter R h s).cls x) :=
  center_h (a := rawAction h S s) (b := perfectAction h S s)
    (CategoryTheory.BigradedDG.perfectHulls.hull (R.diskAction.emptyBoundaryCategory h X)).inclusion
    (perfectAction_put h S s) x

lemma perfectCenter_vac (s : TranslationLoop X.inside) :
    (perfectCenter R h s).cls ((CategoryTheory.BigradedDG.perfectHulls.hull _).includeObj
        emptyTangle) = (CategoryTheory.BigradedDG.perfectHulls.hull
        (R.diskAction.emptyBoundaryCategory h X)).category.one _ := by
  have k :
      (rawCenter R h s).cls emptyTangle = (R.diskAction.emptyBoundaryCategory h X).one
        emptyTangle :=
    center_vanish (rawAction h S s) _ (rawAction_vac ..)
  rw [perfectCenter_put, k]
  exact CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology_one _ emptyTangle

variable {h R} {F : Skein.TangleOperad.PerfectAction CategoryTheory.BigradedDG.perfectHulls
    R.diskAction} {K : F.action.OperadLaws} (fit : F.Comparison K)
include fit

lemma square_one (p : UnaryOp (nil h X) (nil h Y)) :
    EquivalentArrows ((CategoryTheory.BigradedDG.perfectHulls.hull
          (R.diskAction.emptyBoundaryCategory h X)).inclusion.markedMap ≫
        (K.inducedFunctorOne p).underlying.markedMap)
      ((R.diskAction.one p).markedMap ≫ (CategoryTheory.BigradedDG.perfectHulls.hull
            (R.diskAction.emptyBoundaryCategory h Y)).inclusion.markedMap) := by
  erw [← marked_comp, ← marked_comp]
  exact equivalentArrows_marked.mpr ⟨fit.unaryAlongHull p⟩

lemma square_two (p : BinaryOp (nil h X) (nil h Y) (nil h Z)) :
    EquivalentArrows (((CategoryTheory.BigradedDG.perfectHulls.hull
            (R.diskAction.emptyBoundaryCategory h X)).inclusion.markedMap ⊗ₘ
      (CategoryTheory.BigradedDG.perfectHulls.hull (R.diskAction.emptyBoundaryCategory h Y)).inclusion.markedMap) ≫ (K.inducedFunctorTwo p).underlying.markedMap)
      ((R.diskAction.binaryOp p).markedMap ≫ (CategoryTheory.BigradedDG.perfectHulls.hull
            (R.diskAction.emptyBoundaryCategory h Z)).inclusion.markedMap) := by
  erw [← marked_box, ← marked_comp, ← marked_comp]
  exact equivalentArrows_marked.mpr ⟨fit.binaryAlongHull p⟩

lemma perfectCenter_one {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside}
    {p : Manifold.Collars.OrientedEmbedding X.inside Y.inside}
    (e : s.Couples t p) (x) :
    (perfectCenter R h t).cls ((K.inducedFunctorOne (emptyInsertions.one h X Y p)).obj x) =
      (K.inducedFunctorOne (emptyInsertions.one h X Y p)).mapCohomology
        ((perfectCenter R h s).cls x) :=
  center_h (a := perfectAction h S s) (b := perfectAction h S t)
    (K.inducedFunctorOne (emptyInsertions.one h X Y p)).underlying
    (perfectAction_one R coherence e (square_one fit (emptyInsertions.one h X Y p))) x

lemma perfectCenter_two {s : TranslationLoop X.inside} {t : TranslationLoop Y.inside}
    {u : TranslationLoop Z.inside}
    {p : BinaryOp (nil h X) (nil h Y) (nil h Z)}
    (d : p.obj emptyTangle emptyTangle = emptyTangle) (l : s.Couples u p.leftEmbedding)
      (r : t.Couples u p.rightEmbedding) (x y) :
    (perfectCenter R h u).cls ((K.inducedFunctorTwo p).obj₂ x y) =
      (K.inducedFunctorTwo p).mapCohomology₂ ((perfectCenter R h s).cls x)
        ((perfectCenter R h t).cls y) :=
  center_h₂ (a := perfectAction h S s) (b := perfectAction h S t) (c := perfectAction h S u)
    (K.inducedFunctorTwo p).underlying (perfectAction_two R coherence p d l r (square_two fit p)) x
      y

def centerAction : TranslationClasses K where
  translationClass _ := perfectCenter R .bare
  trivial _ s e := center_one _ (perfectAction_trivial _ S s e)
  mul _ s t u e := center_mul _ _ _ (perfectAction_mul _ S s t u e)
  unit _ s := unit (perfectAction .bare S s)
  vac _ s := perfectCenter_vac R .bare s
  unary e := perfectCenter_one fit e
  binary d l r := perfectCenter_two fit d l r

lemma centerAction_put (s : TranslationLoop X.inside) (x : PhasedTangle (nil .bare X)) :
    ((centerAction fit).translationClass X s).cls
      ((CategoryTheory.BigradedDG.perfectHulls.hull _).includeObj x) =
      (CategoryTheory.BigradedDG.perfectHulls.hull (R.diskAction.emptyBoundaryCategory .bare
            X)).inclusion.mapCohomology ((rawCenter R .bare s).cls x) :=
  perfectCenter_put R .bare s x

open Collar Incidence Manifold.TorusGluing Manifold.Gluing

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : AnnularWords.Models}
  {m : PlacementData M P} {b : CylinderOps}
variable {a : GeometricActions CategoryTheory.BigradedDG.perfectHulls R.diskAction b m .bare}
  (w : a.PerfectComparison K)

lemma slot_eq_rawCenter {T} (spun : m.Equivariant T) (t : TranslationAction a.raw)
    (stow : PreservesTranslations t ((centerAction fit).translationAction w spun)
        (a.raw.includePerfect CategoryTheory.BigradedDG.perfectHulls))
    (v) :
    t.slot v = rawCenter R .bare (.slot M v) := by
  apply CategoryTheory.BigradedDG.Morita.BundledCategory.Center.unique
  intro x
  apply ((CategoryTheory.BigradedDG.perfectHulls.hull (R.diskAction.emptyBoundaryCategory .bare
          M.torus.cylinder)).fullyFaithful x x).injective
  exact (stow.slot v x).symm.trans (centerAction_put fit (.slot M v) x)

omit fit
variable (R)
open Holonomy

lemma rawCenter_route (s : TranslationLoop X.inside) (x : PhasedTangle (nil h X))
    (y : unitInterval → PhasedTangle (nil h X)) (t : SmoothMotion y)
    (l : y 0 = x) (r : y 1 = x)
    (e : y = fun i => (spinOperation h s i).obj x) :
    (transportWire (liftFamily R h) y t l r).val = (rawCenter R h s).cls x := by
  subst y
  change _ = (componentIso (rawAction h S s) x).val
  refine congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val (ofIso_inj ?_)
  exact (ofIso_transportWire R _ t l r).trans
    (((iso_represents_component (rawAction h S s) x).trans (rawAction_isotopy h S s x)).symm)

end Charge.Localization.Translation

end

end OAI.Geometry.ExoticSphere

/-!
## Reading translations on torus letters

On raw objects the translation acts by prism path transport along a loop.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Localization.Translation
open Excision.Monodromy SlotActions

open Holonomy Skein.SpatialAlgebra Decomposition Skein.EnhancedSewing AnnularWords Collar
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open OAI.Algebra.BigradedComplex Skein.TorusSlopes Skein.FramedFamily

section
variable (v : TorusLabel)

def torusTranslation (z : Circle) : DirectEmbedding torus torus where
  flip := false
  base := Prod.map (fun y => (slopeMap v z).2 * y) id
  place := {
    f := Prod.map (fun x => (slopeMap v z).1 * x)
      (Prod.map (fun y => (slopeMap v z).2 * y) id)
    preservesOrientation := (Manifold.Orientation.positive_rotation _).prod ((Manifold.Orientation.positive_rotation _).prod (Manifold.Orientation.PreservesOrientation.identity _))
    inj := (Function.Injective.prodMap (mul_right_injective _)
      ((mul_right_injective _).prodMap Function.injective_id)) }
  base_eq _ _ := rfl
  equivariant x g _ := mul_left_comm (slopeMap v z).1 x g
  direct := rfl

lemma toCylinderPlacement_torusTranslation (z) :
    (torusTranslation v z).toCylinderPlacement = (TranslationLoop.slot models v).path z := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨x, rfl⟩ := torus.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

lemma translation_one : torusTranslation v 1 = DirectEmbedding.refl torus := by
  apply DirectEmbedding.ext
  funext x
  change ((slopeMap v 1).1 * x.1, (slopeMap v 1).2 * x.2.1, x.2.2) = x
  rw [slopeMap_one, Prod.fst_one, Prod.snd_one, one_mul, one_mul]
  rfl

abbrev translationLoop (i : unitInterval) := torusTranslation v (phase i.val)

lemma translationLoop_zero : translationLoop v 0 = DirectEmbedding.refl torus :=
  (congrArg (torusTranslation v) phase_zero).trans (translation_one v)

lemma translationLoop_one : translationLoop v 1 = DirectEmbedding.refl torus :=
  (congrArg (torusTranslation v) phase_one).trans (translation_one v)

open scoped _root_.Manifold ContDiff in
lemma loop_is_isotopy : SmoothFamilyOn (vec ℝ) (translationLoop v) := by
  refine SmoothFamily.smoothFamilyOn (P := vec ℝ) (p := fun t => torusTranslation v (phase t)) ?_
  let A := total torus.surface
  let : ChartedSpace (vec ℝ).atlas.H ℝ := inferInstanceAs (ChartedSpace ℝ ℝ)
  have a : ((vec ℝ).prod A.toOpenManifold).atlas.SmoothMap smoothTorus.atlas
      (slopeMap v ∘ phase ∘ Prod.fst) :=
    ContMDiff.comp (smooth_slopeMap v) (ContMDiff.comp (show ContMDiff 𝓘(ℝ, ℝ) smoothCircle.atlas.I ∞ phase from phase_smooth) contMDiff_fst)
  have b : ((vec ℝ).prod A.toOpenManifold).atlas.SmoothMap A.atlas
      (fun x => (torusTranslation v (phase x.1)).place.f x.2) :=
    ContMDiff.prodMk (a.fst.mul contMDiff_snd.fst)
      (ContMDiff.prodMk (a.snd.mul contMDiff_snd.snd.fst) contMDiff_snd.snd.snd)
  exact fun x _ => (smoothAt_of_global b x).smoothGermWithin

end

variable {S : PhasePair} {R : S.Reflection} {b : CylinderOps}
variable {h : PhaseMode} {D : AnnularModelAt R.diskAction b models h}
variable {A : HolonomyReader D}
variable (sound : torus.Decomposable) (s : MotionCompatible A (liftFamily R h))

private lemma transportWire_liftFamily_val {M : Manifold.Collars.CollaredPiece 2} {x y : ClosedWires h M}
    (p : unitInterval → ClosedWires h M) (t : SmoothMotion p) (l : p 0 = x) (r : p 1 = y) :
    (transportWire (liftFamily R h) p t l r).val = castHom l r (liftFamily R h p t).val := by
  subst x y
  rfl

include sound s

lemma read_translation (v : TorusLabel) (ρ : LocalSystem torus.surface.X)
    (x : Configuration D torus) :
    A.read ρ x x ((rawCenter R h (.slot models v)).cls x.boundaryLabel) =
      tensorMatrix x.word (fun i => ρ.transport ⟦route (loop_is_isotopy v) (x.centers i)⟧) := by
  have left : x.pushforward (translationLoop v 0) = x := by rw [translationLoop_zero,x.shift_refl]
  have right : x.pushforward (translationLoop v 1) = x := by rw [translationLoop_one,x.shift_refl]
  have e :=
    rawCenter_route R (TranslationLoop.slot models v) x.boundaryLabel _
      (shift_smoothMotion (loop_is_isotopy v) x)
    (congrArg (fun y => y.boundaryLabel) left) (congrArg (fun y => y.boundaryLabel) right)
    (funext fun i => congrArg
      (fun p => (R.diskAction.emptyBoundaryOps.one h _ _ p).obj x.boundaryLabel)
      (toCylinderPlacement_torusTranslation v (phase i.val)))
  rw [← e, transportWire_liftFamily_val]
  exact (A.read_cast ρ left right _).trans
    (s.shift sound sound (translationLoop v) (loop_is_isotopy v) ρ x _)

omit sound s

private lemma see_path {T : Type} [TopologicalSpace T] (ρ : LocalSystem T)
    {x y a b} (p : _root_.Path x y) (q : _root_.Path a b)
    (e : ∀ t, p t = q t) :
    ρ.transport ⟦p⟧ = ρ.transport ⟦q⟧ := by
  have l := p.source.symm.trans ((e 0).trans q.source)
  have r := p.target.symm.trans ((e 1).trans q.target)
  subst a b
  rw [show p = q from DFunLike.ext _ _ e]

lemma see_longitudinal (ρ : LocalSystem torus.surface.X) (x : torus.surface.X) :
    ρ.transport ⟦route (loop_is_isotopy firstSlope) x⟧ = 1 := by
  refine (see_path ρ _ (_root_.Path.refl x) (fun t => ?_)).trans (ρ.transport_id x)
  change ((slopeMap firstSlope (phase t.val)).2 * x.1, x.2) = x
  rw [slopeMap_firstSlope]
  exact Prod.ext (one_mul _) rfl

lemma see_meridional (ρ : LocalSystem torus.surface.X) :
    ρ.transport ⟦route (loop_is_isotopy (-secondSlope)) (1, 0)⟧ = monodromy ρ := by
  refine (see_path ρ _ meridian (fun t => ?_)).trans (monodromy_meridian ρ)
  refine Prod.ext ?_ rfl
  change (slopeMap (-secondSlope) (phase t.val)).2 * 1 = Circle.exp (-(2 * Real.pi) * t.val)
  rw [mul_one, slopeMap_neg_inv, slopeMap_secondSlope, neg_mul, Circle.exp_neg]
  rfl

include sound s

lemma longitudinal (x : Configuration D torus) :
    (rawCenter R h (.slot models firstSlope)).cls x.boundaryLabel =
      (R.diskAction.emptyBoundaryCategory h torus.cylinder).one x.boundaryLabel := by
  apply sub_eq_zero.mp
  apply A.faithful sound x x
  · exact ((rawCenter ..).gr x.boundaryLabel).sub
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.one_degree ..)
  · intro ρ
    rw [map_sub, read_translation sound s, A.map_id sound]
    exact sub_eq_zero.mpr ((congrArg (tensorMatrix x.word)
      (funext fun i => see_longitudinal ρ (x.centers i))).trans (tensorMatrix_one _))

lemma meridional (w : Word h) (ρ : LocalSystem torus.surface.X) :
    A.read ρ (.torusConfig D w) (.torusConfig D w)
        ((rawCenter R h (.slot models (-secondSlope))).cls
            (Configuration.torusConfig D w).boundaryLabel) =
      act w (monodromy ρ) := by
  rw [read_translation sound s]
  exact congrArg (tensorMatrix w) (show (fun i => _) = (fun _ => monodromy ρ) from
    funext fun i => by rw [Configuration.ribbon_here]; exact see_meridional ρ)

lemma meridional_hol (mat : A.Matched) (w : Word h) (g : GL₂) :
    ((HolonomyReader.holAt mat sound).read g).map (x := w) (y := w)
      ((rawCenter R h (.slot models (-secondSlope))).cls
          ((onTorus models.annulusInTorus R.diskAction D.words).obj w)) =
      act w g :=
  (meridional sound s w (ofMonodromy g)).trans (congrArg (act w) (monodromy_ofMonodromy g))

omit sound s

variable {D' : AnnularModelAt R.diskAction b models .bare} {C : HolonomyReader D'}
variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData models P}
variable {a : GeometricActions CategoryTheory.BigradedDG.perfectHulls R.diskAction b m .bare}

lemma holonomy_on_generators (sound : torus.Decomposable)
    (s : MotionCompatible C (liftFamily R .bare)) (mat : C.Matched)
    (t : TranslationAction a.raw)
    (price : ∀ v, t.slot v = rawCenter R .bare (.slot models v)) :
    (∀ w, (t.slot firstSlope).cls ((onTorus models.annulusInTorus R.diskAction D'.words).obj w) =
        a.raw.slots.one _) ∧
      (∀ w g, ((HolonomyReader.holAt mat sound).read g).map (x := w) (y := w)
        ((t.slot (-secondSlope)).cls ((onTorus models.annulusInTorus R.diskAction D'.words).obj w)) = act w g) := by
  refine ⟨fun w => ?_, fun w g => ?_⟩
  · rw [price]
    exact longitudinal sound s (Configuration.torusConfig D' w)
  · rw [price]
    exact meridional_hol sound s mat w g

end Charge.Localization.Translation

end

end OAI.Geometry.ExoticSphere
