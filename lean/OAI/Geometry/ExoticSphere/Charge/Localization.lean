import OAI.CategoryTheory.BigradedDG.OreLocalization
import OAI.Geometry.ExoticSphere.Annulus.Holonomy
import OAI.Geometry.ExoticSphere.Charge.CollarSystem
import OAI.Geometry.ExoticSphere.Charge.SlotParameters
import OAI.Geometry.ExoticSphere.Charge.TorusTranslation
import OAI.Geometry.ExoticSphere.Decomposition.FillingCharts
import OAI.Geometry.ExoticSphere.Decomposition.RestrictedSewing
import OAI.Geometry.ExoticSphere.Diagram.TorusSlopes
import OAI.Geometry.ExoticSphere.LocalizedCharges
import OAI.Geometry.ExoticSphere.SlotAction.AnnularRealization
import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCover
import OAI.Geometry.ExoticSphere.SlotAction.SegalLocalization
import OAI.Geometry.ExoticSphere.SlotAction.VertexIdentification
import OAI.Geometry.ExoticSphere.SlotActions.SlideInvariance
import OAI.Geometry.ExoticSphere.SlotActions.TranslationAction
import OAI.Geometry.ExoticSphere.VertexCharge.PhaseOrbits

/-!
Torus coordinate changes preserve or reverse the sheet orientation and give compatible localizations
of collars and vertices.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace Charge.Localization

open Set Function
open Decomposition Skein Skein.EnhancedSewing AnnularWords
open Collar Skein.TorusSlopes Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open AnnularWords.TorusSheets Skein.FramedFamily
open scoped Skein.TorusSlopes

/-- Sign change of sheet orientation under a turn. -/
def mirror (t : TorusMatrix) (b : Bool) :=
  if t.det = 1 then b else !b

lemma mirror_mirror (t : TorusMatrix) (b) : mirror t (mirror t b) = b := by
  unfold mirror; split <;> simp

lemma mirror_not (t : TorusMatrix) (b) : mirror t (!b) = !(mirror t b) := by
  unfold mirror; split <;> simp

variable (t : TorusMatrix)

private lemma d_prod {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
    {f : A.X → A.X} {g : B.X → B.X} {x : (A.prod B).X}
    (hf : SmoothAt A A f x.1) (hg : SmoothAt B B g x.2) (v) :
    derivAt (A.prod B) (A.prod B) (Prod.map f g) x v =
      (derivAt A A f x.1 v.1, derivAt B B g x.2 v.2) := by
  have a := smoothAt_fst (A := A) (B := B) (z := x)
  have b := smoothAt_snd (A := A) (B := B) (z := x)
  have e := (hf.comp a).d_pair (hg.comp b)
  rw [hf.d_comp a, hg.d_comp b, d_fst, d_snd] at e
  exact DFunLike.congr_fun e v

private lemma d_turn (x) (v : ModelSpace spacetime) :
    normalTangent (derivAt spacetime spacetime (Prod.map (turn t).f id) x v) =
      (v.2, (t.det : ℝ) * id (α := ℝ) v.1.2) := by
  erw [d_prod (A := thickenedTorus.toOpenManifold) (B := openUnitInterval)
    (LocalDiffeoAt.smoothAt ((turn t).preservesOrientation.regular x.1)) smoothAt_id, d_id]
  erw [d_prod (A := smoothTorus) (B := openBand)
    (LocalDiffeoAt.smoothAt (t.isLocalDiffeomorph x.1.1)) (signedHeight_localDiffeoAt t _).smoothAt, signedHeight_d]
  rfl

variable {K : BallOperations} {p : BareEndomorphism models K} {b : Bool}

private lemma capture_turn (s : SingleSheet p b) : p.SupportedIn (turn t) := by
  obtain ⟨l, a, u, h, -⟩ := s
  refine ⟨l, _, (counts_levelTorus a u).1.image continuous_fst, ?_, ?_⟩
  · rw [(turn_surjective t).range_eq]
    exact subset_univ _
  · intro x hx y
    refine ⟨?_, congrFun (compatiblePhase_bare_iff.mp p.compatiblePhase) _⟩
    by_contra k
    exact hx ⟨(x, y), Set.mem_of_mem_of_subset k h.le, rfl⟩

private lemma pull_turn (s : SingleSheet p b) (j : p.SupportedIn (turn t)) :
    SingleSheet j.pull (mirror t b) := by
  obtain ⟨-, a, u, h, c, d', cn, dn, e, l⟩ := s
  obtain ⟨a, rfl⟩ : ∃ a', signedHeight t a' = a :=
    ⟨signedHeight t⁻¹ a, by rw [← signedHeight_mul, mul_inv_cancel, signedHeight_one]; rfl⟩
  have k : (t.det : ℝ) ≠ 0 := by rcases det_or t with r|r <;> simp [r]
  refine ⟨j.pull_list, a, u, ?_, c, d' * (t.det : ℝ), cn, mul_ne_zero dn k, ?_, ?_⟩
  · ext ⟨⟨z, w⟩, v⟩
    rw [j.pull_supp, h]
    change v = u ∧ signedHeight t w = signedHeight t a ↔ v = u ∧ w = a
    refine and_congr Iff.rfl ?_
    rw [Subtype.ext_iff, signedHeight_val, signedHeight_val, mul_right_inj' k, ←Subtype.ext_iff]

  · rw [←mul_assoc]
    unfold mirror
    rcases det_or t with r|r
    · simp [r, e]
    · rw [ite_eq_right (by omega), r, Int.cast_neg, Int.cast_one, mul_neg_one, neg_pos]
      rw [← not_le, le_iff_lt_or_eq, or_iff_left (mul_ne_zero cn dn).symm, e]
      simp
  · intro z v
    let w := derivAt spacetime spacetime (Prod.map (turn t).f id) ((z, a), u) v
    have f : w.2 = (v.2 : ℝ) := congrArg Prod.fst (d_turn ..)
    have g : id (α := ℝ) w.1.2 = (t.det : ℝ) * id (α := ℝ) v.1.2 := congrArg Prod.snd (d_turn ..)
    obtain ⟨q, r⟩ := l (t.act z) w
    refine ⟨q.trans (by rw [f]), r.trans ?_⟩
    rw [g, mul_assoc]

theorem post_simple {R : PhasedCategories} (Q : FilmEvaluation K R) (b) :
    (R.post .bare models.torus.cylinder models.torus.cylinder (turn t)).mapCohomology (i := ())
      (i' := ())
      (Q.eval (bareSheet models K b)) =
      Q.eval (bareSheet models K (mirror t b)) := by
  let s := singleSheet_bareSheet models K (mirror t b)
  let j := capture_turn t s
  have h := pull_turn t s j
  rw [mirror_mirror] at h
  rw [(singleSheet_bareSheet _ _ b).equal_value h Q]
  exact j.eval Q

end Charge.Localization

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open ExoticSphere.Decomposition Skein Skein.EnhancedSewing

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

namespace ExoticSphere.Charge.Localization
open AnnularWords Collar Skein.TorusSlopes Manifold.TorusGluing SlotActions

abbrev VacuumEnd (R : PhasedCategories) (h : PhaseMode) :=
  Morita.DegreeZeroEnd (R.emptyBoundaryCategory h models.torus.cylinder) emptyTangle

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {R : PhasedCategories} {d : PhaseErasure R}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {m : PlacementData models P}

abbrev AnnularTrace (R : PhasedCategories) := Morita.DegreeZeroClass (vacuumEnd models R) ()

variable (p : AnnularTrace R) (d : PhaseErasure R)

def traceElement : ∀ h, VacuumEnd R h
| .lifted => ⟨p.val,p.degree⟩
| .bare => (d.forgetPhase (nil .lifted models.torus.cylinder)).onEnd₀ emptyTangle ⟨p.val,p.degree⟩

def TurnInvariant :=
  ∀ h t, (R.post h models.torus.cylinder models.torus.cylinder (turn t)).mapCohomology (i := ())
    (i' := ())
    (traceElement p d h).cls = (traceElement p d h).cls

variable {p d}

abbrev TurnInvariant.rules (f : TurnInvariant p d)
    {h} (a : CompatibleActions (m.slotOperations R b h)) :
    MarkedActions (m.slotOperations R b h) where
  toCompatibleActions := a
  t := traceElement p d h
  turn_t t := by
    let w := (traceElement p d h).cls
    change Morita.IsConjugate (A := R.emptyBoundaryCategory h models.torus.cylinder)
        ((R.unaryPlacementAction h _ _ (m.turn t)).mapCohomology w) w
    conv_rhs => unfold w; rw [← f h t]
    rw [SlideInvariance.turn_eq]
    exact (Morita.QuasiFunctor.toEnd_analog ..).symm

lemma vacuum_class_eq_traceElement (s : PhasedActions H b p m (rawForgetPhase models P d)) :
    s.bare.raw.t = traceElement p d .bare := by
  apply s.localizationMap.rawPreservesMark.t.unique
  rw [show s.lit.raw.t = traceElement p d .lifted from Morita.DegreeZeroEnd.unique s.mark_agrees]
  exact Morita.IsConjugate.refl _

variable {K : BallOperations}

def sheet (Q : FilmEvaluation K R) (g : Bool) : VacuumEnd R .bare :=
  ⟨Q.eval (bareSheet models K g), by
    have c := Q.degree (bareSheet models K g)
    rw [(singleSheet_bareSheet ..).degree_zero] at c
    exact c⟩

lemma post_sheet (Q : FilmEvaluation K R) (t g) :
    (R.post .bare models.torus.cylinder models.torus.cylinder (turn t)).mapCohomology (i := ())
      (i' := ())
      (sheet Q g).cls = (sheet Q (mirror t g)).cls :=
  post_simple t Q g

lemma turn_sheet (Q : FilmEvaluation K R) (a : GeometricActions H R b m .bare)
    (t g) :
    a.raw.turnUnitEnd t (sheet Q g) = sheet Q (mirror t g) := by
  apply Morita.DegreeZeroEnd.unique
  rw [a.turnUnitEnd_post, SlideInvariance.turn_eq]
  exact post_sheet ..

variable {Q : FilmEvaluation K R}

def SheetFactorization (Q : FilmEvaluation K R) (p : AnnularTrace R) (d : PhaseErasure R) :=
  ∀ g : Bool, traceElement p d .bare = sheet Q (!g) * sheet Q g

lemma SheetFactorization.post (f : SheetFactorization Q p d) (t) :
    (R.post .bare models.torus.cylinder models.torus.cylinder (turn t)).mapCohomology (i := ())
      (i' := ())
      (traceElement p d .bare).cls = (traceElement p d .bare).cls := by
  conv_lhs => rw [f true]
  conv_rhs => rw [f (mirror t true)]
  rw [Morita.DegreeZeroEnd.mul_cls, Morita.DegreeZeroEnd.mul_cls]
  erw [Morita.QuasiFunctor.mapCohomology_mul (i' := ())]
  erw [post_sheet, post_sheet, mirror_not]
  rfl

lemma SheetFactorization.trace_eq_sheet_mul (f : SheetFactorization Q p d)
    (s : PhasedActions H b p m (rawForgetPhase models P d)) (g : Bool) :
    s.bare.raw.t = sheet Q (!g) * sheet Q g :=
  (vacuum_class_eq_traceElement s).trans (f g)

lemma isUnit_localized {p : SlotSystem} (a : ActionLocalization H p)
    (z : Bool → p.gradedTensor.UnitEnd) (k : ∀ g : Bool, p.t = z (!g) * z g) (g) :
    IsUnit (a.rinsed (z g)) := by
  have t : a.rinsed p.t = a.localized.t :=
    (a.rinsed_match p.t).unique a.localizePreservesMark.t
  have e (g : Bool) : a.localized.t = a.rinsed (z (!g)) * a.rinsed (z g) := by
    rw [←map_mul, ←k g, t]

  have u : Commute (a.rinsed (z (!g))) (a.rinsed (z g)) := by
    show _*_ = _*_
    rw [←e, e (!g), Bool.not_not]
  refine (u.isUnit_mul_iff.mp ?_).2
  rw [←e, ← a.localized.coeff_X ()]
  exact a.localized_localScalars.coeff (MvPolynomial.X_ne_zero _)

lemma SheetFactorization.sheet_isUnit (f : SheetFactorization Q p d)
    (s : PhasedActions H b p m (rawForgetPhase models P d)) (g) :
    IsUnit (s.bare.actionLocalization.rinsed (sheet Q g)) :=
  isUnit_localized (p := s.bare.raw) s.bare.actionLocalization (sheet Q) (f.trace_eq_sheet_mul s) g

section
variable {A : TangleCategories} {L : PhaseLift A} {Q : FilmEvaluation K L.phased}
  {p : AnnularTrace L.phased} {d : PhaseErasure L.phased}

lemma SheetFactorization.turnInvariant (f : SheetFactorization Q p d) (tr : d.Traces L) :
    TurnInvariant p d := by
  intro h t
  cases h with
  | bare => exact f.post t
  | lifted =>
    apply tr.inj (s := nil .lifted models.torus.cylinder) (VertexCharge.SlotBasis.vent _)
      emptyTangle emptyTangle
    erw [tr.erase_post]
    exact f.post t

end

section
open Skein.TangleCategory
variable {q : FilmComposition K} {pp : Placements K}
variable {B : DiskCategories q pp} {S : DiskExtension B} {L : PhaseLift S.categories}
variable {d : PhaseErasure L.phased} {D : ∀ h, AnnularModelAt L.phased b models h}

theorem sheetFactorization (tr : d.Traces L) (u : GeometricRepresentation S L)
    (F : AnnularWords.TorusModel u.eval_phasedFilm ⟨models, D⟩) :
    SheetFactorization u.eval_phasedFilm F.pin d := by
  intro g
  apply Morita.DegreeZeroEnd.unique
  refine Eq.trans ?_ (F.oppositeSheets.factor u.eval_phasedFilm g)
  apply (L.bare (nil .bare models.torus.cylinder) EnhancedSewing.emptyTangle
      EnhancedSewing.emptyTangle).injective
  exact ((tr _ _).trans (u.erase F.mark.movie)).trans (u.erase (forgetPhase F.mark.movie)).symm

end

open Holonomy

variable {D : ∀ h, AnnularModelAt R b models h}

lemma sheet_value (A : SheetEvaluation Q D) (v g) :
    ((A.hol.model .bare).read g).Scalar .nil (sheet Q v).cls
      (if v then g.inv else g.val).trace := by
  refine (HolonomyReader.holAt_diskLabel (A.matched .bare) A.chart_decomposable g _).trans ?_
  refine (A.sheets (ofMonodromy g) _ v (singleSheet_bareSheet ..)).trans ?_
  rw [monodromy_meridian, monodromy_ofMonodromy]

lemma SheetFactorization.value (f : SheetFactorization Q p d) (A : SheetEvaluation Q D) (g) :
    ((A.hol.model .bare).read g).Scalar .nil (traceElement p d .bare).cls (traceProduct g) := by
  have v := sheet_value A false g
  have w := sheet_value A true g
  unfold MatrixModel.Scalar at *
  erw [f true, Morita.DegreeZeroEnd.mul_cls, MatrixModel.mul (y := .nil), show (!true) =
      false from rfl, v, w,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]
  rfl

end ExoticSphere.Charge.Localization

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000
set_option genInjectivity false

namespace Charge.Localization

open _root_.CategoryTheory Limits OAI.CategoryTheory.DG
open Decomposition Skein Skein.EnhancedSewing SlotActions Collar
open SlotAction

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
variable (W : CollarSlots.SlotAtlas O)

variable {b : CylinderOps} {B : BallOperations}

section

structure CompatibleTraces {R : PhasedCategories} (Q : FilmEvaluation B R) (p : AnnularTrace R)
    (d : PhaseErasure R) where
  sheetFactorization : SheetFactorization Q p d
  turnInvariant : TurnInvariant p d
  erase_injective (x) : Function.Injective ((d.forgetPhase (nil .lifted SlideInvariance.torusPiece)).mapCohomology (i := x) (i' := x))
  returns {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
    {b : CylinderOps} (W : CollarSlots.SlotAtlas O) (T : ∀ i, VertexCharge.SeamModel P i)
    (s : PhasedActions CategoryTheory.BigradedDG.perfectHulls b p W.slotActions (rawForgetPhase AnnularWords.models P d)) : s.GradedRetractions

open Skein.TangleCategory
variable {q : FilmComposition B} {pp : Placements B}
variable {base : DiskCategories q pp} {S : DiskExtension base} {L : PhaseLift S.categories}
variable {d : PhaseErasure L.phased} {D : ∀ h, AnnularWords.AnnularModelAt L.phased b
    AnnularWords.models h}

def traces_compatible (tr : d.Traces L) (u : GeometricRepresentation S L)
    (F : AnnularWords.TorusModel u.eval_phasedFilm ⟨AnnularWords.models, D⟩) :
    CompatibleTraces u.eval_phasedFilm F.pin d where
  sheetFactorization := sheetFactorization tr u F
  turnInvariant := (sheetFactorization tr u F).turnInvariant tr
  erase_injective x := tr.inj (VertexCharge.SlotBasis.vent _) x x
  returns W T s := VertexCharge.returns s tr u T (fun d _ => W.armInclusion_else d)
    (sheet u.eval_phasedFilm true) rfl ((sheetFactorization tr u F).sheet_isUnit s true)

end

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
variable (M : Collar.EquivariantModel R)
variable {D : ∀ h, AnnularWords.AnnularModelAt R.diskAction b AnnularWords.models h}
  {Q : FilmEvaluation B R.diskAction}
variable (A : Holonomy.SheetEvaluation Q D)
variable (step : Holonomy.MotionCompatible (A.holonomyReader .bare)
    (Excision.Monodromy.liftFamily R .bare))
variable (ready : CompatibleTraces Q A.hol.pin R.forgetfulTransport)
variable {F : TangleOperad.PerfectAction CategoryTheory.BigradedDG.perfectHulls R.diskAction}
  {K : F.action.OperadLaws} (fit : F.Comparison K)
variable (clear : F.ExtendsPhaseErasure R.forgetfulTransport)
variable {g : Annulus.MixedDiagrams.MixedEvaluation F.action}
  (roll : SlideInvariance.GeneratesBoth g)
variable (T : ∀ i, VertexCharge.SeamModel P i)

include ready

include step in
lemma translations_read_holonomy (s : PhasedActions CategoryTheory.BigradedDG.perfectHulls b
      A.hol.pin W.slotActions (rawForgetPhase AnnularWords.models P R.forgetfulTransport))
    (w : s.bare.PerfectComparison K) :
    TranslationCalibration s.bare (A.hol.model .bare)
      ((Translation.centerAction fit).geometricTranslations w (W.equivariant T)).raw := by
  let y := (Translation.centerAction fit).geometricTranslations w (W.equivariant T)
  obtain ⟨high, cross⟩ := Translation.holonomy_on_generators A.chart_decomposable step (A.matched .bare)
    y.raw (Translation.slot_eq_rawCenter fit w (W.equivariant T) y.raw y.includePerfect)
  refine
    { longitudinal := fun e => high (.letter e)
      transverse := fun e g => cross (.letter e) g
      scalar_eval := ?_
      sheet_forward := ⟨sheet Q false, fun g => sheet_value A false g⟩
      sheet := ⟨sheet Q true, (fun g => sheet_value A true g), ?_⟩ }
  · intro g
    rw [vacuum_class_eq_traceElement]
    exact ready.sheetFactorization.value A _
  · intro t h
    rw [turn_sheet, Localization.mirror, ite_eq_left h]

local notation "goal" =>
  CollarSystem A.hol.pin W.slotActions R.forgetfulTransport (M.realization W PhaseMode.lifted)
    K T (A.hol.model PhaseMode.bare)

local notation "rules" h => ready.turnInvariant.rules (CompatibilityLaws.seamActions (M.annularRealization W b h))
local notation "both" => rawForgetPhase AnnularWords.models P R.forgetfulTransport

private def stackPictures : PreservesMark (rules .lifted).pack (rules .bare).pack both where
  toPreservesActions := CompatibilityLaws.intertwines (M.annularRealization_along W b)
  t := CategoryTheory.BigradedDG.Morita.IsConjugate.refl _

include roll in
private lemma straight_generators (K : F.action.OperadLaws) (h) :
    GeneratedByStraightObjects (rules h).pack := by
  cases h with
  | lifted =>
    exact SlideInvariance.fuel_lit K (A.hol.model .bare)
      (stackPictures W M A ready) ready.erase_injective roll
  | bare => exact SlideInvariance.fuel_bare K (A.hol.model .bare) _ roll

local notation "sideActionAt" h => SideAction CategoryTheory.BigradedDG.perfectHulls (M.annularRealization W b h) (rules h)

def assembleCollarsAux
    (fractions : CategoryTheory.BigradedDG.Morita.FractionCalculus) (fit : F.Comparison K)
      (clear : F.ExtendsPhaseErasure R.forgetfulTransport)
    (left : sideActionAt .lifted)
    (right : sideActionAt .bare) : goal :=
  let s : PhasedActions CategoryTheory.BigradedDG.perfectHulls b A.hol.pin W.slotActions both :=
    left.compareActions right fractions (M.annularRealization_along W b)
      (CategoryTheory.BigradedDG.Morita.IsConjugate.refl _) rfl
  let w :=
    (M.annularRealization_along W b).liftsAction (M.annularRealization W b .lifted).compatible
      (M.annularRealization W b .bare).compatible
    fractions fit clear s
  { localization := s
    actions := w
    translations := (Translation.centerAction fit).geometricTranslations w.bare (W.equivariant T)
    returns := ready.returns W T s
    holonomy := translations_read_holonomy W A step ready fit T s w.bare
    vacuum := left.vacuumCharge
    denominators := left.diagramLocalization
    localizedAction := left.localizedAction }

omit ready in
attribute [local instance] DGCat.relativeDK in
private lemma collar_dkEquivalence (h) (x y) :
    DGCat.DKEquivalence ((GluingSquare.signedColor (M.restrictedDiagram W h)).splitSum x y) :=
  SplitDiagram.segal_splitSum _ (M.restrictedDiagram_segal.pull _) _ _

attribute [local instance] pureLoc_morita sifted_tensor

def assembleCollars : goal := by
  have globes (h) : Nonempty (sideActionAt h) :=
    CompatibilityLaws.liftAction CategoryTheory.BigradedDG.perfectHulls (M.annularRealization W b h) (rules h) (collar_dkEquivalence W M h)
      (straight_generators W M A ready roll K h)
  exact assembleCollarsAux W M A step ready T HasOreLocalization.fractions.some fit clear
    (globes .lifted).some (globes .bare).some

opaque sealedCollars :
    {x : goal // x = assembleCollars W M A step ready fit clear roll T} :=
  ⟨_, rfl⟩

/-- Slot localization and actions. -/
def collarConstruction : goal :=
  (sealedCollars W M A step ready fit clear roll T).val

end Charge.Localization

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge
open Decomposition Skein.EnhancedSewing SlotActions

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

namespace Localization

theorem straight_stacks_generate :
    SlideInvariance.GeneratesBoth Annulus.MixedDiagrams.mixedEvaluation :=
  SlideInvariance.generatesBoth (F := Annulus.MixedDiagrams.diagramActions)
    Annulus.MixedDiagrams.mixedEvaluation Annulus.ParallelCores.vacuum_retract
    Diagram.woven_torusInduction Excision.bandAdjunctions.cylinderOps

def collarSystem :
    CollarSystem Annulus.annularHolonomy.pin Seams.Sewing.restrictedDecomposition.slotActions
      Excision.Chamber.reflection.forgetfulTransport
    (Excision.Chamber.enhancedModel.realization Seams.Sewing.restrictedDecomposition .lifted)
      Annulus.MixedDiagrams.diagramSystem Seams.vertexModel (Annulus.annularHolonomy.model .bare) :=
  collarConstruction Seams.Sewing.restrictedDecomposition Excision.Chamber.enhancedModel
    Annulus.Holonomy.sheetEvaluation
    (Annulus.Holonomy.comparisonData.compatibleReaders.motion .bare)
    (traces_compatible Annulus.ParallelCores.traces Excision.cylinderAction Annulus.annularHolonomy)
    (Excision.Chamber.reflection.hullCompatible CategoryTheory.BigradedDG.perfectHulls)
    (Excision.Chamber.reflection.tangleOperadClear CategoryTheory.BigradedDG.perfectHulls)
    straight_stacks_generate Seams.vertexModel

abbrev collarLocalization := collarSystem.localization

end Localization

def localizedCollars :
    Collar.CollarData CategoryTheory.BigradedDG.perfectHulls Excision.bandAdjunctions.cylinderOps
      (R := Excision.phaseLift.phased) (M := Annulus.parallelCores.models)
      Annulus.annularHolonomy.pin Seams.decomposition :=
  Localization.collarLocalization.geometricLocalization

theorem Localization.diagonal_commutes : Diagonal.CentralParameter localizedCollars.annular :=
  Localization.collarLocalization.slot_centralDegreeZero _

namespace Localization

def sewingAction : BigradedTrace.GenericLocalization localizedCollars :=
  collarSystem.localizedAction.comparisonSystem collarLocalization collarSystem.denominators
    CategoryTheory.BigradedDG.moduleLocalization

end Localization
end Charge

end

end OAI.Geometry.ExoticSphere
