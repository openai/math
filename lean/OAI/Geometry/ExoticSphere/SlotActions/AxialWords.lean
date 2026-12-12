import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.SlotActions.CircleTranslations
import OAI.Geometry.ExoticSphere.SlotActions.DualMatrices
import OAI.Geometry.ExoticSphere.SlotActions.LayerEvaluation
import OAI.Geometry.ExoticSphere.SlotActions.ParallelStacks
import OAI.Geometry.ExoticSphere.SlotActions.PhaseReflection
import OAI.Geometry.Skein.SolidTorus.ParallelValues
import OAI.Geometry.Skein.TorusSlopes.CrossingExchange

/-!
Matrix evaluation of axial words gives the charge identities before and after localization.
-/

/-! ## Axis calibration by reading -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

namespace CategoryTheory.Graded.ScalarExtension.GradedCategory.Iso
variable {S : GradedCategory} {x y : S}

def back (p : S.Iso x y) : S.Iso y x :=
  ⟨p.inv, p.hom, p.inv_degree, p.hom_degree, p.hom_inv, p.inv_hom⟩

def conjugate (p : S.Iso x y) (a : S.EndZero x) : S.EndZero y :=
  EndZero.mk _ (p.hom_degree.mulL (a.grade.mulL p.inv_degree))

lemma conjugate_cls (p : S.Iso x y) (a : S.EndZero x) :
    (p.conjugate a).cls = p.hom ▪ a.cls ▪ p.inv := rfl

lemma turned (p : S.Iso x y) (a : S.EndZero x) :
    p.back.Square p.back (p.conjugate a).cls a.cls := by
  change p.inv ▪ p.hom ▪ a.cls ▪ p.inv = _
  rw [← S.assoc, p.inv_hom, S.one_mul]
  rfl

lemma dualSummand_of (p : S.Iso x y) {a b : S.EndZero x} {z}
    (h : DualSummand z (p.conjugate a) (p.conjugate b)) :
    DualSummand z a b :=
  h.step p.back (p.turned a) (p.turned b)

end CategoryTheory.Graded.ScalarExtension.GradedCategory.Iso

namespace Geometry.ExoticSphere.SlotActions
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)
open scoped OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory
open Skein.TorusSlopes AnnularWords Skein.EnhancedSewing Manifold.Gluing

local notation "Old" => Word PhaseMode.bare

structure AxialWordRealization {p : SlotSystem} (t : TranslationAction p) where
  obj : Old → p.balancedSlots
  vac : p.balancedSlots.Iso (obj .nil) p.balancedUnit
  join (x y : Old) : p.balancedSlots.Iso (p.balancedTensor.obj (obj x) (obj y)) (obj (x.append y))
  matrixMap (g : GL₂) {x y} : p.balancedSlots.h (obj x) (obj y) →ₗ[ℂ] RepHom x y
  one (g x) : matrixMap g (p.balancedSlots.one (obj x)) = 1
  mul (g) {x y z} (a : p.balancedSlots.h (obj y) (obj z)) (b : p.balancedSlots.h (obj x) (obj y)) :
    matrixMap g (a ▪ b) = matrixMap g a * matrixMap g b
  faithful {x y} (a : p.balancedSlots.h (obj x) (obj y)) :
    p.balancedSlots.IsHomogeneous 0 a → (∀ g, matrixMap g a = 0) → a = 0
  lift {x y} (A : RepHom x y) :
    MatrixCoefficient x y (fun _ => A) →
    ∃ a, p.balancedSlots.IsHomogeneous 0 a ∧ ∀ g, matrixMap g a = A
  map_tensor (g) {x y} (a : p.balancedSlots.h (obj x) (obj x)) (b : p.balancedSlots.h (obj y) (obj y))
    (i j k l) :
    matrixMap g ((join x y).hom ▪ p.balancedTensor.h a b ▪ (join x y).inv) (Fin.append i k)
      (Fin.append j l) = matrixMap g a i j * matrixMap g b k l

  sheet : p.gradedTensor.UnitEnd
  divides : sheet ∣ p.t
  fixed (l : TorusMatrix) : l.det = 1 → p.turnUnitEnd l sheet = sheet
  silver (g x) :
    matrixMap g (component (obj x) (p.faceScalarAction sheet)).cls = g.inv.trace • 1
  scalar_eval (g x) :
    matrixMap g (component (obj x) (p.faceScalarAction p.t)).cls = traceProduct g • 1
  steady (e) : component (obj (.letter e)) (p.face (t.slot firstSlope)) = 1
  transverse (g e) :
    matrixMap g (component (obj (.letter e)) (p.face (t.slot (-secondSlope)))).cls = act (.letter e) g

namespace AxialWordRealization
variable {p : SlotSystem} {t : TranslationAction p} (r : AxialWordRealization t)
variable {x y : Old}

lemma faithful_eq {a b : p.balancedSlots.h (r.obj x) (r.obj y)}
    (ga : p.balancedSlots.IsHomogeneous 0 a) (gb : p.balancedSlots.IsHomogeneous 0 b)
      (eq : ∀ g, r.matrixMap g a = r.matrixMap g b) :
    a = b :=
  sub_eq_zero.mp (r.faithful _ (ga.sub gb) (fun g => by rw [map_sub, eq g, sub_self]))

def evaluateEnd (g : GL₂) (x) : p.balancedSlots.EndZero (r.obj x) →ₐ[ℂ] RepHom x x where
  toFun a := r.matrixMap g a.cls
  map_zero' := map_zero _
  map_one' := r.one ..
  map_mul' _ _ := r.mul ..
  map_add' _ _ := map_add ..
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r.matrixMap g (z • p.balancedSlots.one (r.obj x)) = _
    rw [map_smul, r.one]

lemma cell_ext {a b : p.balancedSlots.EndZero (r.obj x)}
    (eq : ∀ g, r.evaluateEnd g x a = r.evaluateEnd g x b) : a = b :=
  GradedCategory.EndZero.ext (r.faithful_eq a.grade b.grade eq)

def evaluateCenter (g : GL₂) (e : Bool) : p.balancedSlots.Center →ₐ[ℂ] Mat2 :=
  (DualMatrices.square e).toAlgHom.comp ((r.evaluateEnd g (.letter e)).comp (component _))

lemma evaluateCenter_eq_square (g e d) :
    r.evaluateCenter g e d =
      DualMatrices.square e (r.matrixMap g (component (r.obj (.letter e)) d).cls) := rfl

lemma eval_parameter (g e) :
    r.evaluateCenter g e (p.faceScalarAction p.t) = traceProduct g • 1 := by
  rw [r.evaluateCenter_eq_square, r.scalar_eval, map_smul, map_one]

lemma inspect_sheet (g e) :
    r.evaluateCenter g e (p.faceScalarAction r.sheet) = g.inv.trace • 1 := by
  rw [r.evaluateCenter_eq_square, r.silver, map_smul, map_one]

lemma eval_dualAxis (g e) :
    r.evaluateCenter g e (p.face (t.slot (TranslationAction.dualAxis e))) =
      DualMatrices.cross g e := by
  have s : r.evaluateCenter g e (p.face (t.slot (-secondSlope))) = DualMatrices.wire g e := by
    rw [r.evaluateCenter_eq_square, r.transverse, DualMatrices.square_act]
  cases e
  · refine left_inv_eq_right_inv ?_ (DualMatrices.cross_inverse g)
    rw [← s, ← map_mul, ← map_mul, ← t.add]
    rw [TranslationAction.dualAxis, Bool.cond_false, add_neg_cancel, t.zero, map_one, map_one]
  · exact s

lemma matrix_eq (g e) :
    r.evaluateCenter g e (t.descendedMap r.sheet e) = DualMatrices.tracelessPart g e := by
  rw [TranslationAction.descendedMap, map_sub, map_mul, map_mul, map_ofNat, r.eval_parameter,
    r.inspect_sheet, r.eval_dualAxis, DualMatrices.tracelessPart, DualMatrices.scaledCrossing,
    mul_assoc, smul_mul_assoc, one_mul]

lemma fork (e) :
    p.slotDiscriminant.IsSquareRoot (r.obj (.letter e)) (t.descendedMap r.sheet e) := by
  refine r.cell_ext (fun g => (DualMatrices.square e).injective ?_)
  change r.evaluateCenter g e _ = r.evaluateCenter g e (p.faceScalarAction p.discriminant)
  rw [map_pow, r.matrix_eq, DualMatrices.tracelessPart_sq,
    SlotSystem.discriminant, map_mul, map_mul, map_sub, map_sub, map_ofNat, map_ofNat, r.eval_parameter]
  have a : (4 : Mat2) = (4 : ℂ) • (1 : Mat2) :=
    (map_ofNat (algebraMap ℂ Mat2) 4).symm.trans (Algebra.algebraMap_eq_smul_one _)
  rw [a, ← sub_smul, smul_mul_assoc, one_mul, smul_smul]

/-- Detect the pair identities by notes, after transporting through join. -/
lemma dualSummand_of_tracelessPart (e : Bool) (a b : p.balancedSlots.EndZero (r.obj (DualMatrices.pair e)))
    (l : ∀ g, DualMatrices.Left (r.matrixMap g a.cls) (DualMatrices.tracelessPart g e))
    (m : ∀ g, DualMatrices.Right (r.matrixMap g b.cls) (DualMatrices.tracelessPart g (!e))) :
    GradedCategory.DualSummand (r.obj .nil) a b := by
  obtain ⟨u, gu, U⟩ := r.lift _ (DualMatrices.span _ (DualMatrices.bow_intertwines e))
  obtain ⟨v, gv, V⟩ := r.lift _ (DualMatrices.span _ (DualMatrices.loop_intertwines e))
  refine ⟨u, v, gu, gv, ?_, ?_, ?_⟩
  · exact r.faithful_eq (gv.mulL gu) ((p.balancedSlots.one_g _).add (p.balancedSlots.one_g _))
      (fun g => by rw [r.mul, map_add, r.one, U, V, DualMatrices.loop_bow])
  · exact r.faithful _ (gv.mulL (a.grade.mulL gu)) (fun g => by
      rw [r.mul, r.mul, V, U]
      exact (l g).touches (DualMatrices.tracelessPart_trace ..))
  · refine r.faithful_eq
      ((a.grade.mulL (gu.mulL gv)).add ((gu.mulL gv).mulL a.grade)) (a.grade.add b.grade) ?_
    intro g
    simp only [map_add, r.mul, U, V]
    exact (l g).boxes (DualMatrices.tracelessPart_pair g e ▸ m g)
      (DualMatrices.tracelessPart_trace ..)

def invariantDivisor : InvariantDivisor t where
  divisor := r.sheet
  fixed := r.fixed
  divides := r.divides
  object e := r.obj (.letter e)
  longitudinal_eq_one := r.steady
  splitting := r.fork
  dualPair e := by
    refine GradedCategory.DualSummand.vac ?_ r.vac
    apply (r.join (.letter e) (.letter (!e))).dualSummand_of
    apply r.dualSummand_of_tracelessPart e
    · intro g i j k l
      rw [DualMatrices.lines_def, DualMatrices.lines_def, GradedCategory.Iso.conjugate_cls,
        GradedCategory.BilinearFunctor.leftEndZero, GradedCategory.GradedFunctor.endZero_cls, GradedCategory.BilinearFunctor.left_h]
      rw [← r.matrix_eq, r.evaluateCenter_eq_square, DualMatrices.square_app]
      erw [r.map_tensor, r.one, Matrix.one_apply, Matrix.one_apply]
      simp only [Equiv.apply_eq_iff_eq]
    · intro g i j k l
      rw [DualMatrices.lines_def, DualMatrices.lines_def, GradedCategory.Iso.conjugate_cls,
        GradedCategory.BilinearFunctor.rightEndZero, GradedCategory.GradedFunctor.endZero_cls, GradedCategory.BilinearFunctor.right_h]
      rw [← r.matrix_eq, r.evaluateCenter_eq_square, DualMatrices.square_app]
      erw [r.map_tensor, r.one, Matrix.one_apply, Matrix.one_apply]
      simp only [Equiv.apply_eq_iff_eq]

end AxialWordRealization

variable {r : HeightSplitting} {M : Models} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {m : PlacementData M P}
variable {D : AnnularModelAt R b M .bare} {Z : AnnulusInTorus M}

def GeometricActions.stage (a : GeometricActions H R b m .bare) (Q : TorusModelAt D Z) (x : Old) :
    a.raw.balancedSlots :=
  (⟨(onTorus Z R D.words).obj x, fun z => a.raw.toUnitAssociators.slide Q z x⟩ :
    {y // a.raw.Balanced y})

variable {a : GeometricActions H R b m .bare} {Q : TorusModelAt D Z} {t : TranslationAction a.raw}

namespace TranslationCalibration
variable (e : TranslationCalibration a Q t)

def topSheet := e.sheet.choose

lemma top_read (g) :
    (Q.read g).Scalar .nil e.topSheet.cls g.inv.trace :=
  e.sheet.choose_spec.1 g

lemma top_divides : e.topSheet ∣ a.raw.t := by
  obtain ⟨z, s⟩ := e.sheet_forward
  refine ⟨z, a.evaluateAtHolonomy_ext Q (fun g => ?_)⟩
  rw [map_mul]
  have h : a.evaluateAtHolonomy Q g a.raw.t = traceProduct g := via_readVac _ (e.scalar_eval g)
  have i : a.evaluateAtHolonomy Q g e.topSheet = g.inv.trace := via_readVac _ (e.top_read g)
  have j : a.evaluateAtHolonomy Q g z = g.val.trace := via_readVac _ (s g)
  rw [h, i, j, mul_comm]; rfl

lemma map_faceScalarAction (z : a.raw.gradedTensor.UnitEnd) (g s)
    (h : (Q.read g).Scalar .nil z.cls s) (x) :
    (Q.read g).map (x := x) (y := x) (component (a.stage Q x) (a.raw.faceScalarAction z)).cls =
      s • 1 := by
  rw [← via_readVac _ h]
  exact a.raw.toUnitAssociators.scalar_insR (Q.read g) z x

def axialWordRealization : AxialWordRealization t where
  obj := a.stage Q
  vac := GradedCategory.Iso.refl a.raw.balancedUnit
  join x y := a.raw.slots.gradedRestrictionIso _ (Q.tensorIso.app x y)
  matrixMap g := (Q.read g).map
  one g := (Q.read g).one
  mul g := (Q.read g).mul
  faithful := Q.faithful
  lift _ h := (Q.range _ _ _).mp h
  map_tensor g := (Q.read g).map_tensor
  sheet := e.topSheet
  fixed := e.sheet.choose_spec.2
  divides := e.top_divides
  silver g := map_faceScalarAction _ _ _ (e.top_read g)
  scalar_eval g := map_faceScalarAction _ _ _ (e.scalar_eval g)
  steady s := GradedCategory.EndZero.ext (e.longitudinal s)
  transverse g s := e.transverse s g

def invariantDivisor : InvariantDivisor t := e.axialWordRealization.invariantDivisor

end TranslationCalibration
end Geometry.ExoticSphere.SlotActions

end

end OAI

/-! ## The actual torus -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Charge.Collar Incidence Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

open Skein.EnhancedSewing Manifold.Gluing

namespace SlideInvariance

open Annulus.MixedDiagrams

variable {F : Skein.TangleOperad} (g : MixedEvaluation F)

def GeneratesPhased : Prop :=
  ∀ x, (F.nil .lifted torusPiece).BuiltFrom
    (fun y => ∃ s : OrderedSlopes, y ∈ g.val (emptyTorusColor .lifted) 0 s.link) x

variable (b : CylinderOps)
include b

lemma overlay_exchange {l c e : OrderedSlopes}
    (h : Diagram.Exchange thickenedTorus l.link c.link e.link) (s : OrderedSlopes) :
    Diagram.Exchange thickenedTorus (overlay l s).link (overlay c s).link (overlay e s).link := by
  simp only [overlay_diagram b .bare]
  exact h.place_union _ _ ((pair b .bare).underlying.disjointRanges.mono_right
      (Set.image_subset_range _ _))

lemma exchange_stacks {v w u} (k : intersectionNumber w v = 1) (h : Primitive u) :
    ∃ l c e : OrderedSlopes, l.slopes = [v+w, u] ∧ c.slopes = [v, w, u] ∧ e.slopes = [v-w, u] ∧
      Diagram.Exchange thickenedTorus l.link c.link e.link := by
  let x := { CrossingResolution.low with slope := v, primitive := primitive_right k }
  let y := { CrossingResolution.high with slope := w, primitive := primitive_left k }
  let p := { CrossingResolution.low with slope := v+w, primitive := primitive_sum k }
  let n := { CrossingResolution.low with slope := v-w, primitive := primitive_diff k }
  let z := { CrossingResolution.low with slope := u, primitive := h }
  have t : x.height < y.height := CrossingResolution.rises
  have a : (OrderedSlopes.one x).Before (OrderedSlopes.one y) := by
    simpa [OrderedSlopes.Before, OrderedSlopes.one] using t
  have e : Diagram.Exchange thickenedTorus (OrderedSlopes.one p).link
      ((OrderedSlopes.one x).join (OrderedSlopes.one y) a).link (OrderedSlopes.one n).link := by
    rw [OrderedSlopes.link_join]
    simp only [OrderedSlopes.link_one]
    exact det_stroke y x p n k t rfl rfl
  exact ⟨_,_,_,by rw [slopes]; rfl,by rw [slopes]; rfl,by rw [slopes]; rfl,
    overlay_exchange b e (OrderedSlopes.one z)⟩

omit b in
lemma preservesMark_exact (s : OrderedSlopes) :
    (chargeLabels g .bare).assigned 0 s.slopes =
      (g.normalizedValues (emptyTorusColor .bare) 0 s.link : ℤ → F.nil .bare torusPiece → Prop) := by
  funext k x
  exact propext (preservesMark_zero_iff ..)

lemma chargeRules : (chargeLabels g .bare).ChargeRules where
  unique_label := uniq g
  doubleCharge := doubleCharge g
  parity := parity g
  flip := flip g
  cross k h := by
    obtain ⟨l, c, e, a, u, v, t, m, L, C, E⟩ := exchange_stacks b k h
    rw [←a, ←u, ←v, preservesMark_exact, preservesMark_exact, preservesMark_exact]
    have r := g.cross (emptyTorusColor .bare) 0 m
    rw [g.move _ _ L, g.move _ _ C, g.move _ _ E] at r
    exact r

end SlideInvariance

open Annulus.MixedDiagrams

variable {R : PhasedCategories} {H : Morita.PerfectHulls} {F : Skein.TangleOperad.PerfectAction H R}
variable {r : HeightSplitting} {P : SeamDecomposition r} {m : PlacementData AnnularWords.models P}
  {b : CylinderOps}
variable {h : PhaseMode}

namespace GeometricActions

def localizedLabels (a : GeometricActions H R b m h) (g : MixedEvaluation F.action) :
    ChargeLabels a.actionLocalization.localizedHull.slots :=
  (SlideInvariance.chargeLabels g h).sent a.actionLocalization.localizeHull.slots (F.action.shift _)

lemma compatible {a : GeometricActions H R b m h} {K : F.action.OperadLaws}
    (w : a.PerfectComparison K) (g : MixedEvaluation F.action) :
    (a.localizedLabels g).CompatibleSlotOperations
      a.actionLocalization.localizedHull.toSlotOperations :=
  (SlideInvariance.compatible g m R b).sent _ _
    w.localizeHullPreservesMark.vac
    (fun x y => w.localizeHullPreservesMark.stack.isomorphic (x, y))
    (fun t => (w.localizeHullPreservesMark.turn t).isomorphic)

lemma chargeRules (a : GeometricActions H R b m .bare) (g : MixedEvaluation F.action) :
    (a.localizedLabels g).ChargeRules :=
  (SlideInvariance.chargeRules g b).sent _ _ (fun t => t.map _)

variable (a : GeometricActions H R b m h) (g : MixedEvaluation F.action)
variable {ps : List TorusLabel} {v : TorusLabel} {k : ℤ}

lemma comparison_tracks {x} (e : (SlideInvariance.chargeLabels g h).assigned v ps k x) :
    (a.localizedLabels g).assigned v ps k (a.actionLocalization.localizeHull.slots.obj x) :=
  ⟨x, e, .refl ..⟩

lemma localization_tracks {x} (e : (SlideInvariance.raw g h).assigned v ps k x) :
    (a.localizedLabels g).assigned v ps k (a.actionLocalization.localizationMap.slots.obj x) :=
  ⟨_, e, a.actionLocalization.localizedInclusion.slots.isomorphic x⟩

open AnnularWords (AnnularModelAt AnnulusInTorus onTorus TorusModelAt Word)

abbrev localizedWord (D : AnnularModelAt R b AnnularWords.models h) (z : AnnulusInTorus AnnularWords.models) (x : Word h) :
    a.actionLocalization.localizedHull.slots :=
  a.actionLocalization.localizationMap.slots.obj ((onTorus z R D.words).obj x)

lemma localizedWord_track (D : AnnularModelAt R b AnnularWords.models h) (z : AnnulusInTorus AnnularWords.models) (x : Word h)
    (n : ps.length = x.n) (d : ∀ v ∈ ps, EqualUpToSign v firstSlope) :
    (a.localizedLabels g).assigned (x.weight, 0) ps 0 (a.localizedWord D z x) := by
  have c : OrderedSlopes.Valid ps := by
    intro v hv
    rcases d v hv with rfl|rfl
    · exact primitive_firstSlope
    · exact primitive_firstSlope.neg
  obtain ⟨s, rfl⟩ := c.orderedSlopes
  apply a.localization_tracks
  exact (SlideInvariance.preservesMark_iff _ _).mpr
    (Skein.SolidTorus.along_eval g z R D.straight x s
      (fun p hp => d p.slope (List.mem_map_of_mem hp)) (by simpa [OrderedSlopes.slopes] using n))

lemma localizedWord_pair (D : AnnularModelAt R b AnnularWords.models h) (z : AnnulusInTorus AnnularWords.models)
    (Q : TorusModelAt D z) (x y) :
    a.actionLocalization.localizedHull.slots.Isomorphic
      (a.actionLocalization.localizedHull.tensor.obj₂ (a.localizedWord D z x)
        (a.localizedWord D z y))
      (a.localizedWord D z (x.append y)) :=
  (a.actionLocalization.inlayPreservesMark.stack.symm.isomorphic (_, _)).trans
    (Isomorphic.map a.actionLocalization.localizationMap.slots ⟨Q.tensorIso.app x y⟩)

end GeometricActions

open AnnularWords (AnnularModelAt AnnulusInTorus onTorus TorusModelAt Word)

namespace LocalizedTranslations

variable {K : F.action.OperadLaws} {a : GeometricActions H R b m .bare} {w : a.PerfectComparison K}
  (y : LocalizedTranslations w)
variable {D : AnnularModelAt R b AnnularWords.models .bare} {z : AnnulusInTorus AnnularWords.models} {Q : TorusModelAt D z}
  (e : TranslationCalibration a Q y.raw)

def invariantDivisor : InvariantDivisor y.localizedHull :=
  (a.actionLocalization.preservesCalibration _ _ y.inlay.slot).invariantDivisor e.invariantDivisor

def axial :
    DualWeightObjects ((y.invariantDivisor e).translationWeights
        a.actionLocalization.localizedHull_localScalars) firstSlope :=
  (y.invariantDivisor e).dualWeightObjects _

lemma axial_raw (s) :
    (y.axial e).raw s = a.localizedWord D z (.letter s) := rfl

variable (g : MixedEvaluation F.action)

lemma pair_track :
    (a.localizedLabels g).NeutralLabel [firstSlope, -firstSlope] (a.localizedWord D z
        ((Word.letter true).append (.letter false))) := by
  have r := a.localizedWord_track g D z ((Word.letter true).append (.letter false))
    (ps := [firstSlope, -firstSlope]) rfl (by simp [EqualUpToSign])
  rwa [Word.weight_append, Word.weight_letter, Word.weight_letter] at r

def chargeDecomposition : ChargeDecomposition a.actionLocalization.localizedHull where
  toTranslationWeights := (y.invariantDivisor e).translationWeights a.actionLocalization.localizedHull_localScalars
  chargeLabels := a.localizedLabels g
  chargeRules := a.chargeRules g
  compatibleSlotOperations := GeometricActions.compatible w g
  axial := y.axial e
  hasLabel_axial s := by
    rw [axial_raw]
    apply (a.localizedLabels g).hasLabel
    have r := a.localizedWord_track g D z (.letter s) (ps := [duoLabel firstSlope s]) rfl
      (by cases s <;> simp [EqualUpToSign, duoLabel])
    rw [Word.weight_letter] at r
    cases s <;> exact r
  neutralLabel_axial := by
    rw [axial_raw, axial_raw]
    exact (a.localizedLabels g).isomorphic (pair_track g) (a.localizedWord_pair D z Q _ _).symm

end LocalizedTranslations

variable {d : PhaseErasure R} {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {s : PhasedActions H b pin m (rawForgetPhase AnnularWords.models P d)}

namespace ActionComparison
variable {K : F.action.OperadLaws} (w : ActionComparison s K) (g : MixedEvaluation F.action)
variable {v : TorusLabel} {ps : List TorusLabel} {k : ℤ}

include w in
lemma erase_preservesMark {x} (h : (s.lit.localizedLabels g).assigned v ps k x) :
    (s.bare.localizedLabels g).assigned v ps k (s.localizationMap.localizedHull.slots.obj x) := by
  obtain ⟨y, t, i⟩ := h
  exact ⟨_, SlideInvariance.erase g t, (w.localizeHullNaturalIso.slots.symm.isomorphic y).trans
      (i.map _)⟩

lemma lift_preservesMark {x} (h : (s.bare.localizedLabels g).assigned 0 ps k x) :
    ∃ y, (s.lit.localizedLabels g).assigned 0 ps k y := by
  obtain ⟨_, t, _⟩ := h
  obtain ⟨_, e⟩ := SlideInvariance.lift g t
  exact ⟨_, s.lit.comparison_tracks g e⟩

include w in
lemma localizedHull_growth (chest : SlideInvariance.GeneratesPhased g) (x) :
    s.lit.actionLocalization.localizedHull.slots.BuiltFrom
      (fun y => ∃ ps, (s.bare.localizedLabels g).HasLabel 0 ps
          (s.localizationMap.localizedHull.slots.obj y)) x := by
  obtain ⟨y, ⟨i⟩⟩ := w.lit.localizeHull_slot.dense x
  refine .retract i ((chest y).map s.lit.actionLocalization.localizeHull.slots ?_)
  rintro y ⟨t, e⟩
  rw [←map_zero SlideInvariance.chargeOfTorusLabel] at e
  obtain ⟨_, a⟩ := (SlideInvariance.hasLabel_iff g t).mpr e
  exact .of ⟨_, _, w.erase_preservesMark g (s.lit.comparison_tracks g a)⟩

end ActionComparison

abbrev PhasedActions.ChargedRepresentatives (s : PhasedActions H b pin m
      (rawForgetPhase AnnularWords.models P d)) :=
  ExtremalRepresentatives (q := s.lit.actionLocalization.localizedHull)
    (p := s.bare.actionLocalization.localizedHull) s.localizationMap.localizedHull

variable {K : F.action.OperadLaws} {w : ActionComparison s K}
variable {D : AnnularModelAt R b AnnularWords.models .bare} {z : AnnulusInTorus AnnularWords.models} {Q : TorusModelAt D z}

def LocalizedTranslations.extremalRepresentatives (y : LocalizedTranslations w.bare)
    (e : TranslationCalibration s.bare Q y.raw) (g : MixedEvaluation F.action)
    (chest : SlideInvariance.GeneratesPhased g) (rtn : s.GradedRetractions) :
    s.ChargedRepresentatives where
  toChargeDecomposition := y.chargeDecomposition e g
  preservesMark := s.localizationMap.localizedHullPreservesMark
  gradedRetraction := rtn.slot
  perfect := s.lit.actionLocalization.perfect
  unit_ne_zero := s.bare.localizedHull_unit_ne_zero Q e.scalar_eval
  axial_pair_lifts := by
    obtain ⟨x, a⟩ :=
      ActionComparison.lift_preservesMark g ((y.chargeDecomposition e g).pair_parallelStack
          primitive_firstSlope)
    exact ⟨x, w.erase_preservesMark g a⟩
  generated_by_neutral := w.localizedHull_growth g chest

namespace PhasedActions.ChargedRepresentatives
variable (C : s.ChargedRepresentatives)

def tiles : TorusLines s.slotLocalization where
  labelObject := C.extremalObject
  zero := C.extremalObject_zero
  neg := C.extremalObject_neg
  id_ne_zero := C.extremalObject_unit_ne_zero
  orth := C.extremalObject_orth
  gen := C.extremalObject_gen
  stack := C.extremalObject_stack
  turn := C.extremalObject_turn

lemma localizedWord_occurs (w : ActionComparison s K) (g : MixedEvaluation F.action)
    (palette : C.chargeLabels = s.bare.localizedLabels g)
    (D : AnnularModelAt R b AnnularWords.models .lifted) (z : AnnulusInTorus AnnularWords.models) (x : Word .lifted) :
    s.slotLocalization.category.RetractOfShifts (s.lit.localizedWord D z x) (fun y d => d = 0 ∧ ∃ v,
        y = C.tiles.labelObject v) := by
  obtain ⟨n, h⟩ : ∃ n, n*2 = x.n := by
    have a := x.toSigns.parity
    rw [x.balanced rfl] at a
    exact ⟨x.n / 2, by omega⟩
  have t :
      C.chargeLabels.ParallelStack firstSlope n (s.localizationMap.localizedHull.slots.obj
          (s.lit.localizedWord D z x)) := by
    rw [palette]
    apply w.erase_preservesMark g
    have e := s.lit.localizedWord_track g D z x (ps := List.replicate (n*2) firstSlope)
      (by rw [List.length_replicate, h])
      (by intro v hv; exact .inl (List.mem_replicate.mp hv).2)
    rw [x.balanced rfl] at e
    exact e
  exact (C.parallelStack_occurs primitive_firstSlope t).mono (by
    rintro _ _ ⟨rfl, _, _, rfl⟩
    exact ⟨rfl, _, rfl⟩)

end PhasedActions.ChargedRepresentatives

end SlotActions

end

end OAI.Geometry.ExoticSphere
