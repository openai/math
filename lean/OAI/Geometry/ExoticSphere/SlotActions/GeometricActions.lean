import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.CategoryTheory.BigradedDG.Morita.TensorPowerLocalization
import OAI.Geometry.ExoticSphere.SlotActions.VertexActions

/-!
Stacking, sliding and coupling at a vertex realize the actions of the slot category on cohomology.
-/

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.ExoticSphere.Charge.Collar OAI.Geometry.ExoticSphere.Incidence
  OAI.Geometry.Manifold.TorusGluing OAI.Geometry.Manifold.Gluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity
  PhasedCategories.post

lemma CategoryTheory.BigradedDG.Morita.QuasiFunctor.toEnd_analog {I J : Type}
    {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {f : I → J}
    (F : Morita.QuasiFunctor A B f) (i j) (e : f i = j) (z : A.cohomHom i i) :
    Morita.IsConjugate (A := B) (x := j) ((F.toEnd i j e).mapCohomology (i := ()) (i' := ()) z)
      (F.mapCohomology z) := by
  cases e
  change Morita.IsConjugate (A := B) ((F.endAt i).mapCohomology (i := ()) (i' := ()) z)
    (F.mapCohomology z)
  rw [Morita.QuasiFunctor.endAt_h]
  exact Morita.IsConjugate.refl _

namespace Geometry.ExoticSphere.SlotActions
variable {r : HeightSplitting}

abbrev geometricCategories (R : PhasedCategories) (M : AnnularWords.Models)
    (P : SeamDecomposition r) (h : PhaseMode) :
    SlotCategories where
  slots := AnnularWords.SurfaceCategory R h M.torus
  vertices i := (R.emptyBoundaryCategory h (negativePortPiece P i)).bundled
  slotUnit := emptyTangle
  vertexVacuum _ := emptyTangle

structure PlacementData (M : AnnularWords.Models) (P : SeamDecomposition r) where
  turn (l : TorusMatrix) : Manifold.Collars.OrientedEmbedding M.torus.cylinder.inside M.torus.cylinder.inside
  chart (l z w) : ((turn l).f (z, w)).1 = l.act z ∧
    ((turn l).f (z, w)).2.val = l.det * w.val
  split {i} (d : IncidentSlots i) :
    Skein.TangleCategory.SplitPlace (negativePortPiece P i).inside M.torus.cylinder.inside (negativePortPiece P i).inside
  edge {i} (d : IncidentSlots i) (z w) :
    ∃ h : Half, h.val = (1-w.val)/4 ∧
    (negativePortPiece P i).interiorInclusion ((split d).r.f (z, w)) =
      (negativePortPiece P i).collar ((P.seamBoundary i).chart d z) h

variable {M : AnnularWords.Models} {P : SeamDecomposition r}

namespace PlacementData
variable (m : PlacementData M P) (R : PhasedCategories) (b : CylinderOps) (h : PhaseMode)

abbrev lay {i} (d : IncidentSlots i) :=
  R.emptyBoundaryOps.binaryOp h _ _ _ (m.split d)

lemma left {i} (d : IncidentSlots i) : (m.lay R h d).leftEmbedding = (m.split d).l :=
  (R.emptyBoundaryOps.binary_supported ..).1

lemma right {i} (d : IncidentSlots i) : (m.lay R h d).rightEmbedding = (m.split d).r :=
  (R.emptyBoundaryOps.binary_supported ..).2.1

lemma perfectHull {i} (d : IncidentSlots i) : (m.lay R h d).Supported :=
  (R.emptyBoundaryOps.binary_supported ..).2.2

abbrev slotOperations : SlotOperations (geometricCategories R M P h) where
  tensor := ⟨_, R.binaryOp (AnnularWords.stackingOperation b M.torus h)⟩
  leg d := ⟨_, R.binaryOp (m.lay R h d)⟩
  turn l := ⟨_, R.unaryPlacementAction h _ _ (m.turn l)⟩

abbrev unaryPlacementAction {i} (d : IncidentSlots i) :
    (geometricCategories R M P h).slots ⥤ₕ (geometricCategories R M P h).vertices i :=
  ⟨_, R.unaryPlacementAction h _ _ (m.split d).r⟩

end PlacementData

structure GeometricActions (H : Morita.PerfectHulls) (R : PhasedCategories) (b : CylinderOps)
    (m : PlacementData M P) (h : PhaseMode) where
  markedActions : MarkedActions (m.slotOperations R b h)
  actionLocalization : ActionLocalization H markedActions.pack
  legAtVacuumIso {i} (d : IncidentSlots i) :
    CohomologyNatIso (((m.slotOperations R b h).leg d).right ((geometricCategories R M P h).vertexVacuum i)) (m.unaryPlacementAction R h d)

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {m : PlacementData M P}

namespace GeometricActions
variable {h} (a : GeometricActions H R b m h)

abbrev raw := a.markedActions.pack

/-- Vertex insertion at vacuum is exactly post. -/
lemma centralAction_at_vertexVacuum {i} (d : IncidentSlots i) (z : a.raw.gradedTensor.UnitEnd) :
    ((a.raw.action d).centralAction z).cls (a.raw.vertexVacuum i) =
      (R.post h _ _ (m.split d).r).mapCohomology (i := ()) (i' := ()) z.cls := by
  have u : Morita.IsConjugate (A := (a.raw.vertices i).underlying) (x := a.raw.vertexVacuum i)
      ((R.post h _ _ (m.split d).r).mapCohomology (i := ()) (i' := ()) z.cls)
      ((m.unaryPlacementAction R h d).mapCohomology z.cls) := by
    unfold PhasedCategories.post
    exact Morita.QuasiFunctor.toEnd_analog ..
  exact (((u.trans ((a.legAtVacuumIso d).symm.conjugateMaps z.cls)).trans
    ((a.raw.action d).centralAction_eq_up_to_iso z (a.raw.vertexVacuum i)))).eq.symm

lemma eval_X {i} (d : IncidentSlots i) :
    ((a.actionLocalization.vertex i).eval emptyTangle (MvPolynomial.X d)).val =
      (R.post h _ _ (m.split d).r).mapCohomology (i := ()) (i' := ()) a.raw.t.cls := by
  rw [a.actionLocalization.vertex_pre, SlotSystem.vertex_X]
  exact a.centralAction_at_vertexVacuum d _

lemma turnUnitEnd_post (l) (z : a.raw.gradedTensor.UnitEnd) :
    (a.raw.turnUnitEnd l z).cls =
      (R.post h _ _ (m.turn l)).mapCohomology (i := ()) (i' := ()) z.cls := by
  have u : Morita.IsConjugate (A := a.raw.slots.underlying) (x := a.raw.slotUnit)
      ((R.post h _ _ (m.turn l)).mapCohomology (i := ()) (i' := ()) z.cls)
      ((a.raw.turn l).mapCohomology z.cls) := by
    unfold PhasedCategories.post
    exact Morita.QuasiFunctor.toEnd_analog ..
  have v := u.trans (a.raw.turnUnitEnd_match l z)
  rw [← a.raw.gradedTensor.rightActionOfUnitEnd_unit (a.raw.turnUnitEnd l z)] at v ⊢
  exact v.eq.symm

end GeometricActions

/-- Vacuum leg arrows and comparisons needed for `CollarData`. -/
structure VacuumActions (r : GeometricActions H R b m .lifted) where
  leg {i} (d : IncidentSlots i) :
    Morita.AlgebraMorphism (r.actionLocalization.slot.endAlgebra emptyTangle) ((r.actionLocalization.vertex i).endAlgebra emptyTangle)
  localize {i} (d : IncidentSlots i) : Nonempty (((r.actionLocalization.slot.endMap emptyTangle).compose (leg d)).MarkedIso
    ((R.post _ _ _ (m.split d).r).compose ((r.actionLocalization.vertex i).endMap emptyTangle)))

abbrev ForgetPhase (R : PhasedCategories) (M : AnnularWords.Models) (P : SeamDecomposition r) :=
  ActionMap (geometricCategories R M P .lifted) (geometricCategories R M P .bare)

structure PhasedActions (H : Morita.PerfectHulls) (b : CylinderOps)
    (pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd M R) ())
    (m : PlacementData M P) (j : ForgetPhase R M P) where
  side (h) : GeometricActions H R b m h
  localizationMap : LocalizationMap (side .lifted).actionLocalization (side .bare).actionLocalization j
  legs : VacuumActions (side .lifted)
  mark_agrees : (side .lifted).raw.t.cls = pin.val

namespace PhasedActions
variable {j : ForgetPhase R M P} {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd M R) ()}
variable (s : PhasedActions H b pin m j)

abbrev lit := s.side .lifted

abbrev bare := s.side .bare

open MvPolynomial (X)

private lemma marked_action_eq :
    (s.lit.actionLocalization.slot.eval emptyTangle (X ())).val = pin.val := by
  rw [s.lit.actionLocalization.slot_pre, SlotSystem.slot_X]
  exact (congrArg Morita.DegreeZeroEnd.cls (s.lit.raw.gradedTensor.rightActionOfUnitEnd_unit
        _)).trans s.mark_agrees

abbrev slotLocalization : AnnularAction H b pin where
  slot := s.lit.actionLocalization.slot
  pinned := marked_action_eq s
  stack := s.lit.actionLocalization.stack
  map := m.turn
  chart := m.chart
  through := s.lit.actionLocalization.turn

abbrev vertex (i) : Vertex s.slotLocalization P i where
  vertex := s.lit.actionLocalization.vertex i
  lay := m.lay R .lifted
  rawEvaluation := m.perfectHull R .lifted
  chart d z w := by rw [m.right]; exact m.edge d z w
  degreeShift d := by rw [m.right,← s.mark_agrees]; exact s.lit.eval_X d
  collar := s.lit.actionLocalization.leg
  leg := s.legs.leg
  compatible d := by rw [m.right]; exact s.legs.localize d

abbrev geometricLocalization : CollarData H b pin P :=
  ⟨s.slotLocalization, s.vertex⟩

end PhasedActions
end Geometry.ExoticSphere.SlotActions

namespace Geometry.ExoticSphere.AnnularWords
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {R : PhasedCategories}
  {b : CylinderOps}
variable {c : WordRealization h Y} {f : TensorIso R b c}

abbrev stacking (R : PhasedCategories) (b : CylinderOps) (h : PhaseMode)
    (Y : Manifold.Collars.OrientedManifold 2) :
    Bifunctor (SurfaceCategory R h Y) (SurfaceCategory R h Y) (SurfaceCategory R h Y) :=
  ⟨_, R.binaryOp (stackingOperation b Y h)⟩

lemma TensorIso.tensor_conjugate (f : TensorIso R b c)
    {x y : Word h} (u : c.hom R x x) (v : c.hom R y y) :
    Morita.IsConjugate ((stacking R b h Y).mapCohomology₂ u v) (f.tensorHom u v) :=
  ⟨_, Morita.CohomologyIso.transportHom_square (f.app x y) (f.app x y) _⟩

namespace MatrixModel
variable (C : MatrixModel f)

def Scalar (x : Word h) (u : c.hom R x x) (s : ℂ) :=
  C.map u = s • 1

lemma scalar_one (x) : C.Scalar x ((SurfaceCategory R h Y).one _) 1 := by
  rw [Scalar, C.one, one_smul]

lemma scalar_of_conjugate {x y} {u : c.hom R x x} {v : c.hom R y y} {s}
    (a : C.Scalar x u s) (p : Morita.IsConjugate u v) : C.Scalar y v s := by
  obtain ⟨i, e⟩ := p
  change C.map u = s • 1 at a
  have hv : v = i.val ⋄ u ⋄ i.inv := by
    rw [← Morita.cohomComp_assoc, e, Morita.cohomComp_assoc, i.inverse_laws.1, Morita.cohomComp_id]
  rw [Scalar, hv, C.mul, C.mul, a, Matrix.smul_mul, Matrix.one_mul,
     Matrix.mul_smul, ← C.mul, i.inverse_laws.1, C.one]

lemma scalar_tensor {x y} {u : c.hom R x x} {v : c.hom R y y} {s t}
    (a : C.Scalar x u s) (b' : C.Scalar y v t) :
    C.Scalar (x.append y) (f.tensorHom u v) (s*t) := by
  unfold Scalar at *
  have app (i : (x.append y).cols) : ∃ j : x.cols, ∃ k : y.cols, Fin.append j k = i :=
    ⟨_, _, Fin.append_castAdd_natAdd (f := i)⟩
  ext I J
  rw [Matrix.smul_apply, Matrix.one_apply]
  obtain ⟨i, k, rfl⟩ := app I
  obtain ⟨j, l, rfl⟩ := app J
  have inj : Fin.append i k = Fin.append j l ↔ i = j ∧ k = l := by
    constructor
    · intro e
      constructor
      · funext a
        simpa using congrFun e (a.castAdd y.n)
      · funext a
        simpa using congrFun e (a.natAdd x.n)
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [C.map_tensor, a, b', Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.one_apply]
  have inj' : @Eq (x.append y).cols (Fin.append i k) (Fin.append j l) ↔ _ := inj
  simp only [inj']
  by_cases h : i = j <;> by_cases g : k = l <;> simp [h, g]

def readVacuum (u : c.hom R .nil .nil) : ℂ :=
  C.map u Fin.elim0 Fin.elim0

lemma scalar_vacuum (u : c.hom R .nil .nil) : C.Scalar .nil u (C.readVacuum u) := by
  unfold Scalar
  have ee (i : (Word.nil (h := h)).cols) : i = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  ext i j
  rw [show j = i from (ee j).trans (ee i).symm, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, ee i]
  rfl

lemma scalar_injectR (ρ : CohomologyNatIso ((stacking R b h Y).left emptyTangle)
      (SurfaceCategory R h Y).identity)
    (x) (z : Morita.DegreeZeroEnd (SurfaceCategory R h Y).underlying emptyTangle) :
    C.Scalar x (((stacking R b h Y).injectR ρ z).cls (c.obj x)) (C.readVacuum z.cls) := by
  have g := C.scalar_tensor (C.scalar_one x) (C.scalar_vacuum z.cls)
  rw [one_mul] at g
  apply C.scalar_of_conjugate g
  refine (f.tensor_conjugate (y := .nil) _ _).symm.trans ?_
  erw [← QuasiFunctor.right_h]
  exact ⟨_, (stacking R b h Y).injectR_square ρ z _⟩

lemma scalar_injectL (l : CohomologyNatIso ((stacking R b h Y).right emptyTangle)
      (SurfaceCategory R h Y).identity)
    (x) (z : Morita.DegreeZeroEnd (SurfaceCategory R h Y).underlying emptyTangle) :
    C.Scalar x (((stacking R b h Y).injectL l z).cls (c.obj x)) (C.readVacuum z.cls) := by
  have g := C.scalar_tensor (C.scalar_vacuum z.cls) (C.scalar_one x)
  rw [mul_one] at g
  apply C.scalar_of_conjugate g
  refine (f.tensor_conjugate (x := .nil) _ _).symm.trans ?_
  erw [← QuasiFunctor.left_h]
  exact ⟨_, (stacking R b h Y).injectL_square l z _⟩

end MatrixModel
end Geometry.ExoticSphere.AnnularWords

namespace Geometry.ExoticSphere.SlotActions
open AnnularWords
variable {r : HeightSplitting} {M : Models} {P : SeamDecomposition r}
variable {R : PhasedCategories} {b : CylinderOps} {m : PlacementData M P} {h : PhaseMode}

namespace UnitAssociators
variable (a : UnitAssociators (m.slotOperations R b h))

lemma scalar_insR {c : WordRealization h M.torus} {f : TensorIso R b c}
    (C : MatrixModel f) (z : a.gradedTensor.UnitEnd) (x) :
    C.Scalar x ((a.gradedTensor.rightActionOfUnitEnd z).cls (c.obj x)) (C.readVacuum z.cls) :=
  C.scalar_injectR a.unitR x z

lemma scalar_insL {c : WordRealization h M.torus} {f : TensorIso R b c}
    (C : MatrixModel f) (z : a.gradedTensor.UnitEnd) (x) :
    C.Scalar x ((a.gradedTensor.leftActionOfUnitEnd z).cls (c.obj x)) (C.readVacuum z.cls) :=
  C.scalar_injectL a.unitL x z

lemma slide {D : AnnularModelAt R b M h} {Z : AnnulusInTorus M} (Q : TorusModelAt D Z)
    (z : a.gradedTensor.UnitEnd) (x) :
    a.gradedTensor.BalancedAt z ((onTorus Z R D.words).obj x) := by
  let u := a.gradedTensor.leftActionOfUnitEnd z
  let v := a.gradedTensor.rightActionOfUnitEnd z
  let y := (onTorus Z R D.words).obj x
  apply Morita.DegreeZeroEnd.unique
  apply sub_eq_zero.mp
  refine Q.faithful (x := x) (y := x) (u.cls y - v.cls y) ((u.gr y).sub (v.gr y)) ?_
  intro g
  rw [map_sub, sub_eq_zero]
  exact (show (Q.read g).map _ = _ from a.scalar_insL (Q.read g) z x).trans
    (Eq.symm (a.scalar_insR (Q.read g) z x))

end UnitAssociators

end Geometry.ExoticSphere.SlotActions

end

end OAI

/-! Leg arrows by fraction extension. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

namespace SlotActions
open Skein.EnhancedSewing Decomposition Charge.Collar

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : AnnularWords.Models}
variable {m : PlacementData M P} {b : CylinderOps}
  {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {h : PhaseMode}

namespace GeometricActions
variable (a : GeometricActions H R b m h)

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology

open MvPolynomial (X rename)

variable {i : Incidence.Seam} (d : IncidentSlots i)

lemma slot_t :
    (a.actionLocalization.slot.endEval emptyTangle (X ())).val = a.raw.t.cls := by
  change (a.actionLocalization.slot.eval emptyTangle (X ())).val = _
  rw [a.actionLocalization.slot_pre, SlotSystem.slot_X]
  exact congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls
    (a.raw.gradedTensor.rightActionOfUnitEnd_unit a.raw.t)

attribute [local irreducible] PhasedCategories.post
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose

lemma post_perfectHull (p) :
    (R.post h _ _ (m.split d).r).onEnd () (a.actionLocalization.slot.endEval emptyTangle p) =
      (a.actionLocalization.vertex i).endEval emptyTangle (rename (fun _ => d) p) := by
  refine DFunLike.congr_fun
    (show ((R.post h _ _ (m.split d).r).onEnd ()).comp (a.actionLocalization.slot.endEval emptyTangle) =
      ((a.actionLocalization.vertex i).endEval emptyTangle).comp (rename (fun _ => d)) from ?_) p
  refine MvPolynomial.algHom_ext ?_
  rintro ⟨⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X]
  change ((R.post h _ _ (m.split d).r).mapCohomology (i := ()) (i' := ())
      (a.actionLocalization.slot.endEval emptyTangle (X ())).val) = _
  rw [a.slot_t]
  exact (a.eval_X d).symm

abbrev legVia :=
  (R.post h _ _ (m.split d).r).compose ((a.actionLocalization.vertex i).endMap emptyTangle)

lemma legVia_perfectHull (p) :
    (a.legVia d).onEnd () (a.actionLocalization.slot.endEval emptyTangle p) =
      (a.actionLocalization.vertex i).localizedEndEval emptyTangle (rename (fun _ => d) p) := by
  refine Eq.trans ?_ (congrArg (((a.actionLocalization.vertex i).endMap emptyTangle).onEnd ())
      (a.post_perfectHull d p))
  exact CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose_h (R.post h _ _ (m.split d).r)
    ((a.actionLocalization.vertex i).endMap emptyTangle)
    (i := ()) (i' := ()) (a.actionLocalization.slot.endEval emptyTangle p).val

def legExt (c : CategoryTheory.BigradedDG.Morita.FractionCalculus) (d : IncidentSlots i) :
    CategoryTheory.BigradedDG.Morita.LocalizationLift (a.actionLocalization.slot.endMap emptyTangle)
      (a.legVia d) :=
  c.extendAlong (a.actionLocalization.slot.endMap_isLocalization emptyTangle) _ (by
    rintro s ⟨p, n, e⟩ ⟨⟩
    change a.actionLocalization.slot.endEval emptyTangle p = s () at e
    rw [← e, legVia_perfectHull]
    exact CategoryTheory.BigradedDG.Morita.PolynomialLocalization.eval_localizedEndEval _ _ (legGood_slot d n))

def ports (a : GeometricActions H R b m .lifted)
    (c : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    VacuumActions a where
  leg d := (a.legExt c d).lift
  localize d := ⟨(a.legExt c d).commutes⟩

end GeometricActions
end SlotActions

end

end OAI.Geometry.ExoticSphere

/-! ## Translation automorphisms, through localization -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Charge.Collar Incidence Manifold.TorusGluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

structure TranslationAction (p : SlotSystem) where
  slot (v : TorusLabel) : p.slots.Center
  vertex (i) : (p.vertices i).Center
  zero : slot 0 = 1
  add (v w) : slot (v+w) = slot v * slot w
  vertex_unit (i) : IsUnit (vertex i)
  slot_vac (v) : (slot v).cls p.slotUnit = p.slots.one _
  vertex_vac (i) : (vertex i).cls (p.vertexVacuum i) = (p.vertices i).one _
  stack (v x y) :
    (slot v).cls (p.tensor.obj₂ x y) = p.tensor.mapCohomology₂ ((slot v).cls x) ((slot v).cls y)
  leg {i} (d : IncidentSlots i) (x y) :
    (vertex i).cls ((p.leg d).obj₂ x y) =
      (p.leg d).mapCohomology₂ ((vertex i).cls x) ((slot Skein.TorusSlopes.firstSlope).cls y)
  turn (l v x) :
    (slot (transform l v)).cls ((p.turn l).obj x) = (p.turn l).mapCohomology ((slot v).cls x)

end SlotActions

end

end OAI.Geometry.ExoticSphere

/-! ## Bare slot readings -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Skein.EnhancedSewing Charge.Collar Incidence Manifold.TorusGluing Manifold.Gluing
open AnnularWords

set_option genInjectivity false

variable {r : HeightSplitting} {M : Models} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {m : PlacementData M P}
variable {D : AnnularModelAt R b M .bare} {Z : AnnulusInTorus M}

structure TranslationCalibration (a : GeometricActions H R b m .bare) (Q : TorusModelAt D Z)
    (J : TranslationAction a.raw) :
    Prop where
  longitudinal (s) :
    (J.slot Skein.TorusSlopes.firstSlope).cls ((onTorus Z R D.words).obj (.letter s)) = a.raw.slots.one _
  transverse (s g) :
    (Q.read g).map (x := .letter s) (y := .letter s)
      ((J.slot (-Skein.TorusSlopes.secondSlope)).cls ((onTorus Z R D.words).obj (.letter s))) = act (.letter s) g
  scalar_eval (g) : (Q.read g).Scalar .nil a.raw.t.cls (traceProduct g)
  sheet_forward : ∃ z : a.raw.gradedTensor.UnitEnd, ∀ g, (Q.read g).Scalar .nil z.cls g.val.trace
  sheet :
    ∃ z : a.raw.gradedTensor.UnitEnd, (∀ g, (Q.read g).Scalar .nil z.cls g.inv.trace) ∧
      (∀ t : TorusMatrix, t.det = 1 → a.raw.turnUnitEnd t z = z)

lemma qt_onto (y : ℂ) : ∃ g : GL₂, traceProduct g = y := by
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by decide)
  let A : Mat2 := !![0, -1; 1, x]
  let B : Mat2 := !![x, 1; -1, 0]
  have h : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨A, B, h, mul_eq_one_comm.mp h⟩, ?_⟩
  change A.trace * B.trace = _
  simp [A, B, Matrix.trace_fin_two, sq]

section
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {c : WordRealization h Y}
  {f : TensorIso R b c} (C : MatrixModel f)

lemma via_readVac {u : c.hom R .nil .nil} {s}
    (h : C.Scalar .nil u s) : C.readVacuum u = s := by
  rw [MatrixModel.readVacuum, show C.map u = _ from h,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- Scalar reading at vacuum. -/
def evaluateVacuum :
    Morita.DegreeZeroEnd (SurfaceCategory R h Y).underlying emptyTangle →ₐ[ℂ] ℂ where
  toFun z := C.readVacuum z.cls
  map_zero' := via_readVac _ (by unfold MatrixModel.Scalar; change C.map 0 = _; rw [map_zero, zero_smul])
  map_one' := via_readVac _ (C.scalar_one _)
  map_add' z w := by
    unfold MatrixModel.readVacuum
    change C.map (x := .nil) (y := .nil) (z.cls+w.cls) _ _ = _
    rw [map_add]
    rfl
  map_mul' z w := by
    apply via_readVac
    change C.map (x := .nil) (y := .nil) (z.cls ⋄ w.cls) = _
    have u := C.scalar_vacuum z.cls
    have v := C.scalar_vacuum w.cls
    unfold MatrixModel.Scalar at u v
    erw [C.mul (y := .nil)]
    rw [u, v, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  commutes' z := by
    apply via_readVac
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_self, RingHom.id_apply]
    unfold MatrixModel.Scalar
    change C.map (x := .nil) (y := .nil) (z • (SurfaceCategory R h Y).one _) = _
    rw [map_smul, C.one]

end

variable {h : PhaseMode} {D' : AnnularModelAt R b M h}
    (a : GeometricActions H R b m h) (Q : TorusModelAt D' Z)

def GeometricActions.evaluateAtHolonomy (g : GL₂) : a.raw.gradedTensor.UnitEnd →ₐ[ℂ] ℂ :=
  evaluateVacuum (Q.read g)

lemma GeometricActions.evaluateAtHolonomy_ext {z w} (h : ∀ g, a.evaluateAtHolonomy Q g z =
      a.evaluateAtHolonomy Q g w) :
    z = w := by
  apply Morita.DegreeZeroEnd.unique
  apply sub_eq_zero.mp
  refine Q.faithful (x := .nil) (y := .nil) _ (z.gr.sub w.gr) ?_
  intro g
  have u := (Q.read g).scalar_vacuum z.cls
  have v := (Q.read g).scalar_vacuum w.cls
  unfold MatrixModel.Scalar at u v
  rw [map_sub, u, v, show (Q.read g).readVacuum z.cls = (Q.read g).readVacuum w.cls from h g,
      sub_self]

lemma GeometricActions.coeff_faithful (cost : ∀ g, (Q.read g).Scalar .nil a.raw.t.cls
      (traceProduct g)) :
    Function.Injective a.raw.coeff := by
  intro p q hpq
  refine MvPolynomial.funext (fun x => ?_)
  obtain ⟨g, hg⟩ := qt_onto (x ())
  have e : (a.evaluateAtHolonomy Q g).comp a.raw.coeff = MvPolynomial.aeval x := by
    refine MvPolynomial.algHom_ext ?_
    rintro ⟨⟩
    rw [AlgHom.comp_apply, a.raw.coeff_X, MvPolynomial.aeval_X, ← hg]
    exact via_readVac _ (cost g)
  rw [← MvPolynomial.aeval_eq_eval, ← e,
    AlgHom.comp_apply, AlgHom.comp_apply, hpq]

lemma LocalizedActions.localized_unit_ne_zero {p : SlotSystem} (d : LocalizedActions H p)
    (inj : Function.Injective p.coeff) :
    d.localized.slots.one d.localized.slotUnit ≠ 0 := by
  intro h
  obtain ⟨_, ⟨f, n, rfl⟩, hf⟩ :=
    (d.slot.isLocalization.post _ _).kernel_torsion (p.slots.one p.slotUnit)
    ((d.localize.slots.h_one p.slotUnit).trans h)
  dsimp only at hf
  rw [d.slot_pre, Morita.cohomComp_id] at hf
  refine n (inj ?_)
  rw [map_zero]
  change (p.slot f).at p.slotUnit = 0
  apply Morita.DegreeZeroEnd.unique
  exact hf

lemma GeometricActions.localized_unit_ne_zero (cost : ∀ g, (Q.read g).Scalar .nil a.raw.t.cls
      (traceProduct g)) :
    a.actionLocalization.localized.slots.one a.actionLocalization.localized.slotUnit ≠ 0 :=
  LocalizedActions.localized_unit_ne_zero (p := a.raw) a.actionLocalization.toLocalizedActions
    (a.coeff_faithful Q cost)

lemma GeometricActions.localizedHull_unit_ne_zero (cost : ∀ g, (Q.read g).Scalar .nil a.raw.t.cls
      (traceProduct g)) :
    a.actionLocalization.localizedHull.slots.one a.actionLocalization.localizedHull.slotUnit ≠
      0 := by
  intro h
  apply a.localized_unit_ne_zero Q cost
  apply (a.actionLocalization.includeHull_ff _ _).injective
  rw [Morita.QuasiFunctor.mapCohomology_one, map_zero]
  exact h

end SlotActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Charge.Collar Decomposition Skein.EnhancedSewing

attribute [local irreducible] Cochain.coh

namespace Localizations
variable {p : SlotSystem} (t : Localizations p)

lemma slot_centralDegreeZero (x f) :
    Morita.TensorFractions.CentralDegreeZero (t.slot.endEval x f) where
  degree := t.slot.degree f x
  comm y := t.slot_center f (x := x) (y := x) y.val

end Localizations

variable {r : HeightSplitting} {M : AnnularWords.Models} {P : SeamDecomposition r}
  {R : PhasedCategories}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {pin : Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd M R) ()}
    {m : PlacementData M P} {j : ForgetPhase R M P}

lemma PhasedActions.slot_centralDegreeZero (s : PhasedActions H b pin m j)
    (p : Morita.PolynomialRing Unit) :
    Morita.TensorFractions.CentralDegreeZero (s.geometricLocalization.annular.slot.endEval
        emptyTangle p) :=
  Localizations.slot_centralDegreeZero s.lit.actionLocalization.toLocalizations s.lit.raw.slotUnit p

end SlotActions

end

end OAI.Geometry.ExoticSphere
