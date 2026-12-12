import OAI.Geometry.Skein.PhasedRelations
import OAI.Geometry.Skein.Retiming.Cylinder
import OAI.Geometry.Skein.SeparatingCut.Excision

/-!
A chain realization assigns cycles to cylinders and caps and primitives to their relations. The
gluing laws are specified up to coboundaries.
-/

/-! ## Closed descents on actual input with no height index hypotheses -/

namespace OAI.Geometry.Skein.Retiming.Fixed

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut OAI.Algebra.BigradedComplex SeparatingCut.Phases
variable {S : Ambient} (C : GradingRule S)

abbrev lowerHeight (J : Band) : Height := ⟨J.lo, J.left⟩

abbrev upperHeight (J : Band) : Height := ⟨J.hi, J.right⟩

def upperVacuumRep (S : Ambient) (t : Height) :
    PhasedFilling ((PhasedLink.empty S).color t) (PhasedBoundary.high S) :=
  vacuum rfl rfl ((PhasedLink.empty S).cut t).lt_hi

def lowerVacuumRep (S : Ambient) (t : Height) :
    PhasedFilling (PhasedBoundary.low S) ((PhasedLink.empty S).color t) :=
  vacuum rfl rfl ((PhasedLink.empty S).cut t).lo_lt

lemma change_upperVacuumRep (t v : Height) :
    PhasedLink.equivalent_upper.change (upperVacuumRep S t).cls =
    (upperVacuumRep S v).cls := by
  obtain ⟨f, j, k⟩ := PhasedLink.equivalent_upper (t := t) (u := v) (D := PhasedLink.empty S)
  erw [EquivalentCuts.change_eq_adjust _ j k, RetimesCut.adjust_cls];
  apply PhasedFilling.cls_reparam
  · refine RelativeFilling.Reparam.of_agree rfl (fun x hx => ?_)
    rw [RetimesCut.retimeFilling_frame]; exact ContinuousLinearMap.zero_comp _
  exact fun _ _ => rfl

lemma change_lowerVacuumRep (t v : Height) :
    PhasedLink.equivalent_lower.change (lowerVacuumRep S t).cls =
    (lowerVacuumRep S v).cls := by
  obtain ⟨f, j, k⟩ := PhasedLink.equivalent_lower (t := t) (u := v) (D := PhasedLink.empty S)
  erw [EquivalentCuts.change_eq_adjust _ j k, RetimesCut.adjust_cls]; apply PhasedFilling.cls_reparam
  · refine RelativeFilling.Reparam.of_agree rfl (fun x hx => ?_)
    rw [RetimesCut.retimeFilling_frame]; exact ContinuousLinearMap.zero_comp _
  exact fun _ _ => rfl

lemma ambient_logs (h : HasExteriorLogs S) : HasCircleLogs (univ : Set S.X) := by
  have s := h (record (emptyFilling S))
  erw [emptyFilling_eq, RelativeFilling.puncturedSlab, exterior, vacuum_slots] at s; simpa using s

end

end OAI.Geometry.Skein.Retiming.Fixed

/-! A strict construction. -/

namespace OAI.Geometry.Skein.RelativeFilling.Presentation

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open OAI.Algebra.BigradedComplex Skein SeparatingCut
open Retiming
noncomputable section

variable {S : Ambient}

abbrev Cylinder (a b : PhasedLink S) (i j : Height) := PhasedFilling (a.color i) (b.color j)

abbrev UpperCap (a : PhasedLink S) (i : Height) := PhasedFilling (a.color i) (PhasedBoundary.high S)

abbrev LowerCap (a : PhasedLink S) (i : Height) := PhasedFilling (PhasedBoundary.low S) (a.color i)

end

end OAI.Geometry.Skein.RelativeFilling.Presentation

/-! Sufficient even for mapping into a non-formal dg system. -/

namespace OAI.Geometry.Skein.RelativeFilling.Presentation

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open OAI.Algebra.BigradedComplex Skein SeparatingCut OAI.CategoryTheory.BigradedDG
open Retiming
noncomputable section

open FreeModule
variable {S : Ambient} (Q : GradingRule S) (M : BarData)

-- Expose true bidegrees in the signature.

structure Cycle (X : Cochain) (i : Degree) where
  x : X
  homogeneous : x ∈ X.G i
  closed : X.d x = 0

/-- A comparison homotopy, between two bidegree-i terms with difference `y`. -/
structure Primitive (X : Cochain) (i : Degree) (y : X) where
  x : X
  homogeneous : x ∈ X.G (i-step)
  differential_eq : X.d x = y

structure ChainRealization where
  obj : PhasedLink S → M.Obj
  units : M.D.Units
  right_unital : M.R.Unital units
  left_unital : M.L.Unital units
  cylinderCycle {a b i j} (P : Cylinder a b i j) : Cycle (M.D.homComplex (obj a) (obj b)) (Q.deg P.rep)
  upperCycle {a i} (P : UpperCap a i) : Cycle (M.R.C (obj a)) (Q.deg P.rep)
  lowerCycle {a i} (P : LowerCap a i) : Cycle (M.L.C (obj a)) (Q.deg P.rep)
  cylinderPrimitive (a b : PhasedLink S) (i j) (h : GeneratingRelation (a.color i) (b.color j)) :
    Primitive (M.D.homComplex (obj a) (obj b)) (h.degree Q)
      (linearCombination (fun x : Cylinder a b i j => (cylinderCycle x).x) h.difference)
  upperPrimitive (a : PhasedLink S) i (h : GeneratingRelation (a.color i) (PhasedBoundary.high S)) :
    Primitive (M.R.C (obj a)) (h.degree Q) (linearCombination (fun x : UpperCap a i => (upperCycle x).x) h.difference)
  lowerPrimitive (a : PhasedLink S) i (h : GeneratingRelation (PhasedBoundary.low S) (a.color i)) :
    Primitive (M.L.C (obj a)) (h.degree Q) (linearCombination (fun x : LowerCap a i => (lowerCycle x).x) h.difference)
  compositionPrimitive {a b d i j p} (y : Cylinder b d j p) (x : Cylinder a b i j) :
    Primitive (M.D.homComplex (obj a) (obj d)) (Q.deg y.rep+Q.deg x.rep)
      ((cylinderCycle (y.glue x)).x - (M.D.comp _ _ _).e (cylinderCycle y).x (cylinderCycle x).x)
  upperActionPrimitive {a b i j} (y : UpperCap b j) (x : Cylinder a b i j) :
    Primitive (M.R.C (obj a)) (Q.deg y.rep+Q.deg x.rep)
      ((upperCycle (y.glue x)).x - (M.R.act _ _).e (upperCycle y).x (cylinderCycle x).x)
  lowerActionPrimitive {a b i j} (y : Cylinder a b i j) (x : LowerCap a i) :
    Primitive (M.L.C (obj b)) (Q.deg y.rep+Q.deg x.rep)
      ((lowerCycle (y.glue x)).x - (M.L.act _ _).e (cylinderCycle y).x (lowerCycle x).x)
  unitPrimitive (a : PhasedLink S) {i j : Height} (h : i < j) :
    Primitive (M.D.homComplex (obj a) (obj a)) 0 ((cylinderCycle (a.identityRep h)).x-units.u _)

end

end OAI.Geometry.Skein.RelativeFilling.Presentation

namespace OAI.Geometry.Skein.RelativeFilling.Presentation

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG SeparatingCut
open Retiming

namespace Cycle
open FreeModule
variable {X : Cochain} {A : Type} {w : A → Degree}

def toCycle {i} (z : Cycle X i) : X.cycles := ⟨z.x, z.closed⟩

def classOf {i} (z : Cycle X i) : X.coh := X.onto z.toCycle

lemma classOf_eq {i} (z : Cycle X i) : z.classOf = X.cl z.x z.closed := rfl

variable (g : ∀ j, Cycle X (w j))

lemma linearCombination_val (x : FreeModule A) :
    linearCombination (fun j => (g j).x) x = (linearCombination (fun j => (g j).toCycle)
        x).val := by
  induction x using FreeModule.induction <;> simp [*, toCycle]

lemma linearCombination_classOf (x : FreeModule A) :
    linearCombination (fun j => (g j).classOf) x = X.onto (linearCombination
        (fun j => (g j).toCycle) x) := by
  induction x using FreeModule.induction <;> simp [*]
  rfl

lemma classOf_eq_zero_of_primitive (x : FreeModule A) {i}
    (t : Primitive X i (linearCombination (fun j => (g j).x) x)) :
    linearCombination (fun j => (g j).classOf) x = 0 := by
  rw [linearCombination_classOf]
  exact X.cl_eq0 (x := (linearCombination (fun j => (g j).toCycle) x).val)
    (linearCombination (fun j => (g j).toCycle) x).prop |>.2
    ⟨t.x, t.differential_eq.trans (linearCombination_val g x)⟩

end Cycle

namespace ChainRealization
variable {S : Ambient} {Q : GradingRule S} {M : BarData} (d : ChainRealization Q M)
variable {a b e : PhasedLink S} {i j x : Height}

/-! The actual local linear maps on all generator degrees. -/

def upper : Retiming.UpperModule a i →ₗ[ℂ] (M.R.C (d.obj a)).coh :=
  PhasedModule.lift (GeneratingRelation.respects_of_vanishes (fun z :
        UpperCap a i => (d.upperCycle z).classOf) (fun p =>
    Cycle.classOf_eq_zero_of_primitive _ _ (d.upperPrimitive a i p)))

def lower : Retiming.LowerModule a i →ₗ[ℂ] (M.L.C (d.obj a)).coh :=
  PhasedModule.lift (GeneratingRelation.respects_of_vanishes (fun k :
        LowerCap a i => (d.lowerCycle k).classOf) (fun p =>
    Cycle.classOf_eq_zero_of_primitive _ _ (d.lowerPrimitive a i p)))

def band : CylinderModule a b i j →ₗ[ℂ] (M.D.homComplex (d.obj a) (d.obj b)).coh :=
  PhasedModule.lift (GeneratingRelation.respects_of_vanishes (fun c :
        Presentation.Cylinder a b i j => (d.cylinderCycle c).classOf) (fun p =>
    Cycle.classOf_eq_zero_of_primitive _ _ (d.cylinderPrimitive a b i j p)))

@[simp] lemma upper_cls (z : UpperCap a i) : d.upper z.cls = (d.upperCycle z).classOf := by
  rw [upper, PhasedModule.lift_cls]

@[simp] lemma lower_cls (k : LowerCap a i) : d.lower k.cls = (d.lowerCycle k).classOf := by
  rw [lower, PhasedModule.lift_cls]

@[simp] lemma band_cls (c : Presentation.Cylinder a b i j) :
    d.band c.cls = (d.cylinderCycle c).classOf := by
  rw [band, PhasedModule.lift_cls]

theorem upper_glue (z : Retiming.UpperModule b j) (f : CylinderModule a b i j) :
    d.upper (gluePhased z f) = (M.R.act (d.obj a) (d.obj b)).H.e (d.upper z) (d.band f) := by
  induction z using PhasedModule.induction with
  | z => simp
  | smul _ _ h => simp [h]
  | add _ _ h g => simp [h,g]
  | gen z =>
    induction f using PhasedModule.induction with
    | z => simp
    | smul _ _ h => simp [-upper_cls,h]
    | add _ _ h g => simp [-upper_cls,h,g]
    | gen f =>
      rw [gluePhased_cls, d.upper_cls, d.upper_cls, d.band_cls, Cycle.classOf_eq, Cycle.classOf_eq,
          Cycle.classOf_eq, Pairing.H_cl, Cochain.cl_eq]
      exact ⟨(d.upperActionPrimitive z f).x, (d.upperActionPrimitive z f).differential_eq⟩

theorem lower_glue (f : CylinderModule a b i j) (k : Retiming.LowerModule a i) :
    d.lower (gluePhased f k) = (M.L.act (d.obj a) (d.obj b)).H.e (d.band f) (d.lower k) := by
  induction k using PhasedModule.induction with
  | z => simp
  | smul _ _ h => simp [h]
  | add _ _ h g => simp [h,g]
  | gen k =>
    induction f using PhasedModule.induction with
    | z => simp
    | smul _ _ h => simp [-lower_cls,h]
    | add _ _ h g => simp [-lower_cls,h,g]
    | gen f =>
      rw [gluePhased_cls, d.lower_cls, d.lower_cls, d.band_cls, Cycle.classOf_eq, Cycle.classOf_eq,
          Cycle.classOf_eq, Pairing.H_cl, Cochain.cl_eq]
      exact ⟨(d.lowerActionPrimitive f k).x, (d.lowerActionPrimitive f k).differential_eq⟩

theorem band_glue (y : CylinderModule b e j x) (z : CylinderModule a b i j) :
    d.band (gluePhased y z) = (M.D.comp (d.obj a) (d.obj b) (d.obj e)).H.e (d.band y)
      (d.band z) := by
  induction y using PhasedModule.induction with
  | z => simp
  | smul _ _ h => simp [h]
  | add _ _ h g => simp [h,g]
  | gen y =>
    induction z using PhasedModule.induction with
    | z => simp
    | smul _ _ h => simp [-band_cls,h]
    | add _ _ h g => simp [-band_cls,h,g]
    | gen z =>
      rw [gluePhased_cls, d.band_cls, d.band_cls, d.band_cls, Cycle.classOf_eq, Cycle.classOf_eq,
          Cycle.classOf_eq, Pairing.H_cl, Cochain.cl_eq]
      exact ⟨(d.compositionPrimitive y z).x, (d.compositionPrimitive y z).differential_eq⟩

def idClass (a : PhasedLink S) : (M.D.homComplex (d.obj a) (d.obj a)).coh :=
  (M.D.homComplex _ _).cl (d.units.u _) (d.units.d _)

theorem band_identity (lt : i < j) : d.band (a.identityRep lt).cls = d.idClass a := by
  rw [d.band_cls, idClass, Cycle.classOf_eq, Cochain.cl_eq]
  exact ⟨(d.unitPrimitive a lt).x, (d.unitPrimitive a lt).differential_eq⟩

open _root_.OAI.Geometry.Skein.Retiming.Fixed (time boundaryLink)

def enhancement : BarComparison S M where
  objectOfPhase α := d.obj (boundaryLink α)
  mapUpper α := d.upper (a := boundaryLink α) (i := time α)
  mapLower α := d.lower (a := boundaryLink α) (i := time α)
  mapCylinder α β := d.band (a := boundaryLink α) (b := boundaryLink β) (i := time α) (j := time β)
  right_natural α β p q := d.upper_glue (a := boundaryLink α) (b := boundaryLink β) (i := time α) (j := time β) p q
  left_natural α β p q := d.lower_glue (a := boundaryLink α) (b := boundaryLink β) (i := time α) (j := time β) p q

variable (J : Band) (s : PhasedFilling (J.α S) (J.β S))

def cylinderClass : d.enhancement.EndCohomology J := d.enhancement.cylinderClass J s

theorem across_identity :
    d.enhancement.cylinderClass J (J.betweenVacuum S) = d.idClass (PhasedLink.empty S) := by
  let x := Fixed.lowerHeight J
  let y := Fixed.upperHeight J
  have p : x < y := J.lt
  let g := d.band_identity (a := PhasedLink.empty S) p
  rw [PhasedLink.identityRep_empty p] at g
  exact g

lemma comp_idClass (p : (M.D.homComplex (d.obj a) (d.obj b)).coh) :
    (M.D.comp (d.obj a) (d.obj a) (d.obj b)).H.e p (d.idClass a) = p := by
  obtain ⟨z, e, rfl⟩ := (M.D.homComplex (d.obj a) (d.obj b)).surj p
  exact Cochain.cl_congr _ (d.units.before _ _ z)

theorem represents_cylinderClass :
    d.enhancement.FactorsThroughInsertion J (d.cylinderClass J s) s :=

  Eq.symm ((congrArg (fun z => (M.D.comp (d.obj (PhasedLink.empty S)) (d.obj (PhasedLink.empty S))
    (d.obj (PhasedLink.empty S))).H.e (d.cylinderClass J s) z) (d.across_identity J)).trans (d.comp_idClass (d.cylinderClass J s)))

end ChainRealization

end

end OAI.Geometry.Skein.RelativeFilling.Presentation

/-! ## Independent heights using actual collar (not a new `ChainRealization` input) -/

namespace OAI.Geometry.Skein.RelativeFilling.Presentation

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein OAI.CategoryTheory.BigradedDG SeparatingCut Retiming OAI.Algebra.BigradedComplex
noncomputable section

open FreeModule

variable {S : Ambient} {Q : GradingRule S}

namespace ChainRealization

variable {M : BarData} (d : ChainRealization Q M)
variable {a b c : PhasedLink S} {i j k i' j' p q : Height}

private lemma rightAction_id (u : (M.R.C (d.obj a)).coh) :
    (M.R.act (d.obj a) (d.obj a)).H.e u (d.idClass a) = u := by
  obtain ⟨v, _, rfl⟩ := (M.R.C _).surj u; exact Cochain.cl_congr _ (d.right_unital ..)

private lemma leftAction_id (u : (M.L.C (d.obj a)).coh) :
    (M.L.act (d.obj a) (d.obj a)).H.e (d.idClass a) u = u := by
  obtain ⟨v, _, rfl⟩ := (M.L.C _).surj u; exact Cochain.cl_congr _ (d.left_unital ..)

open _root_.OAI.Geometry.Skein.Retiming.PhasedLink hiding retime_lower_glue

private lemma upper_extend (h : i < j) (x : Retiming.UpperModule a j) :
    d.upper ((equivalent_upper (t := j) (u := i)).change x) = d.upper x := by
  rw [← glue_identity_upper h, d.upper_glue, d.band_identity, d.rightAction_id]

theorem upper_reparametrize (x : Retiming.UpperModule a i) (j) :
    d.upper ((equivalent_upper (t := i) (u := j)).change x) = d.upper x := by
  rcases lt_trichotomy j i with h|h|h
  · exact d.upper_extend h x
  · subst h; rw [EquivalentCuts.change_self]
  exact ((d.upper_extend h ((equivalent_upper (u := j)).change x)).symm).trans
    (congrArg d.upper ((equivalent_upper (D := a) (u := j)).left_inv x))

private lemma lower_extend (h : i < j) (x : Retiming.LowerModule a i) :
    d.lower ((equivalent_lower (t := i) (u := j)).change x) = d.lower x := by
  rw [← glue_identity_lower h, d.lower_glue, d.band_identity, d.leftAction_id]

theorem lower_reparametrize (x : Retiming.LowerModule a i) (j) :
    d.lower ((equivalent_lower (t := i) (u := j)).change x) = d.lower x := by
  rcases lt_trichotomy i j with h|h|h
  · exact d.lower_extend h x
  · subst h; rw [EquivalentCuts.change_self]
  exact ((d.lower_extend h ((equivalent_lower (u := j)).change x)).symm).trans
    (congrArg d.lower ((equivalent_lower (D := a) (u := j)).left_inv x))

end ChainRealization

end

end OAI.Geometry.Skein.RelativeFilling.Presentation

namespace OAI.Geometry.Skein.RelativeFilling.Presentation

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph Skein SeparatingCut
  OAI.CategoryTheory.BigradedDG
open Retiming OAI.Algebra.BigradedComplex
noncomputable section

open FreeModule GeneratingRelation
open _root_.OAI.Geometry.Skein.Retiming.Fixed (zero early late one)
open _root_.OAI.Geometry.Skein.Retiming.PhasedLink hiding retime_lower_glue

variable {S : Ambient}

variable {a b a' b' : Boundary S} {g : PhasedBoundary a} {h : PhasedBoundary b}
  {u : PhasedBoundary a'} {v : PhasedBoundary b'}

structure HeightChange (g : PhasedBoundary a) (h : PhasedBoundary b) (u : PhasedBoundary a')
    (v : PhasedBoundary b') where
  reparametrization : SupportedClock
  left : RetimesCut reparametrization g u
  right : RetimesCut reparametrization h v

namespace HeightChange
variable (t : HeightChange g h u v)

def ofCompatible (e : EquivalentCuts g h u v) : HeightChange g h u v :=
  ⟨ e.choose, e.choose_spec.1, e.choose_spec.2 ⟩

end HeightChange

end

end OAI.Geometry.Skein.RelativeFilling.Presentation
