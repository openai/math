import OAI.CategoryTheory.DG.ArrowMonoid
import OAI.CategoryTheory.GroupoidCoefficients.EssentialSurjectivity

/-!
Matrix coefficients of holonomy give chain and cohomology maps compatible with restriction, shifts,
tensor products and change of groupoid.
-/

/-! Entry- and chain-level view. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

namespace MatrixEvaluation

abbrev frameGroupoidSystem (h : PhaseMode) := functionSystem (frame h)

abbrev algebra (h : PhaseMode) (X : PresentedGroupoid) :=
  (frameGroupoidSystem h).ceAlgebra (frameGroupSplitting h) X

abbrev dgCategory (h : PhaseMode) (X : PresentedGroupoid) :=
  (frameGroupoidSystem h).dgCategory (frameGroupSplitting h) X

variable (h : PhaseMode) (X : PresentedGroupoid)

local notation "S" => DilationGroup.algebraGrading (productGroup DilationGroup.unit X.V) True
local notation "T" => underlyingGrading (ParameterSpace.coordinateDGA (X.frameSpace h))
local notation "K" => GroupSplitting.productGroup (frameGroupSplitting h) X.V

def coordinateEquiv : (X.frameSpace h).CoordinateRing ≃ₐ[ℂ] (algebra h X).A :=
  AlgEquiv.ofBijective (GradedTensor.right S T) (GradedTensor.right_bijective _ _
      (DilationGroup.blank_form _ _))

theorem action_coordinateEquiv (g) (v) :
    (algebra h X).ρ g (coordinateEquiv h X v) = coordinateEquiv h X
      ((X.frameSpace h).inducedAction g v) := by
  change (K).coefficientAction (X.frameSpace h).coordinateDGA (X.frameSpace h).inducedAction g
    (GradedTensor.tmul S T 1 v) = _
  rw [SemidirectProduct.coefficientAction_tmul, ReductiveAction.forms_one]
  rfl

variable {X}

/-- Entry evaluation. -/
def evaluateEntry (l : Holonomy X.V) : (algebra h X).A →ₐ[ℂ] ℂ :=
  ((X.frameSpace h).eval (X.edgeValues l)).comp (coordinateEquiv h X).symm.toAlgHom

theorem evaluateEntry_coordinateEquiv (l : Holonomy X.V) (v) :
    evaluateEntry h l (coordinateEquiv h X v) = (X.frameSpace h).eval (X.edgeValues l) v :=
  congrArg ((X.frameSpace h).eval _) ((coordinateEquiv h X).symm_apply_apply v)

theorem evaluateEntry_ext {a b : (algebra h X).A}
    (e : ∀ l : Holonomy X.V, evaluateEntry h l a = evaluateEntry h l b) : a = b := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h X).surjective a
  obtain ⟨w, rfl⟩ := (coordinateEquiv h X).surjective b
  exact congrArg _ ((X.frameSpace h).eval_ext fun x => by
    simpa only [evaluateEntry_coordinateEquiv, X.edgeValues_extendHolonomy] using e (X.extendHolonomy x))

theorem evaluateEntry_reg (a : (algebra h X).A) :
    (fun p => evaluateEntry h (X.extendHolonomy p) a) ∈ (X.frameSpace h).O := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h X).surjective a
  simp only [evaluateEntry_coordinateEquiv, X.edgeValues_extendHolonomy]
  exact IsPolynomial.scalar.mp ((X.frameSpace h).poly_eval v)

theorem evaluateEntry_full {f : Holonomy X.V → ℂ} (hf : (fun p => f (X.extendHolonomy p)) ∈
      (X.frameSpace h).O) :
    ∃ a : (algebra h X).A, ∀ l, evaluateEntry h l a = f l := by
  refine ⟨coordinateEquiv h X ((X.frameSpace h).includeFunctions (fun p => f (X.extendHolonomy p))),
      fun l => ?_⟩
  exact (evaluateEntry_coordinateEquiv ..).trans (((X.frameSpace h).eval_write
        (IsPolynomial.scalar.mpr hf) (X.edgeValues l)).trans
    (congrArg f (X.extendHolonomy_edgeValues l)))

theorem evaluateEntry_act (l : Holonomy X.V) (g a) :
    evaluateEntry h l ((algebra h X).ρ g a) = evaluateEntry h (l.gauge g⁻¹) a := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h X).surjective a
  rw [action_coordinateEquiv, evaluateEntry_coordinateEquiv, evaluateEntry_coordinateEquiv]
  rfl

variable {x y z : LabelledWord h X.V}

abbrev CoefficientMatrix (x y : LabelledWord h X.V) :=
  Matrix y.cols x.cols (algebra h X).A

def evalMatrix (l : Holonomy X.V) : CoefficientMatrix h x y →ₗ[ℂ] RepHom x.w y.w :=
  Entry.map (evaluateEntry h l).toLinearMap

theorem evalMatrix_ext {u v : CoefficientMatrix h x y}
    (e : ∀ l, evalMatrix h l u = evalMatrix h l v) : u = v :=
  Matrix.ext fun i j => evaluateEntry_ext h fun l => congrArg (fun m => m i j) (e l)

theorem gauge_inv (l : Holonomy X.V) (g : X.V → G) :
    (l.gauge g).gauge g⁻¹ = l :=
  Holonomy.ext _ _ fun f => by simp [Holonomy.gauge, mul_assoc]

theorem evalMatrix_action (l : Holonomy X.V) (g) (u : CoefficientMatrix h x y) :
    evalMatrix h l (Entry.map ((algebra h X).ρ g) u) = evalMatrix h (l.gauge g⁻¹) u :=
  Matrix.ext fun _ _ => evaluateEntry_act ..

theorem evalMatrix_left (l : Holonomy X.V) (g) (u : CoefficientMatrix h x y) :
    evalMatrix h l (Entry.left (y.gaugeMatrix g) u) = y.gaugeMatrix g * evalMatrix h l u :=
  (Entry.map_left ..).trans (Entry.left_eq ..)

theorem evalMatrix_right (l : Holonomy X.V) (g) (u : CoefficientMatrix h x y) :
    evalMatrix h l (Entry.right (x.gaugeMatrix g) u) = evalMatrix h l u * x.gaugeMatrix g :=
  (Entry.map_right ..).trans (Entry.right_eq ..)

theorem evalMatrix_regularEquivariant (u : CoefficientMatrix h x y) :
    Holonomy.RegularEquivariant x y (fun l => evalMatrix h l u) ↔ u ∈
      x.representation.hom y.representation (algebra h X).ρ := by
  rw [MatrixModule.mem_hom]
  change _ ↔ ∀ g, (Entry.right (x.gaugeMatrix g) u : CoefficientMatrix h x y) =
    Entry.left (y.gaugeMatrix g) (Entry.map ((algebra h X).ρ g) u)
  constructor
  · intro hu g
    refine evalMatrix_ext h (fun l => ?_)
    rw [evalMatrix_right, evalMatrix_left, evalMatrix_action, ← hu.natural]
    rw [show (l.gauge g⁻¹).gauge g = l by simpa using gauge_inv l g⁻¹]
  · intro hu
    refine (Holonomy.regularEquivariant_iff ..).mpr ⟨fun i j => evaluateEntry_reg h (u i j),
        fun g p => ?_⟩
    rw [X.extendHolonomy_act, ← evalMatrix_right, hu, evalMatrix_left, evalMatrix_action, gauge_inv]

def evalChain (l : Holonomy X.V) : (dgCategory h X).homComplex x y →ₗ[ℂ] RepHom x.w y.w :=
  (evalMatrix h l).comp (x.representation.hom y.representation (algebra h X).ρ).subtype

theorem evalChain_apply (l : Holonomy X.V) (u : (dgCategory h X).homComplex x y) (i j) :
    evalChain h l u i j = evaluateEntry h l ((algebra h X).matrix u i j) := rfl

theorem evalChain_ext {u v : (dgCategory h X).homComplex x y} (e : ∀ l, evalChain h l u =
      evalChain h l v) :
    u = v :=
  Subtype.ext (evalMatrix_ext h e)

theorem evalChain_regularEquivariant (u : (dgCategory h X).homComplex x y) :
    Holonomy.RegularEquivariant x y (fun l => evalChain h l u) :=
  (evalMatrix_regularEquivariant h _).mpr (Subtype.property u)

theorem evalChain_full {f : Holonomy X.V → RepHom x.w y.w}
    (hf : Holonomy.RegularEquivariant x y f) :
    ∃ u : (dgCategory h X).homComplex x y, ∀ l, evalChain h l u = f l := by
  choose a ha using fun i j => evaluateEntry_full (f := fun l => f l i j) h
    (((Holonomy.regularEquivariant_iff ..).mp hf).1 i j)
  have s : (fun l => evalMatrix (x := x) (y := y) h l (Matrix.of a)) = f :=
    funext fun _ => Matrix.ext fun _ _ => ha ..
  exact ⟨⟨Matrix.of a, (evalMatrix_regularEquivariant h _).mp (s.symm ▸ hf)⟩, congrFun s⟩

theorem algebra_gr (a : (algebra h X).A) : a ∈ (algebra h X).dg.component 0 := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h X).surjective a
  have hv : v ∈ (X.frameSpace h).levelsOfFunctions.component 0 := by
    refine mem_degree.mpr (fun z => ?_)
    rw [character_zero, one_smul]
    exact (X.frameSpace h).eval_ext fun _ => ParameterSpace.eval_scale ..
  exact GradedTensor.right_grade S T hv

theorem cyl_gr (u : (dgCategory h X).homComplex x y) : u ∈ ((dgCategory h X).homComplex x y).G 0 :=
  (MatrixModule.mem _ _ (h := (algebra h X).equivariantStructure.equivariantComplex)).mpr
    (fun _ _ => algebra_gr h _)

theorem evalChain_comp (l : Holonomy X.V) (u : (dgCategory h X).homComplex y z)
    (v : (dgCategory h X).homComplex x y) :
    evalChain h l (((dgCategory h X).comp ..).e u v) = evalChain h l u * evalChain h l v :=
  (congrArg (fun m => Matrix.map m (evaluateEntry h l))
    (MatrixModule.product_val x.representation y.representation z.representation (algebra h X).equivariantStructure.acts u v)).trans Matrix.map_mul

theorem evalChain_one (l : Holonomy X.V) (x : LabelledWord h X.V) :
    evalChain h l ((dgCategory h X).units.u x) = 1 := by
  let : DecidableEq x.representation.indices := inferInstanceAs (DecidableEq x.w.cols)
  refine (congrArg (fun m => Matrix.map m (evaluateEntry h l))
    (MatrixModule.ident_val x.representation (algebra h X).equivariantStructure.acts)).trans ?_
  exact Matrix.map_one _ (map_zero (evaluateEntry h l)) (map_one _)

variable {k : PhaseMode} {Y : PresentedGroupoid}

theorem coordinateEquiv_cross (f : ((frameGroupSplitting k).productGroup Y.V).Map
      ((frameGroupSplitting h).productGroup X.V))
    (m : ((frameGroupoidSystem h).algebra X).Map ((frameGroupoidSystem k).algebra Y) f.p) (v) :
    (m.cross f).h (coordinateEquiv h X v) = coordinateEquiv k Y (m.h v) :=
  (m.cross_formTensor f 1 v).trans (by rw [map_one]; rfl)

variable {z' : ℂ}

theorem evaluateEntry_induced (F : X.V ⥤ Y.V) (w : AllowedScaling
      (frameGroupoidSystem h).allowsScaling z') (l : Holonomy Y.V)
    (u : (algebra h X).A) :
    evaluateEntry h l (((frameGroupoidSystem h).scaledCEMap (frameGroupSplitting h) F w).h u) =
      evaluateEntry h (l.pull F) u := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h X).surjective u
  erw [GroupoidSystem.scaledCEMap, coordinateEquiv_cross, evaluateEntry_coordinateEquiv, evaluateEntry_coordinateEquiv, PresentedGroupoid.edgeValues_pull h]; rfl

theorem evalChain_mapScaled (F : X.V ⥤ Y.V) (w : AllowedScaling
      (frameGroupoidSystem h).allowsScaling z') (l : Holonomy Y.V)
    (u : (dgCategory h X).homComplex x y) :
    evalChain h l ((((frameGroupoidSystem h).mapCategoryScaled (frameGroupSplitting h) F w).map x
          y).map u) =
      evalChain h (l.pull F) u :=
  Matrix.ext fun i j => evaluateEntry_induced h F w l ((algebra h X).matrix u i j)

theorem evaluateEntry_inducedCEMap (F : X.V ⥤ Y.V) (l : Holonomy Y.V) (u : (algebra h X).A) :
    evaluateEntry h l (((frameGroupoidSystem h).inducedCEMap (frameGroupSplitting h) F).h u) =
      evaluateEntry h (l.pull F) u := by
  rw [← GroupoidSystem.scaledCEMap_one]
  exact evaluateEntry_induced ..

theorem evalChain_send (F : X.V ⥤ Y.V) (l : Holonomy Y.V) (u : (dgCategory h X).homComplex x y) :
    evalChain h l ((((frameGroupoidSystem h).mapCategory (frameGroupSplitting h) F).map x y).map
        u) =
      evalChain h (l.pull F) u :=
  Matrix.ext fun i j => evaluateEntry_inducedCEMap h F l ((algebra h X).matrix u i j)

abbrev eraseMap := functionSystemMap (GroupMap.erase h).arrow

abbrev erase (X : PresentedGroupoid) : dgCategory h X ⟶ dgCategory .bare X :=
  (eraseMap h).mapCategory (GroupMap.erase h) X

theorem evaluateEntry_erase (l : Holonomy X.V) (u : (algebra h X).A) :
    evaluateEntry .bare l (((eraseMap h).ceAlgebra (GroupMap.erase h) X).h u) =
      evaluateEntry h l u := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h X).surjective u
  erw [GroupoidSystem.Map.ceAlgebra, coordinateEquiv_cross, evaluateEntry_coordinateEquiv,
      evaluateEntry_coordinateEquiv]
  rfl

theorem evalChain_erase (l : Holonomy X.V) (u : (dgCategory h X).homComplex x y) :
    evalChain .bare l (((erase h X).map x y).map u) = evalChain h l u :=
  Matrix.ext fun i j => evaluateEntry_erase h l ((algebra h X).matrix u i j)

end MatrixEvaluation

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Ordinary view and transport. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

namespace MatrixEvaluation
open DG.DGCat

variable (h : PhaseMode) {X Y : PresentedGroupoid} {x y z : LabelledWord h X.V}

abbrev Homology (x y : LabelledWord h X.V) := (dgCategory h X).bundled.cohomology x y

theorem pure (u : Homology h x y) : Morita.Homogeneous 0 u := by
  obtain ⟨v, hv, rfl⟩ := ((dgCategory h X).homComplex x y).surj u
  exact Cochain.cl_G _ hv (cyl_gr h v)

theorem closed (u : (dgCategory h X).homComplex x y) :
    ((dgCategory h X).homComplex x y).d u = 0 := by
  let C := ((dgCategory h X).homComplex x y).cx
  obtain ⟨v, hv⟩ := cyl_gr h (((dgCategory h X).homComplex x y).d u)
  obtain ⟨w, hw⟩ := C.d_mem (cyl_gr h u)
  calc
    C.d u = C.proj 0 (C.proj (0+step) w) := by erw [hw,← hv]; exact (C.proj_idempotent 0 v).symm
    _ = 0 := C.proj_orthogonal _ _ _ (by decide)

def evalClass (l : Holonomy X.V) : Homology h x y →ₗ[ℂ] RepHom x.w y.w :=
  descendCohomology (evalChain h l) (fun u => (congrArg _ (closed h u)).trans (map_zero _))

theorem evalClass_cl (l : Holonomy X.V) (u : (dgCategory h X).homComplex x y) (hu) :
    evalClass h l (((dgCategory h X).homComplex x y).cl u hu) = evalChain h l u :=
  descendCohomology_classOf ..

theorem evalClass_ext {u v : Homology h x y} (e : ∀ l, evalClass h l u = evalClass h l v) :
    u = v := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h X).homComplex x y).surj u
  obtain ⟨v, hv, rfl⟩ := ((dgCategory h X).homComplex x y).surj v
  have : u = v := evalChain_ext h (fun l => (evalClass_cl h l u hu).symm.trans
    ((e l).trans (evalClass_cl h l v hv)))
  cases this; rfl

theorem evalClass_regularEquivariant (u : Homology h x y) :
    Holonomy.RegularEquivariant x y (fun l => evalClass h l u) := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h X).homComplex x y).surj u
  exact (funext (fun l => (evalClass_cl h l u hu).symm)) ▸ evalChain_regularEquivariant h u

theorem evalClass_full {f : Holonomy X.V → RepHom x.w y.w}
    (hf : Holonomy.RegularEquivariant x y f) :
    ∃ u : Homology h x y, ∀ l, evalClass h l u = f l := by
  obtain ⟨u, hu⟩ := evalChain_full h hf
  exact ⟨_, fun l => (evalClass_cl h l u (closed h u)).trans (hu l)⟩

theorem evalClass_one (l : Holonomy X.V) (x : LabelledWord h X.V) :
    evalClass h l ((dgCategory h X).bundled.one x) = 1 :=
  (evalClass_cl h l _ (closed h ((dgCategory h X).units.u x))).trans (evalChain_one h l x)

theorem evalClass_comp (l : Holonomy X.V) (u : Homology h y z) (v : Homology h x y) :
    evalClass h l (u ⋄ v) = evalClass h l u * evalClass h l v := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h X).homComplex y z).surj u
  obtain ⟨v, hv, rfl⟩ := ((dgCategory h X).homComplex x y).surj v
  erw [evalClass_cl h l u hu, evalClass_cl h l v hv]
  exact (evalClass_cl h l _ (closed h _)).trans (evalChain_comp h l u v)

theorem evalClass_arr_cl {A : DG.DGCat} (l : Holonomy X.V) (F : A ⟶ dgCategory h X)
    {x y : A.Obj} (u : A.homComplex x y) (hu) :
    evalClass h l ((quasiFunctor F).mapCohomology ((A.homComplex x y).cl u hu)) =
      evalChain h l ((F.map x y).map u) :=
  (congrArg _ (Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ (dgCategory h X).bundled from F)
        x y _)).trans
    (evalClass_cl h l _ (closed h ((F.map x y).map u)))

theorem evalClass_mapScaled (F : X.V ⥤ Y.V) {s : ℂ}
    (w : AllowedScaling (frameGroupoidSystem h).allowsScaling s)
    (l : Holonomy Y.V) (u : Homology h x y) :
    evalClass h l ((quasiFunctor ((frameGroupoidSystem h).mapCategoryScaled
            (frameGroupSplitting h) F w)).mapCohomology u) =
      evalClass h (l.pull F) u := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h X).homComplex x y).surj u
  exact (evalClass_arr_cl h l _ u hu).trans ((evalChain_mapScaled h F w l u).trans
      (evalClass_cl h _ u hu).symm)

theorem evalClass_send (F : X.V ⥤ Y.V) (l : Holonomy Y.V) (u : Homology h x y) :
    evalClass h l ((quasiFunctor ((frameGroupoidSystem h).mapCategory
            (frameGroupSplitting h) F)).mapCohomology u) =
      evalClass h (l.pull F) u := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h X).homComplex x y).surj u
  exact (evalClass_arr_cl h l _ u hu).trans ((evalChain_send h F l u).trans
      (evalClass_cl h _ u hu).symm)

theorem evalClass_erase (l : Holonomy X.V) (u : Homology h x y) :
    evalClass .bare l ((quasiFunctor (erase h X)).mapCohomology u) = evalClass h l u := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h X).homComplex x y).surj u
  exact (evalClass_arr_cl .bare l _ u hu).trans ((evalChain_erase h l u).trans
      (evalClass_cl h _ u hu).symm)

/-! ## Transport -/

variable {I : Type} {h} {f g k : I → X.V}

theorem transportClass_regularEquivariant (x : LabelledWord h I) (r : ∀ i, f i ⟶ g i) :
    Holonomy.RegularEquivariant (x.push f) (x.push g) (fun l => x.gaugeMatrix
        (fun i => l.transport (r i))) := by
  rw [Holonomy.regularEquivariant_iff]
  constructor
  · intro i j
    exact (IsRegular.pi (fun a => X.reg_pathProduct (frame h) (r a))) (x.gaugeMatrix_regular i j)
  · intro a p
    rw [X.extendHolonomy_act, LabelledWord.gaugeMatrix_push, LabelledWord.gaugeMatrix_push,
      ← x.gaugeMatrix_mul, ← x.gaugeMatrix_mul]
    exact congrArg x.gaugeMatrix (funext (fun i => inv_mul_cancel_right _ _))

def transportClass (x : LabelledWord h I) (r : ∀ i, f i ⟶ g i) : Homology h (x.push f) (x.push g) :=
  (evalClass_full h (transportClass_regularEquivariant x r)).choose

theorem evalClass_transportClass (x : LabelledWord h I) (r : ∀ i, f i ⟶ g i) (l : Holonomy X.V) :
    evalClass h l (transportClass x r) = x.gaugeMatrix (fun i => l.transport (r i)) :=
  (evalClass_full h (transportClass_regularEquivariant x r)).choose_spec _

theorem transportClass_id (x : LabelledWord h I) (f : I → X.V) :
    transportClass x (fun i => 𝟙 (f i)) = (dgCategory h X).bundled.one (x.push f) := by
  refine evalClass_ext h (fun l => ?_)
  rw [evalClass_transportClass, evalClass_one]
  exact (congrArg x.gaugeMatrix (funext (fun _ => l.id _))).trans x.gaugeMatrix_one

theorem transportClass_comp (x : LabelledWord h I) (r : ∀ i, f i ⟶ g i) (s : ∀ i, g i ⟶ k i) :
    transportClass x (fun i => r i ≫ s i) = transportClass x s ⋄ transportClass x r := by
  refine evalClass_ext h (fun l => ?_)
  rw [evalClass_comp, evalClass_transportClass, evalClass_transportClass, evalClass_transportClass]
  exact (congrArg x.gaugeMatrix (funext (fun _ => l.comp _ _))).trans (x.gaugeMatrix_mul _ _)

def transportIso (x : LabelledWord h I) (r : ∀ i, f i ⟶ g i) :
    (dgCategory h X).bundled.Iso (x.push f) (x.push g) where
  val := transportClass x r
  inv := transportClass x (fun i => CategoryTheory.inv (r i))
  degree := MatrixEvaluation.pure h _
  inv_degree := MatrixEvaluation.pure h _
  inverse_laws := by
    constructor <;> rw [← transportClass_comp] <;>
      simp only [IsIso.inv_hom_id, IsIso.hom_inv_id] <;> exact transportClass_id ..

theorem reaches (h : PhaseMode) :
    (frameGroupoidSystem h).PreservesEssSurj (frameGroupSplitting h) := by
  intro X Y F _ y
  change LabelledWord h Y.V at y
  exact ⟨y.push F.objPreimage, ⟨transportIso y (fun i => (F.objObjPreimageIso i).hom)⟩⟩

end MatrixEvaluation

theorem functionSystem_reaches {P N : Type} [Group P] [Group N] {S : DilationGroup P}
    {R : DilationGroup N}
    {h : PhaseMode} (B : GroupSplitting h S R) : (functionSystem S).PreservesEssSurj B :=
  (functionSystemMap (GroupMap.base B).arrow).preservesEssSurj (GroupMap.base B)
    (MatrixEvaluation.reaches h)

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Chain-level cut view formula for the ordinary frame reading. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

namespace MatrixEvaluation
open DG.DGCat MonoidalCategory

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {T : DilationCharacter J}
variable (h : PhaseMode) (E : PresentationDiagram J) (n : NowhereZero T)
variable {a b d : J} {p : a ⟶ b} {q : a ⟶ d}

abbrev chart := (frameGroupoidSystem h).gauge E (functionSystem_monoidal _) (n.allowedScaling _)

abbrev coefficientDiagram := (chart h E n).coefficientForms (frameGroupSplitting h)

theorem evaluateEntry_inj (hp : Projects p) (l : Holonomy (E.slotsAt a)) (v) :
    evaluateEntry h (X := E.presentedGroupoid a) l ((MatrixEvaluation.coefficientDiagram h E n).inj
        hp v) =
      evaluateEntry h (l.pull (E.backwardMap hp)) v := by
  obtain ⟨v, rfl⟩ := (coordinateEquiv h (E.presentedGroupoid b)).surjective v
  have inju := (chart h E n).inj_tmul (frameGroupSplitting h) hp 1 v
  rw [map_one ((E.toSlotSystem.restrictSlots DilationGroup.unit hp).forms True)] at inju
  refine (congrArg (evaluateEntry h (X := E.presentedGroupoid a) l) inju).trans ?_
  exact (evaluateEntry_coordinateEquiv h (X := E.presentedGroupoid a) l _).trans
    ((congrArg (fun p => ((E.presentedGroupoid b).frameSpace h).eval p v)
      (PresentedGroupoid.edgeValues_pull h (X := E.presentedGroupoid b) (Y := E.presentedGroupoid a) l (E.backwardMap hp)).symm).trans
        (evaluateEntry_coordinateEquiv h _ v).symm)

theorem evaluateEntry_split (c : Cuts p q) (l : Holonomy (E.slotsAt a))
    {r : (algebra h (E.presentedGroupoid a)).A} {v : (algebra h (E.presentedGroupoid b)).A}
      {w : (algebra h (E.presentedGroupoid d)).A}
    (e : (MatrixEvaluation.coefficientDiagram h E n).split c r = GradedTensor.tmul _ _ v w) :
    evaluateEntry h (X := E.presentedGroupoid a) l r = evaluateEntry h
      (l.pull (E.backwardMap c.fst)) v *
      evaluateEntry h (l.pull (E.backwardMap c.snd)) w := by
  have u :=
    ((MatrixEvaluation.coefficientDiagram h E n).splitIso c).injective
      (e.trans ((MatrixEvaluation.coefficientDiagram h E n).split_mul c v w).symm)
  exact (congrArg (evaluateEntry h (X := E.presentedGroupoid a) l) u).trans
    ((map_mul ..).trans (congrArg₂ (· * ·) (evaluateEntry_inj ..) (evaluateEntry_inj ..)))

private theorem evaluate_tensor {A B C D : Cochain} (s : A ⟶ B) (t : C ⟶ D)
    {z : (tensor A C)} {v : A} {w : C} (e : z = v ⊗ₜ[ℂ] w) :
    chainMap (s ⊗ₘ t) z = (chainMap s v) ⊗ₜ[ℂ] (chainMap t w) := by
  subst z
  exact TensorProduct.map_tmul ..

theorem evalChain_split (c : Cuts p q) (l : Holonomy (E.presentedGroupoid a).V)
    {x y : LabelledWord h (E.presentedGroupoid a).V}
      (u : (dgCategory h (E.presentedGroupoid a)).homComplex x y)
    (v : (dgCategory h (E.presentedGroupoid b)).homComplex (x.part (E.loc p)) (y.part (E.loc p)))
    (w : (dgCategory h (E.presentedGroupoid d)).homComplex (x.part (E.loc q)) (y.part (E.loc q)))
    (e : (((frameDiagram h E n).split c).map x y).map u = v ⊗ₜ[ℂ] w) (i j) :
    evalChain h l u i j =
      evalChain h (l.pull (E.backwardMap c.fst)) v
        ((y.subword (E.loc p)).col i) ((x.subword (E.loc p)).col j) *
      evalChain h (l.pull (E.backwardMap c.snd)) w
        ((y.subword (E.loc q)).col i) ((x.subword (E.loc q)).col j) := by
  rw [evalChain_apply, evalChain_apply, evalChain_apply]
  refine evaluateEntry_split h E n c l ?_
  exact (((chart h E n).reductiveAction (frameGroupSplitting h)).tensorCoefficients.split_entry
    (LabelledWord.wordRepresentations h E.toSlotSystem) c (s := x) (t := y) u j i).symm.trans
      (evaluate_tensor _ _ e)

private theorem pre_split {A B C : Cochain} (m : Hom A (tensor B C))
    (db : ∀ v, B.d v = 0) (dc : ∀ w, C.d w = 0)
    {u v w} {hu hv hw}
    (e : mapH m (A.cl u hu) = Morita.crossProduct (B.cl v hv) (C.cl w hw)) :
    m.map u = v ⊗ₜ[ℂ] w := by
  rw [mapH_cl, Morita.crossProduct, Pairing.H_cl] at e
  obtain ⟨r, hr⟩ := (Cochain.cl_eq _ _ _).mp e
  have h (t) : (tensor B C).d t = 0 := by
    induction t using TensorProduct.inductionOn with
    | add => rw [map_add]; simp [*]
    | tmul b c => exact (product B C).deriv_closed (db b) (dc c)
  exact sub_eq_zero.mp (hr.symm.trans (h r))

def tensorMap (c : Cuts p q) (x y : LabelledWord h (E.presentedGroupoid a).V) :
    Hom ((dgCategory h (E.presentedGroupoid a)).homComplex x y) (tensor
      ((dgCategory h (E.presentedGroupoid b)).homComplex (x.part (E.loc p)) (y.part (E.loc p)))
      ((dgCategory h (E.presentedGroupoid d)).homComplex (x.part (E.loc q)) (y.part (E.loc q)))) :=
  ((frameDiagram h E n).split c).map x y

theorem evalClass_part (c : Cuts p q) (l : Holonomy (E.presentedGroupoid a).V)
    {x y : LabelledWord h (E.presentedGroupoid a).V} (u : Homology h x y)
    (v : Homology (X := E.presentedGroupoid b) h (x.part (E.loc p)) (y.part (E.loc p)))
    (w : Homology (X := E.presentedGroupoid d) h (x.part (E.loc q)) (y.part (E.loc q)))
    (e : mapH (tensorMap h E n c x y) u = Morita.crossProduct v w)
    (i j) :
    evalClass h l u i j =
      evalClass h (l.pull (E.backwardMap c.fst)) v
        ((y.subword (E.loc p)).col i) ((x.subword (E.loc p)).col j) *
      evalClass h (l.pull (E.backwardMap c.snd)) w
        ((y.subword (E.loc q)).col i) ((x.subword (E.loc q)).col j) := by
  obtain ⟨u, hu, rfl⟩ := ((dgCategory h (E.presentedGroupoid a)).homComplex x y).surj u
  obtain ⟨v, hv, rfl⟩ := ((dgCategory h (E.presentedGroupoid b)).homComplex _ _).surj v
  obtain ⟨w, hw, rfl⟩ := ((dgCategory h (E.presentedGroupoid d)).homComplex _ _).surj w
  erw [evalClass_cl, evalClass_cl, evalClass_cl]
  exact evalChain_split h E n c l u v w (pre_split (tensorMap h E n c x y) (closed h) (closed h) e)
    i j

end MatrixEvaluation

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct OAI.CategoryTheory.BigradedDG.Morita
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

namespace MatrixEvaluation
open DG.DGCat MonoidalCategory

variable {A B C : DG.DGCat}

def MapsToClass (f : A ⟶ B) {x y : A.Obj} {i j : B.Obj}
    (u : A.bundled.cohomology x y) (v : B.bundled.cohomology i j) : Prop :=
  (MarkedDG.strict f).monoidMap (ArrowMonoid.tag u) = ArrowMonoid.tag v

theorem mapsToClass {f : A ⟶ B} {x y : A.Obj} {u : A.bundled.cohomology x y}
    {v : B.bundled.cohomology (f.obj x) (f.obj y)} (e : MapsToClass f u v) :
    mapH (f.map x y) u = v := by
  rw [← MarkedDG.strict_map]
  exact ArrowMonoid.tag_inj e

theorem mapsToClass_arr {f : A ⟶ B} {x y : A.Obj} {u : A.bundled.cohomology x y}
    {v : B.bundled.cohomology (f.obj x) (f.obj y)} (e : MapsToClass f u v) :
    (quasiFunctor f).mapCohomology u = v :=
  (Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) x y u).trans
    (mapsToClass e)

def MapsToPair (f : A ⟶ B ⊗ C) {x y : A.Obj} {i j : B.Obj} {r s : C.Obj}
    (u : A.bundled.cohomology x y) (v : B.bundled.cohomology i j) (w : C.bundled.cohomology r s) :
      Prop :=
  MapsToClass f (i := (i, r)) (j := (j, s)) u (Morita.crossProduct v w)

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {T : DilationCharacter J}
variable (h : PhaseMode) (E D : PresentationDiagram J) (n : NowhereZero T)
variable {a b d : J} {p : a ⟶ b} {q : a ⟶ d}
  {x y : LabelledWord h (E.presentedGroupoid a).V} {xb yb : LabelledWord h
      (E.presentedGroupoid b).V} {xd yd : LabelledWord h (E.presentedGroupoid d).V}

def split (c : Cuts p q) :
    dgCategory h (E.presentedGroupoid a) ⟶ dgCategory h (E.presentedGroupoid b) ⊗
      dgCategory h (E.presentedGroupoid d) :=
  (frameDiagram h E n).split c

def shift (hp : Active p) :
    dgCategory h (E.presentedGroupoid a) ⟶ dgCategory h (E.presentedGroupoid b) :=
  (frameDiagram h E n).map hp

theorem evalClass_split (c : Cuts p q) (l : Holonomy (E.presentedGroupoid a).V)
    (xx : LabelledWord.Subword x (E.loc p) xb) (yy : LabelledWord.Subword y (E.loc p) yb)
    (xz : LabelledWord.Subword x (E.loc q) xd) (yz : LabelledWord.Subword y (E.loc q) yd)
    (u : Homology h x y) (v : Homology h xb yb) (w : Homology h xd yd)
    (e : MapsToPair (split h E n c) u v w) (i j) :
    evalClass h l u i j =
      evalClass h (l.pull (E.backwardMap c.fst)) v (yy.col i) (xx.col j) *
      evalClass h (l.pull (E.backwardMap c.snd)) w (yz.col i) (xz.col j) := by
  cases xx.eq; cases yy.eq; cases xz.eq; cases yz.eq
  erw [Subsingleton.elim xx (x.subword _), Subsingleton.elim yy (y.subword _),
    Subsingleton.elim xz (x.subword _), Subsingleton.elim yz (y.subword _)]
  exact evalClass_part h E n c l u v w (mapsToClass (f := split h E n c) e) i j

theorem shift_eq (hp : Active p) :
    shift h E n hp = (frameGroupoidSystem h).mapCategoryScaled (frameGroupSplitting h)
      (E.forwardMap hp) ((n.allowedScaling _) p) :=
  (frameGroupoidSystem h).weightedDGDiagram_map _ _ _ _ _

theorem evalClass_shift (hp : Active p) (l : Holonomy (E.presentedGroupoid b).V)
    (u : Homology h x y)
    (v : Homology h (x.push (E.forwardMap hp).obj) (y.push (E.forwardMap hp).obj))
    (e : MapsToClass (shift h E n hp) u v) :
    evalClass h l v = evalClass h (l.pull (E.forwardMap hp)) u := by
  rw [shift_eq] at e
  exact (congrArg (evalClass h l) (mapsToClass_arr e).symm).trans (evalClass_mapScaled ..)

end MatrixEvaluation

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

namespace MatrixEvaluation
open DG.DGCat

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {T : DilationCharacter J}
variable (h : PhaseMode) (E : PresentationDiagram J) (n : NowhereZero T)
variable {a : J} {x y : LabelledWord h (E.presentedGroupoid a).V}

def wordMap (u : ((wordDiagram h E.toSlotSystem).obj a).homComplex x y) : RepHom x.w y.w :=
  (unitSystemAction E.toSlotSystem (wordCoordinates h)).tensorCoefficients.val
    (LabelledWord.wordRepresentations h E.toSlotSystem) u

def includeWord (a : J) :
    (wordDiagram h E.toSlotSystem).obj a ⟶ dgCategory h (E.presentedGroupoid a) :=
  (toFrameDiagram h E n).app a

theorem matrix_includeWord (u : ((wordDiagram h E.toSlotSystem).obj a).homComplex x y) (i j) :
    (algebra h (E.presentedGroupoid a)).matrix (((includeWord h E n a).map x y).map u) i j =
      algebraMap ℂ _ (MatrixEvaluation.wordMap h E u i j) :=
  (LabelledWord.wordRepresentations h E.toSlotSystem).includeScalars_entry
    ((chart h E n).reductiveAction (frameGroupSplitting h)).tensorCoefficients (x := a) (s := x)
      (t := y) u j i

theorem evalClass_toFrameDiagram (l : Holonomy (E.presentedGroupoid a).V)
    (u : ((wordDiagram h E.toSlotSystem).obj a).homComplex x y)
    (hu) (v : Homology h x y)
    (e : MapsToClass (includeWord h E n a) ((((wordDiagram h E.toSlotSystem).obj a).homComplex x
            y).cl u hu) v) :
    evalClass h l v = MatrixEvaluation.wordMap h E u := by
  refine ((congrArg (evalClass h l) (mapsToClass_arr e).symm).trans
      (evalClass_arr_cl h l (includeWord h E n a) u hu)).trans ?_
  exact Matrix.ext fun i j => by
    rw [evalChain_apply, matrix_includeWord]
    exact (evaluateEntry h l).commutes _

variable {E} {D : PresentationDiagram J}

def changeGroupoid (m : E.Hom D) (a : J) :
    dgCategory h (E.presentedGroupoid a) ⟶ dgCategory h (D.presentedGroupoid a) :=
  (mapDiagram (frameGroupSplitting h) n m).app a

theorem evalClass_mapDiagram (m : E.Hom D) (l : Holonomy (D.presentedGroupoid a).V)
    (u : Homology h x y)
    (v : Homology h (x.push (m.away a).obj) (y.push (m.away a).obj))
    (e : MapsToClass (changeGroupoid h n m a) u v) :
    evalClass h l v = evalClass h (l.pull (m.away a)) u :=
  (congrArg (evalClass h l) (mapsToClass_arr e).symm).trans (evalClass_send h (m.away a) l u)

end MatrixEvaluation

end

end OAI.CategoryTheory.GroupoidCoefficients
