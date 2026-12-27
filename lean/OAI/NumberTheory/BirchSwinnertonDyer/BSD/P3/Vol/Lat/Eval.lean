module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Basic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

open Log

attribute [-simp] End.one_def End.mul_def

variable {P : Probe.{u}} [P.Saturated] {W : Lat P}
variable {R : Type*} [Ring R] (ρ : R →+* End W)
variable (X : Raw R)

/-- Evaluate the idempotent matrix on a lattice power. -/
def projector : W.power X.shape ⟶ W.power X.shape :=
  matrixPi (X.proj.map ρ)

@[reassoc (attr := simp)]
theorem projector_entry (i j : X.shape) :
    ι _ j ≫ projector ρ X ≫ π _ i = (ρ (X.proj i j)).coeHom :=
  matrixPi_entry ..

theorem rawImage_split :
    Ban.liftPi (Ban.evalProj (archAct ρ) X) ≫
      Ban.descPi (Ban.evalIncl (archAct ρ) X) = 𝟙 _ := by
  rw [Ban.descPi_eq_sum, Preadditive.comp_sum]
  simp only [Ban.liftPi_π_assoc]
  exact (Ban.rawFrame _ X).total

/-- The model from Banach evaluation. -/
@[instance_reducible]
def rawImage : Image (projector ρ X) where
  arch := (Ban.evalRaw (archAct ρ)).obj X
  proj' := Ban.descPi (Ban.evalIncl (archAct ρ) X)
  incl' := Ban.liftPi (Ban.evalProj (archAct ρ) X)
  fac' := by
    refine Ban.pi_ext (fun i => Ban.pi_ext' (fun j => ?_))
    erw [Category.assoc, Ban.liftPi_π, Ban.ι_descPi_assoc, Ban.evalIncl_proj]
    exact (congrArg Hom.arch (projector_entry ρ X i j)).symm
  epi := epi_of_epi_fac (show _ ≫ _ = 𝟙 _ from congrArg Ban.Hom.hom (rawImage_split ρ X))
  mono := mono_of_mono_fac (show _ ≫ _ = 𝟙 _ from congrArg Ban.Hom.hom (rawImage_split ρ X))
  ball_eq r := RAb.Part.ext (fun _ => Ban.evalRaw_mem_ball ..)

@[reassoc]
theorem rawImage_incl_proj :
    (rawImage ρ X).incl ≫ (rawImage ρ X).proj = 𝟙 _ := hom_ext (rawImage_split ρ X)

@[reassoc (attr := simp)]
theorem projector_idem : projector ρ X ≫ projector ρ X = projector ρ X := by
  rw [← (rawImage ρ X).fac, Category.assoc, rawImage_incl_proj_assoc]

theorem rawImage_proj_arch (i : X.shape) :
    (ι _ i ≫ (rawImage ρ X).proj).arch = Ban.evalIncl (archAct ρ) X i :=
  Ban.ι_descPi ..

/-- A frame with the archimedean data of `Ban.rawFrame`. -/
@[instance_reducible]
def rawFrame : Raw.Frame ρ X where
  obj := (rawImage ρ X).lat
  incl i := ⟨Ban.evalIncl (archAct ρ) X i, by rw [← rawImage_proj_arch]; exact Hom.rational _⟩
  proj i := (rawImage ρ X).incl ≫ π _ i
  incl_proj i j := hom_ext (Ban.evalIncl_proj (archAct ρ) X i j)
  total := by
    apply hom_ext
    rw [sum_arch]
    exact (Ban.rawFrame (archAct ρ) X).total

variable {X} {Y : Raw R}

theorem rawFrame_map_arch (f : X ⟶ Y) :
    ((rawFrame ρ X).map (rawFrame ρ Y) f).arch = (Ban.evalRaw (archAct ρ)).map f :=
  (Raw.Frame.push_map (archFunctor P) (rawFrame ρ X) (rawFrame ρ Y) f).symm

/-- Lattice realization of presented projectives. -/
@[instance_reducible]
def evalRaw : Raw R ⥤ Lat P where
  obj X := (rawFrame ρ X).obj
  map f := ⟨(Ban.evalRaw (archAct ρ)).map f, by rw [← rawFrame_map_arch]; exact Hom.rational _⟩
  map_id X := hom_ext ((Ban.evalRaw (archAct ρ)).map_id X)
  map_comp f g := hom_ext ((Ban.evalRaw (archAct ρ)).map_comp f g)

theorem evalRaw_obj_arch (X : Raw R) :
    ((evalRaw ρ).obj X).arch = (Ban.evalRaw (archAct ρ)).obj X := rfl
theorem evalRaw_map_arch (f : X ⟶ Y) :
    ((evalRaw ρ).map f).arch = (Ban.evalRaw (archAct ρ)).map f := rfl

theorem evalRaw_arch : evalRaw ρ ⋙ archFunctor P = Ban.evalRaw (archAct ρ) := rfl

theorem baseChange_evalRaw {R' : Type*} [Ring R'] (f : R' →+* R) :
    Raw.baseChange f ⋙ evalRaw ρ = evalRaw (ρ.comp f) := rfl

theorem rawFrame_map (f : X ⟶ Y) :
    (rawFrame ρ X).map (rawFrame ρ Y) f = (evalRaw ρ).map f :=
  hom_ext (rawFrame_map_arch ..)

theorem rawFrame_functor : Raw.Frame.functor (rawFrame ρ) = evalRaw ρ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro _ _ f
  simp
  exact rawFrame_map ρ f

instance : (evalRaw ρ).Additive := by rw [← rawFrame_functor]; infer_instance

theorem faithful_evalRaw (h : Function.Injective ρ) : (evalRaw ρ).Faithful := by
  rw [← rawFrame_functor]
  exact Raw.Frame.faithful _ h

theorem full_evalRaw (h : Function.Bijective ρ) : (evalRaw ρ).Full := by
  rw [← rawFrame_functor]
  exact Raw.Frame.full _ h

variable (X)

/-- Coordinate inclusions. -/
def evalIncl (i : X.shape) : W ⟶ (evalRaw ρ).obj X := (rawFrame ρ X).incl i

/-- Coordinate projections. -/
def evalProj (i : X.shape) : (evalRaw ρ).obj X ⟶ W := (rawFrame ρ X).proj i

theorem evalIncl_arch (i : X.shape) :
    (evalIncl ρ X i).arch = Ban.evalIncl (archAct ρ) X i := rfl
theorem evalProj_arch (i : X.shape) :
    (evalProj ρ X i).arch = Ban.evalProj (archAct ρ) X i := rfl

@[reassoc (attr := simp)]
theorem evalIncl_proj (i j : X.shape) :
    evalIncl ρ X i ≫ evalProj ρ X j = (ρ (X.proj j i)).coeHom :=
  (rawFrame ρ X).incl_proj ..

theorem eval_total :
    ∑ i, evalProj ρ X i ≫ evalIncl ρ X i = 𝟙 ((evalRaw ρ).obj X) :=
  (rawFrame ρ X).total

theorem evalIncl_eq (i : X.shape) :
    evalIncl ρ X i = ι _ i ≫ (rawImage ρ X).proj :=
  hom_ext (rawImage_proj_arch ..).symm

theorem evalProj_eq (i : X.shape) :
    evalProj ρ X i = (rawImage ρ X).incl ≫ π _ i := rfl

@[simp] theorem integral_evalProj (i : X.shape) :
    (evalProj ρ X i).Integral :=
  (Image.integral_incl _).comp (integral_π ..)

theorem evalRaw_L_iff {U : P.C} (x : ((evalRaw ρ).obj X).arch.obj U) :
    ((evalRaw ρ).obj X).L x ↔ ∀ i, W.L ((evalProj ρ X i).arch.hom x) :=
  ((rawImage ρ X).L_iff_of_idempotent (projector_idem ..) _).trans (pi_L ..)

variable {X}

@[reassoc (attr := simp)]
theorem evalIncl_map_proj (f : X ⟶ Y) (i j) :
    evalIncl ρ X i ≫ (evalRaw ρ).map f ≫ evalProj ρ Y j = (ρ (f.matrix j i)).coeHom := by
  rw [← rawFrame_map]
  exact Raw.Frame.incl_map_proj ..

theorem evalRaw_map_proj (f : X ⟶ Y) (j) :
    (evalRaw ρ).map f ≫ evalProj ρ Y j =
      ∑ i, evalProj ρ X i ≫ (ρ (f.matrix j i)).coeHom := by
  rw [← rawFrame_map]
  exact Raw.Frame.map_proj ..

/-- Extension of an evaluated map is the matrix itself. -/
theorem matrix_evalRaw_map (f : X ⟶ Y) :
    (rawImage ρ X).proj ≫ (evalRaw ρ).map f ≫ (rawImage ρ Y).incl =
      matrixPi (f.matrix.map ρ) := by
  rw [eq_matrixPi_iff]
  intro i j
  erw [Category.assoc, Category.assoc ((evalRaw ρ).map f), ← evalProj_eq,
    ← Category.assoc, ← evalIncl_eq, evalIncl_map_proj]
  rfl

/-- Denominator unchanged by extension on the target side. -/
theorem denom_comp_raw_incl {Z : Lat P} (g : Z ⟶ (evalRaw ρ).obj X) :
    (g ≫ (rawImage ρ X).incl).denom = g.denom := by
  apply congrArg (h Z.L)
  refine RAb.Part.ext (fun _ => ((rawImage ρ X).L_iff_of_idempotent
    (projector_idem ..) _).symm)

/-- Denominator bounded by matrix denominator. -/
theorem denom_nsmul_evalRaw_map_le (f : X ⟶ Y) (n : ℕ) :
    (n • (evalRaw ρ).map f).denom ≤ (n • matrixPi (f.matrix.map ρ)).denom := by
  rw [← denom_comp_raw_incl]
  refine le_trans ?_ (denom_comp_le_right _ ((rawImage ρ X).integral_incl))
  erw [← matrix_evalRaw_map, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    rawImage_incl_proj_assoc]

theorem integral_evalRaw_map (f : X ⟶ Y)
    (hf : ∀ j i, (ρ (f.matrix j i)).coeHom.Integral) : ((evalRaw ρ).map f).Integral := by
  have h := denom_nsmul_evalRaw_map_le ρ f 1
  have hint : (matrixPi (f.matrix.map ρ)).Integral := (integral_matrixPi _).mpr hf
  rw [one_smul, one_smul, hint.denom_eq_zero, nonpos_iff_eq_zero] at h
  exact (Hom.integral_iff_denom _).mpr h

theorem integral_evalIncl (X : Raw R) (i : X.shape) :
    (evalIncl ρ X i).Integral ↔ ∀ j, (ρ (X.proj j i)).coeHom.Integral := by
  rw [Hom.integral_iff_denom, ← denom_comp_raw_incl, ← Hom.integral_iff_denom,
    integral_pi_iff]
  simp only [Category.assoc, ← evalProj_eq, evalIncl_proj]

theorem integral_evalRaw_map_iff (f : X ⟶ Y)
    (hx : ∀ j i, (ρ (X.proj j i)).coeHom.Integral) :
    ((evalRaw ρ).map f).Integral ↔ ∀ j i, (ρ (f.matrix j i)).coeHom.Integral := by
  refine ⟨fun hf j i => ?_, integral_evalRaw_map ρ f⟩
  rw [← evalIncl_map_proj]
  exact ((integral_evalIncl ..).mpr fun _ => hx _ _).comp (hf.comp (integral_evalProj ..))

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
