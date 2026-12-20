module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.StrictBuilder
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs

/-!
# The constant map to a rank ultrapower
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP


variable {ι : Type*} (U : Ultrafilter ι) {C : Sheet} [C.Length]

theorem Fits.const (X : C.Ob) :
    Fits U (C := fun _ => C) (fun _ => X) :=
  ⟨_, .of_forall fun _ => le_rfl⟩

theorem FitsArr.const (f : C.Arr) :
    FitsArr U (C := fun _ => C) (fun _ => f) :=
  ⟨.const .., .const ..⟩

theorem FitsCut.const (A : C.Cut) :
    FitsCut U (C := fun _ => C) (fun _ => A) := by
  induction A using Cut.induction_sup with
  | single X A h => exact (Fits.const U X).cut (.of_forall fun _ => h)
  | sup A B ha hb => exact ha.sup hb

variable [Small.{1} ι] [UPTheory]
variable (C)

/-- Constant map. Preserves `PP` and length; strict additive, tensor,
tags (not strict sub/quot). -/
def diag : C.Map (UP U (fun _ => C)) where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := ob U (fun _ => X)
  arr f := arr U (fun _ => f)
  src_arr _ := src_arr ..
  tgt_arr _ := tgt_arr ..
  arr_id' X _ := arr_id (Fits.const U X)
  arr_add' f g _ _ _ := arr_add (FitsArr.const U f) (FitsArr.const U g)
  arr_comp' g f _ _ _ _ := arr_comp (FitsArr.const U g) (FitsArr.const U f)

instance : (diag U C).Total := ⟨fun _ => trivial⟩

instance : (diag U C).PP where
  cut A := cut U (fun _ => A)
  bot := cut_bot ..
  sup A B := cut_sup (FitsCut.const U A) (FitsCut.const U B)
  full X _ := cut_full (Fits.const U X)
  inf A B {_} _ _ _ := cut_inf (FitsCut.const U A) (FitsCut.const U B)
  map f A _ _ _ := cut_map (FitsArr.const U f) (FitsCut.const U A)
  comap f A _ _ _ := cut_comap (FitsArr.const U f) (FitsCut.const U A)

variable {C}

theorem diag_ob (X : C.Ob) : (diag U C).ob X = ob U (fun _ => X) := rfl
theorem diag_arr (f : C.Arr) : (diag U C).arr f = arr U (fun _ => f) := rfl
theorem diag_cut (A : C.Cut) : (diag U C).cut A = cut U (fun _ => A) := rfl

theorem len_diag_cut (A : C.Cut) :
    len ((diag U C).cut A) = len A :=
  tendsto_nhds_unique (cut_len (FitsCut.const U A)) tendsto_const_nhds

theorem injective_diag_ob : Function.Injective (diag U C).ob := by
  intro X Y h
  obtain ⟨_, e⟩ := (ob_reflect (Fits.const U X) (Fits.const U Y) h).exists
  exact e

instance : (diag U C).LengthPreserving where
  len_cut _ _ := len_diag_cut ..

instance : (diag U C).StrictAdd where
  zero := ob_zero ..
  fst X Y _ _ := arr_fst (Fits.const U X) (Fits.const U Y)
  snd X Y _ _ := arr_snd (Fits.const U X) (Fits.const U Y)

variable [C.Reg]

instance {K : Type*} [Field K] [C.Linear K] : (diag U C).Linear K where
  sca X _ a := arr_sca (Fits.const U X) a

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

theorem diag_strictData : (diag U C).StrictData :=
  (diag U C).strictData (ob_one ..)
    (fun f g => arr_mul (FitsArr.const U f) (FitsArr.const U g))
    (fun X Y => arr_swap (Fits.const U X) (Fits.const U Y))

instance : (diag U C).Sym := (diag_strictData U).sym
instance : (diag U C).StrictMul := (diag_strictData U).strictMul

instance [C.Tag] : (diag U C).StrictTag where
  enter X r _ := arr_enter (Fits.const U X) r

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
