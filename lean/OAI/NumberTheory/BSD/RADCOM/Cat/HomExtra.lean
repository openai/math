module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import Mathlib.Algebra.Group.Units.Basic

/-! Composition utilities for typed Hom, and endomorphism units. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Hom

variable {C : Sheet} {X Y Z : C.Ob}

scoped infixr:67 " ⊚ₜ " => OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Hom.comp

@[simp] theorem neg_comp (g : Y.Hom Z) (f : X.Hom Y) :
    -g ⊚ₜ f = -(g ⊚ₜ f) :=
  ext (Arr.neg_comp ..)

@[simp] theorem comp_neg (g : Y.Hom Z) (f : X.Hom Y) :
    g ⊚ₜ -f = -(g ⊚ₜ f) :=
  ext (Arr.comp_neg ..)

theorem sub_comp (g g' : Y.Hom Z) (f : X.Hom Y) :
    (g - g') ⊚ₜ f = g ⊚ₜ f - g' ⊚ₜ f := by
  simp only [sub_eq_add_neg, add_comp, neg_comp]

theorem comp_sub (g : Y.Hom Z) (f f' : X.Hom Y) :
    g ⊚ₜ (f - f') = g ⊚ₜ f - g ⊚ₜ f' := by
  simp only [sub_eq_add_neg, comp_add, comp_neg]

theorem mul_def (g f : X.End) : g * f = g ⊚ₜ f := rfl

def inv (f : X.Hom Y) : Y.Hom X :=
  ⟨f.arr.inv, ⟨by simp, by simp⟩⟩

@[simp] theorem arr_inv (f : X.Hom Y) : f.inv.arr = f.arr.inv := rfl

variable {f : X.Hom Y}

theorem inv_comp (hf : f.arr.Iso) : f.inv ⊚ₜ f = 1 :=
  ext (hf.inv_comp.trans (by simp))

theorem comp_inv (hf : f.arr.Iso) : f ⊚ₜ f.inv = 1 :=
  ext (hf.comp_inv.trans (by simp))

theorem cancel_mono {a b : Z.Hom X} (hf : f.arr.Mono) (h : f ⊚ₜ a = f ⊚ₜ b) :
    a = b :=
  ext (hf.cancel (by simp) (by simp) (congrArg arr h))

theorem cancel_epi {a b : Y.Hom Z} (hf : f.arr.Epi) (h : a ⊚ₜ f = b ⊚ₜ f) :
    a = b :=
  ext (hf.cancel (by simp) (by simp) (congrArg arr h))

theorem mono_of_left_inv {g : Y.Hom X} (h : g ⊚ₜ f = 1) : f.arr.Mono := by
  apply Arr.mono_of_left_inv (g := g.arr)
  rw [src_arr]
  exact congrArg arr h

theorem epi_of_right_inv {g : Y.Hom X} (h : f ⊚ₜ g = 1) : f.arr.Epi := by
  apply Arr.epi_of_right_inv (g := g.arr)
  rw [tgt_arr]
  exact congrArg arr h

theorem isUnit_iff_iso (f : X.End) : IsUnit f ↔ f.arr.Iso := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨_, r, l⟩
    exact ⟨mono_of_left_inv l, epi_of_right_inv r⟩
  · exact fun hf ↦ ⟨_, comp_inv hf, inv_comp hf⟩

theorem iso_coe_unit (f : X.Endˣ) : (f : X.End).arr.Iso :=
  (isUnit_iff_iso _).mp f.isUnit

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Hom
