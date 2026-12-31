module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Generic
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SectionModel
public import Mathlib.Data.EReal.Operations

/-!
# Sections, charges, and Euler term

We work on actual intervals: an endpoint is a generic cut with an
actual representative, given canonically by `rep`. For such a pair x,y
the sections in model M are a single interval in F, with lower end
`rep x` and upper end `M.sect x y`. `M.hilb x y` counts these by width.
The one-axis intercepts `M.charge i x` and joint Euler term
`M.chiOn x y` are used in S4–7 of Paper 9.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter
open scoped ENNReal

namespace Fam.Model

variable {D : DivSys} {F : Fam D}
variable (M N : F.Model) (x y : F.Generic)

/-- Section top, with section bottom understood as `rep x`. -/
def sect : F := F.rep y ⊓ F.bd (M.val ⊔ F.rep x)

/-- Hilbert function. -/
def hilb (w : Width) : ℝ≥0∞ := F.ell w (M.sect x y) (F.rep x)

/-- Raw axis degree. -/
def charge (i : Bool) (z : F.Generic) : EReal :=
  ⨅ a, (F.band i a (M.val ⊓ F.rep z) ⊥ : EReal) - ↑(rk z * a)

/-- Vector of total charges. -/
def charges : Width := fun i => (M.charge i ⊤).toReal

/-- Vector of relative charges. -/
def chargesOn : Width := fun i => (M.charge i y).toReal - (M.charge i x).toReal

end Fam.Model

/-- Signed volume. -/
def quad (w : Width) : ℝ := w false * w true

/-- Polarization of signed volume. -/
def polar (w v : Width) : ℝ := w false * v true + w true * v false

namespace Fam.Model

variable {D : DivSys} {F : Fam D}
variable (M N : F.Model) (x y : F.Generic)

/-- Predicted polynomial, through degree 1. -/
def poly (w : Width) : ℝ :=
  (rk y - rk x) * quad w + polar (M.chargesOn x y) w

/-- Hilbert residual. -/
def resid (w : Width) : EReal :=
  (M.hilb x y w : EReal) - (M.poly x y w : EReal)

/-- Euler term, intended for regular cells. -/
def chiOn : EReal :=
  liminf (fun t => M.resid x y (fun _ => t)) atTop

/-- Euler term for whole model. -/
def chi : EReal := M.chiOn ⊥ ⊤

/-- Euler term is finite. (Always `≠ ⊤` under theory.) -/
def FiniteChi : Prop := M.chi ≠ ⊥

@[simp] theorem bd_sect : F.bd (M.sect x y) = M.sect x y := by
  rw [sect, bd_inf, bd_rep, F.bd.idempotent]

@[simp] theorem sect_top : M.sect x ⊤ = F.bd (M.val ⊔ F.rep x) := by
  rw [sect, rep_top, top_inf_eq]

theorem sect_upper : M.sect x y ≤ F.rep y := inf_le_left

theorem sect_inf (z) : M.sect x y ⊓ F.rep z = M.sect x (y ⊓ z) := by
  rw [sect, sect, rep_inf, inf_right_comm]

variable {x y} {z : F.Generic}

theorem sect_lower (h : x ≤ y) : F.rep x ≤ M.sect x y :=
  le_inf (F.rep_mono h) (le_sup_right.trans (F.le_bd _))

@[simp] theorem sect_refl (x) : M.sect x x = F.rep x :=
  le_antisymm (M.sect_upper ..) (M.sect_lower le_rfl)

theorem sect_mono {M N : F.Model} {x x' y y'} (hm : M ≤ N) (hx : x ≤ x') (hy : y ≤ y') :
    M.sect x y ≤ N.sect x' y' :=
  inf_le_inf (F.rep_mono hy) (F.bd.monotone (sup_le_sup hm (F.rep_mono hx)))

theorem sect_inf_of_le (x) (h : y ≤ z) : M.sect x z ⊓ F.rep y = M.sect x y := by
  rw [sect_inf, inf_eq_right.mpr h]

theorem sect_quot (hx : x ≤ y) (hy : y ≤ z) :
    F.bd (M.sect x z ⊔ F.rep y) = M.sect y z := by
  rw [sect, sect]
  have rm := F.rep_mono hy
  rw [inf_comm, sup_comm, ← sup_inf_assoc_of_le _ rm, bd_inf,
    F.bd.closure_sup_closure_right, bd_rep]
  rw [sup_comm, sup_assoc, sup_eq_right.mpr (F.rep_mono hx), inf_comm]

theorem hilb_exact (hx : x ≤ y) (hy : y ≤ z) (w) :
    M.hilb x z w + F.ell w (M.sect y z) (M.sect x z ⊔ F.rep y) =
      M.hilb x y w + M.hilb y z w := by
  have h : M.sect x z ≤ M.sect y z := sect_mono le_rfl hx le_rfl
  rw [hilb, hilb, hilb, (F.ell w).split _ (F.rep_mono hx), sect_inf_of_le _ _ hy,
    (F.ell w).split' h (F.rep y), add_comm (F.ell w (M.sect x z) (F.rep y)), add_assoc]
  rw [add_comm (F.ell w (M.sect x z) (F.rep y))]

theorem hilb_subadd (hx : x ≤ y) (hy : y ≤ z) (w) :
    M.hilb x z w ≤ M.hilb x y w + M.hilb y z w := by
  rw [← hilb_exact _ hx hy]
  exact le_self_add

theorem hilb_mono {M N : F.Model} (hm : M ≤ N) (x y w) :
    M.hilb x y w ≤ N.hilb x y w :=
  (F.ell w).mono_left (sect_mono hm le_rfl le_rfl)

end Fam.Model

end OAI.NumberTheory.Langlands.BlochKato.Section
