module

import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Herm.Order
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisAction
public import OAI.NumberTheory.BSD.C07.Pair.Plus.ViewWeight

/-!
# Widths along one axis

API for converting width differences to one-axis increments,
and for varying one coordinate while holding others fixed and positive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {κ : Type}

namespace C07

def unitWt (r : ℚ) : Herm Unit ℚ := Herm.diag (fun _ => r)

@[simp] theorem unitWt_apply (r : ℚ) (i j : Unit) : unitWt r i j = r :=
  Herm.diag_diag _ _

@[simp] theorem unitWt_zero : unitWt 0 = 0 := Herm.diag_zero
theorem unitWt_add (r s) : unitWt (r+s) = unitWt r + unitWt s :=
  (Herm.diag_add (fun _ => r) (fun _ => s))
theorem unitWt_sub (r s) : unitWt (r-s) = unitWt r - unitWt s :=
  (Herm.diag_sub (fun _ => r) (fun _ => s))
theorem unitWt_nonneg {r} : 0 ≤ unitWt r ↔ 0 ≤ r := by
  simp [unitWt, Herm.diag_nonneg_iff]

@[simp] theorem unitWt_eta (A : Herm Unit ℚ) : unitWt (A () ()) = A :=
  Herm.ext fun _ _ => unitWt_apply ..

@[simp] theorem axisInc_self (i : κ) (A : Herm Unit ℚ) :
    axisInc i A i i = A () () :=
  Herm.pad_in A (axisEmb i) () ()

theorem axisInc_unitWt [DecidableEq κ] (i : κ) (q : ℚ) :
    axisInc i (unitWt q) = Herm.diag (Pi.single i q) := by
  symm
  apply Herm.eq_pad
  · intro _ _
    rw [axisEmb_apply, Herm.diag_diag, Pi.single_eq_same, unitWt_apply]
  · intro j hj k
    have : j ≠ i := fun h => hj ⟨(),h.symm⟩
    rw [Herm.diag_apply, Pi.single_eq_of_ne this, ite_self]

variable {Y : Scope}

namespace AxisStep

variable {a a' : κ → ℚ} {v : View κ Y}

theorem diag_sub {i : κ} (h : AxisStep i a a') :
    Herm.diag a' - Herm.diag a = axisInc i (unitWt (a' i - a i)) := by
  classical
  rw [← Herm.diag_sub, h.sub, axisInc_unitWt]

theorem wt_sub {y : Y} (h : AxisStep (v.e y) a a') :
    v.wt a' - v.wt a = y.val.w (a' (v.e y) - a (v.e y)) :=
  (h.comp v.e.injective).diagW_sub

theorem fill {y : Y} {d d' : Y → ℚ} (h : AxisStep y d d') (v : View κ Y) :
    AxisStep (v.e y) (v.fill d) (v.fill d') := by
  intro j hj
  by_cases g : j ∈ Set.range v.e
  · obtain ⟨y',rfl⟩ := g
    rw [View.fill_e, View.fill_e]
    exact h y' (ne_of_apply_ne _ hj)
  · rw [v.fill_out _ g, v.fill_out _ g]

end AxisStep

theorem step_of_diag_sub {i : κ} {a a' : κ → ℚ} {A : Herm Unit ℚ}
    (h : Herm.diag a' - Herm.diag a = axisInc i A) :
    AxisStep i a a' ∧ A () () = a' i - a i := by
  classical
  rw [← unitWt_eta A, axisInc_unitWt, ← Herm.diag_sub] at h
  replace h := Herm.diag_injective h
  constructor
  · intro j hj
    exact (sub_eq_zero.mp ((congrFun h j).trans (Pi.single_eq_of_ne hj _))).symm
  · exact ((congrFun h i).trans (Pi.single_eq_same _ _)).symm

/-- `f` varies a single coordinate, with all other entries positive. -/
structure LineFit (i : κ) (f : ℚ → κ → ℚ) : Prop where
  live (d) : f d i = d
  step (d e) : AxisStep i (f d) (f e)
  frozen (d) (j) (hne : j ≠ i) : 0 < f d j

namespace LineFit

variable {i : κ} {f : ℚ → κ → ℚ}

theorem update [DecidableEq κ] {a : κ → ℚ} (h : ∀ j ≠ i, 0 < a j) :
    LineFit i (Function.update a i) where
  live d := by rw [Function.update_self]
  step _ _ := AxisStep.update.symm.trans AxisStep.update
  frozen d j hj := by rw [Function.update_of_ne hj]; exact h j hj

variable (hf : LineFit i f)
include hf

theorem eq_update [DecidableEq κ] (d e) :
    f e = Function.update (f d) i e :=
  ((hf.step d e).symm.trans .update).eq_of_eq (by rw [Function.update_self, hf.live])

theorem pos {d} (hd : 0 < d) (j : κ) : 0 < f d j := by
  by_cases hj : j = i
  · rwa [hj, hf.live]
  exact hf.frozen _ j hj

theorem diag_sub (d e) :
    Herm.diag (f e) - Herm.diag (f d) = axisInc i (unitWt (e-d)) := by
  rw [(hf.step d e).diag_sub, hf.live, hf.live]

theorem pd_iff {d} : (Herm.diag (f d)).PD ↔ 0 < d := by
  rw [Herm.pd_diag_iff]
  exact ⟨fun h => (hf.live d) ▸ h i, fun hd => hf.pos hd⟩

end LineFit

theorem LineFit.fill {y : Y} {d : ℚ → Y → ℚ} {cv : Color}
    (h : LineFit y d) {v : View κ Y} (hv : v.Valid cv) :
    LineFit (v.e y) (fun r => v.fill (d r)) where
  live r := by rw [View.fill_e, h.live]
  step r s := (h.step r s).fill v
  frozen r i hi := by
    by_cases g : i ∈ Set.range v.e
    · obtain ⟨y',rfl⟩ := g
      rw [View.fill_e]
      exact h.frozen r y' (ne_of_apply_ne _ hi)
    · rw [v.fill_out _ g]
      exact hv.pos i g

theorem unitWt_rankOne {q} : (unitWt q).RankOne ↔ 0 < q := by
  constructor
  · rintro ⟨t,v,ht,hv,h⟩
    have : v () ≠ 0 := fun e => hv (funext fun | () => e)
    rw [← unitWt_apply q () (), h, Herm.smul_apply, smul_eq_mul, Herm.outer_apply,
      star_trivial, ← sq]
    exact mul_pos ht (sq_pos_of_ne_zero this)
  · intro h
    refine ⟨q,1,h,one_ne_zero, Herm.ext fun i j => ?_⟩
    rw [unitWt_apply, Herm.smul_apply, smul_eq_mul, Herm.outer_apply]
    simp

end C07

namespace MarkAlg.Lbl

variable {M : MarkAlg}

/-- Degree as a rational. -/
def qwt (a : M.Lbl Unit) : ℚ := a.wt () ()

variable (a b : M.Lbl Unit) (r : Kalg)

theorem wt_unit_eq : a.wt = C07.unitWt a.qwt := (C07.unitWt_eta _).symm

@[simp] theorem qwt_one : (1 : M.Lbl Unit).qwt = 0 := rfl
@[simp] theorem qwt_mul : (a*b).qwt = a.qwt + b.qwt := rfl
@[simp] theorem qwt_smul : (r • a).qwt = a.qwt := rfl
@[simp] theorem qwt_scalar : (M.scalar Unit r).qwt = 0 := rfl

variable {a b}

theorem qwt_eq (h : a.wt = b.wt) : a.qwt = b.qwt := by
  unfold qwt
  rw [h]

theorem qwt_nonneg (ha : a.val ≠ 0) : 0 ≤ a.qwt :=
  Herm.diag_nonneg (wt_nonneg ha) ()

theorem Pencil.qwt_eq (h : a.Pencil b) : a.qwt = b.qwt :=
  Lbl.qwt_eq h.1.1

theorem Pencil.qwt_pos (h : a.Pencil b) : 0 < a.qwt :=
  C07.unitWt_rankOne.mp (a.wt_unit_eq ▸ h.2)

end MarkAlg.Lbl
end OAI.NumberTheory.BSD
