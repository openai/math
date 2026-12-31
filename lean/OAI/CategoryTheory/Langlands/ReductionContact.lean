
module

import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.VelocityChip
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.Combinatorics.Langlands.GapSup

/-! Finite-time contact gives width-reduction inclusions of velocity flags.
Quantitative (total-length) form via lattice operations. -/

namespace OAI.CategoryTheory.Langlands

open Combinatorics.Langlands NumberTheory.Langlands
open scoped Ac
open EBT
universe u

private theorem chip_gt {C : Ac} [Abel C] [Measured C] [LengthComplete C] {P : C}
    (F : Score2 (Sb P)) {d t : ℝ} (hd : 0 ≤ d) (ht : t < d) :
    F.gt t ≤ ((Score2.ind (F.ge 0)).scale d).gt t := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [Score.zero_def,ht]
  rw [Score2.toScore_scale, Score.gt_scale _ hd]
  by_cases h : t < 0
  · simp [(div_lt_iff₀ hd).mpr (show t < 0*d by simpa)]
  simp [div_lt_iff₀ hd,h,ht]
  exact (F.gt_le_ge _).trans (F.ge_antitone (not_lt.mp h))

variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
variable [Measured C] [LengthComplete C]
open CForm

private theorem clip_lower {P : FG C}
    (x : CForm P) (F : Score2 (Sb P)) {d : ℝ} (hd : 0 ≤ d) :
    chip x (F.ge d) d ≤ (advance x F ⊔ x) ⊓ eshift x d := by
  apply le_inf
  · rw [chip_le]
    exact ⟨le_sup_right, (advance_le.mp le_rfl d).trans (mono_restrict _ le_sup_left)⟩
  · rw [chip_le]
    exact ⟨by simpa using eshift_mono (le_refl x) hd, le_rfl⟩

private theorem clip_upper {P : FG C}
    (x : CForm P) (F : Score2 (Sb P)) {d : ℝ} (hd : 0 ≤ d) :
    (advance x F ⊔ x) ⊓ eshift x d ≤ chip x (F.ge 0) d := by
  have e : x ≤ advance x ((Score2.ind (F.ge 0)).scale d) := by
    rw [advance_ind _ _ hd]
    exact le_chip ..
  rw [← advance_ind _ _ hd, le_advance]
  intro t
  rcases lt_or_ge t d with h | h
  · apply le_trans (mono_project _ inf_le_left)
    rw [project_sup]
    apply sup_le _ (le_advance.mp e t)
    rw [project_eshift]
    apply project_advance
    rw [Sb.ker_proj]
    exact chip_gt F hd h
  · exact mono_project _ (inf_le_right.trans (eshift_mono le_rfl h))

open LForm

omit [GenericKit] [VelocityKit] in
private theorem gap_layer {C' : Ac} [Abel C'] [Tau C'] [Measured C'] {A : FB C'} {L M : BL A}
    (R : BL.Layer L M) (h : M ≤ L) (U V : Sb R.obj) :
    gap (R.intervalIso h U).val (R.intervalIso h V).val = gap U V := by
  rw [gap, gap, ← Set.Icc.coe_inf, ← map_inf,
      R.rk_intervalIso, R.rk_intervalIso, add_sub_add_left_eq_sub]

public theorem gap_ray_ind {A : FB C} (S T : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    gap (((base A).velocity (.ind S)).ray 0 d)
        (((base A).velocity (.ind T)).ray 0 d) =
      gap (genRed d S) (genRed d T) := by
  rw [ray_ind_base _ hd, ray_ind_base _ hd, Chart.gap_embed, ← BL.shift_eq_move,
      ← BL.shift_eq_move, gap_shift_shift]
  exact gap_layer (BL.baseLayer A d) (BL.floor_le A hd) _ _

omit [GenericKit] [VelocityKit] in
private theorem gap_clip {X : Type*} [Lattice X] [Ranked X] (x y a b : X) :
    gap ((x ⊔ a) ⊓ b) ((y ⊔ a) ⊓ b) ≤ gap x y := by
  apply (gap_inf₂ ..).trans
  rw [gap_self, add_zero]
  simpa using gap_sup₂ x a y a

/-- Finite-time directed contact. Width-`d` reductions agree up to total
length defect measured by the indicated positive-part displacement. -/
public theorem gap_genRed_le_velocity {A : FB C} (F G : Score2 (Sb (gen C A)))
    (s t : ℝ) {d T : ℝ} (hd : 0 ≤ d) (hT : 0 < T) :
    gap (genRed d (F.ge s)) (genRed d (G.ge t)) ≤
      gap (((base A).velocity F).ray 0 T)
        (BT.shift (((base A).velocity G).ray 0 T) (T * (s - t) - d)) := by
  rw [← gap_ray_ind _ _ hd, ← gap_shift_shift _ (BT.shift _ _) (d - T*s),
    BT.shift_shift, show T * (s-t) - d + (d - T*s) = -(T*t) by ring]
  refine le_trans ?_ (gap_clip _ _ 0 (BT.shift 0 d))
  refine le_trans (gap_mono_left ?_ _) (gap_anti_right ?_ _)
  · rw [← Cell.val_le, Cell.val_inf, Cell.val_sup, Cell.val_shift, Cell.val_shift, ray_ind_val _ _ _ hd,
      velocity_ray_val, ← advance_addConst]
    simpa [Score.ge_scale _ hT, mul_comm T, hT.ne'] using
      clip_lower ((0 : (base A).Cell).val) ((F.scale T).addConst (d - T*s)) hd
  · rw [← Cell.val_le, Cell.val_inf, Cell.val_sup, Cell.val_shift, Cell.val_shift, ray_ind_val _ _ _ hd,
      velocity_ray_val, ← advance_addConst]
    simpa [Score.ge_scale _ hT, mul_comm T, hT.ne'] using
      clip_upper ((0 : (base A).Cell).val) ((G.scale T).addConst (-(T*t))) hd

end OAI.CategoryTheory.Langlands
