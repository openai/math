module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.WickCool

/-!
# Displaced partners
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

variable {F : GField} {D : F} {N : ℕ}

def mate (D : F) (i : Fin N) := root i + F.emb D⁻¹

theorem mate_ne {v : InfinitePlace F} (hv : 100 ≤ Real.log (v D)) (i : Fin N) :
    mate D i ≠ 0 := by
  have h : 1 < v D :=
    (Real.log_pos_iff (v.val.nonneg _)).mp (lt_of_lt_of_le (by norm_num) hv)
  intro he
  have e : (i.val.succ:F) = -D⁻¹ :=
    F.emb.injective (by simpa [root] using (eq_neg_of_add_eq_zero_left he))
  have h' : v (i.val.succ : F) < 1 := by
    change v.val _ < _
    rw [e,v.val.map_neg,map_inv₀]
    exact inv_lt_one_of_one_lt₀ h
  rw [v.map_natCast,Nat.cast_succ] at h'
  linarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem mate_diff (hd : D ≠ 0) (i : Fin N) : root i ≠ mate D i := by
  simpa [mate]

theorem mate_price (i : Fin N) (x : PinPoint) :
    x.abv (root i - mate D i)⁻¹ = (x.place F).abv D := by simp [mate,PinPoint.abv_place]

private theorem abv_large {z : FinPlace F} {i j : ℕ}
    (h : z.toPlace.abv (1 + D * (i - (j : F))) < 1) :
    1 ≤ z.toPlace.abv D := by
  let a := z.toPlace.abv
  have na : IsNonarchimedean a := z.isNonarchimedean
  let t : F := i - j
  have diff (x y) : a (x-y) ≤ max (a x) (a y) := by simpa [sub_eq_add_neg] using na x (-y)
  have le : a t ≤ 1 := (diff ..).trans (max_le (na.apply_natCast_le_one (by simp) (by simp)) (na.apply_natCast_le_one (by simp) (by simp)))
  have l := diff (1 + D*t) (D*t)
  rw [add_sub_cancel_right,map_one] at l
  have b := (le_max_iff.mp l).resolve_left h.not_ge
  rw [map_mul] at b
  exact b.trans (mul_le_of_le_one_right (a.nonneg _) le)

theorem mate_water (P : Plank a) (hd : D ≠ 0) (i j : Fin N) (z : FinPlace F) :
    P.Water j (mate D i) (debt P.η D i.val j.val z • Pin.stud F (.finite z)) := by
  intro x
  rw [Voice.smul_apply,Pin.stud_apply]
  split
  swap
  · simp
  rename_i hx
  rw [mul_one,debt]
  let c := 1 + D * (i.val - (j.val : F))
  intro h
  have l : Real.log (z.toPlace.abv c) < 0 :=
    neg_pos.mp (pos_of_mul_pos_right h P.thin.le)
  refine ⟨_,neg_nonneg.mpr l.le,?_,le_rfl⟩
  have hc : z.toPlace.abv c < 1 := (Real.le_exp_log _).trans_lt (Real.exp_lt_one_iff.mpr l)
  have e : root j - mate D i = F.emb (-(c/D)) := by
    rw [show -(c/D) = ((j.val:F)+1) - (i.val + 1 + D⁻¹) by unfold c; field_simp; ring]
    simp [mate,root]
  rw [e,← x.abv_place,hx,AbsoluteValue.map_neg,map_div₀,neg_neg]
  exact (div_le_self (z.toPlace.abv.nonneg _) (abv_large hc)).trans (Real.le_exp_log _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
