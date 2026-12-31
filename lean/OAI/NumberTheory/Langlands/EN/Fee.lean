module

public import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Reveal prices under gates

Product case of u-markers price bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- Busemann price change for reading the second register after relabeling. -/
def fee (g : Gate (A.prod B) (A.prod B)) (x : State G A) (y : State G B) : ℝ :=
  lon y - pairing (push g (x ⊗ₑ y)) ((0 : State G A) ⊗ₑ anchor G B 1)

variable (g : Gate (A.prod B) (A.prod B)) (x : State G A) (y : State G B)

local notation "mark" => (0 : State G A) ⊗ₑ anchor G B 1

theorem fee_refl : fee (.refl _) x y = 0 := by
  simp [fee, push_refl, pairing_tens, pairing_anchor]

theorem fee_warm (t : ℝ) : fee g (warm x t) (warm y t) = fee g x y := by
  simp [fee, ← warm_tens, push_warm, pairing_warm, lon_warm, lon_tens, lon_anchor]

theorem mark_speed :
    dist mark 0 = √(rate G B) := by
  simpa [dist_anchor_zero] using
    dist_tens_tens_left (0 : State G A) (anchor G B 1) 0

theorem fee_abs_le :
    |fee g x y| ≤ dist (x ⊗ₑ y) (push g (x ⊗ₑ y)) * √(rate G B) := by
  simpa [fee, mark_speed, pairing_tens, pairing_anchor] using
    abs_pairing_sub_le (x ⊗ₑ y) (push g (x ⊗ₑ y)) mark

theorem fee_lip_right (v : State G B) :
    |fee g x y - fee g x v| ≤ 2 * (dist y v * √(rate G B)) := by
  rw [fee, fee, sub_sub_sub_comm, two_mul]
  apply (abs_sub ..).trans
  refine add_le_add (abs_lon_sub_le ..) ((abs_pairing_sub_le ..).trans ?_)
  rw [dist_push, mark_speed, dist_tens_tens_left]

private theorem mark_fixed (hg : ∀ z, (g z).2 = z.2) : push g mark = mark := by
  let h := (Gate.swap B A).trans (g.trans (.swap _ _))
  have e := push_anchor_control G h (fun z ↦ hg (z.2, z.1)) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [anchor_zero, show h = _ from rfl, push_trans, push_swap, push_trans] at e
  apply push_injective (Gate.swap A B)
  rw [e, push_swap]

theorem fee_trans (h : Gate (A.prod B) (A.prod B)) (hh : ∀ z, (h z).2 = z.2) :
    fee (g.trans h) x y = fee g x y := by
  rw [fee, fee, push_trans]
  conv_lhs => rw [← mark_fixed (G := G) h hh, pairing_push]

/-- Compute price by comparison with a split state. -/
theorem fee_compare (u : State G A) (v : State G B) :
    |fee g x y - (lon y - lon v)| ≤ dist (u ⊗ₑ v) (push g (x ⊗ₑ y)) * √(rate G B) := by
  rw [fee, sub_sub_sub_cancel_left]
  simpa [mark_speed, pairing_tens, pairing_anchor] using
    abs_pairing_sub_le (u ⊗ₑ v) (push g (x ⊗ₑ y)) mark

private theorem cool_arith {u R d D p : ℝ} (hu : 0 < u)
    (hd : d^2 ≤ D^2 + (u*R)^2) (hp : p + u*R^2 ≤ d*R) :
    p ≤ D^2 / (2*u) := by
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (d - u*R)]

/-- Cooling bound for the price (u-markers T1.4). -/
theorem fee_cool [IsCone G] (hg : ∀ z, (g z).1 = z.1) {u : ℝ} (hu : 0 < u) :
    fee g x (warm y (-u)) ≤ dist (x ⊗ₑ y) (push g (x ⊗ₑ y))^2 / (2*u) := by
  let v := (0 : State G A) ⊗ₑ anchor G B (-u)
  have vd : dist v 0 = u * √(rate G B) := by
    simpa [dist_anchor_zero, abs_of_pos hu] using
      dist_tens_tens_left (0 : State G A) (anchor G B (-u)) 0
  have ve : push g v = v := by
    simpa using push_anchor_control G g hg (neg_nonpos.mpr hu.le)
  have vp : pairing (push g (x ⊗ₑ y)) v = pairing (x ⊗ₑ y) v := by
    simpa only [ve] using pairing_push g (x ⊗ₑ y) v
  have eq : push g (x ⊗ₑ warm y (-u)) = coneAdd (push g (x ⊗ₑ y)) v := by
    rw [← ve, ← push_coneAdd]
    unfold v
    rw [coneAdd_tens, coneAdd_zero, coneAdd_anchor]
  have hd := dist_coneAdd_sq_le (push g (x ⊗ₑ y)) v (x ⊗ₑ y)
  rw [vp, vd, ← eq, sub_self, mul_zero, add_zero] at hd
  apply cool_arith hu hd
  have h := le_trans (le_abs_self _)
    (abs_pairing_sub_le (x ⊗ₑ y) (push g (x ⊗ₑ warm y (-u))) mark)
  rw [mark_speed, pairing_tens, pairing_zero, zero_add, pairing_anchor, one_mul] at h
  rw [fee, lon_warm, Real.sq_sqrt (rate_nonneg ..)]
  linarith only [h]

end OAI.NumberTheory.Langlands.EN
