module
public import OAI.NumberTheory.HeckeWeil.G.GridMean
public import OAI.NumberTheory.HeckeWeil.G.Height
public import OAI.NumberTheory.HeckeWeil.G.Reset

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Screen

open AR
open Dup (Pad)

variable {P : Type} {ν : P → ℝ} {T : Stage ν} {A B : T.F}
  {x : T.X A} {y : T.X B}

lemma height_flow (p : Pad A B) (x : T.X A) :
    T.h (p.flow x) = T.h x := by
  rw [Pad.flow, T.h_act, T.h_ten, T.h_zero, add_zero]

lemma height_average (b : Bool) (n : ℕ) [NeZero n] {a : ℝ}
    (he : (a : WithTop ℝ) = T.h (event b x y)) :
    T.h (average x y b n) ≤ ↑(n * a : ℝ) := by
  rw [average, dil_bar]
  apply le_trans (bar_jensen T.arith.lsc T.arith.convex (b := fun _ => n * a) _)
  · simp
  · intro i
    rw [T.h_dil (by positivity), pin, pin, event_flow, height_flow, ← he,
      WithTop.coe_mul]

lemma height_lower (robust : Robust T) (hx : IsInd x) (hy : IsInd y) (b : Bool) :
    T.h (fit b x y) ≤ T.h (event b x y) := by
  by_contra! h
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  obtain ⟨z, haz, hz⟩ := exists_between h
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hz)
  rw [← ha, WithTop.coe_lt_coe] at haz
  obtain ⟨C, hC⟩ := robust _ _ hz
  let d := Real.sqrt ((len x - (len x) ^ 2) * (len y - (len y) ^ 2))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (C * d / (c - a)) 0)
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr haz)] at hm
  have hm' : 0 < m := by exact_mod_cast hm.2
  have : NeZero (m ^ 2) := ⟨by positivity⟩
  specialize hC (m ^ 2) ((powRecode T.F _).zip A B ▷ᵍ average x y b (m ^ 2))
  rw [avg_error hx hy, T.h_act] at hC
  have hle := WithTop.coe_le_coe.mp (hC.trans (height_average _ _ ha))
  rw [Nat.cast_pow, Real.sqrt_sq hm.2.le] at hle
  change _ - C * m * d ≤ _ at hle
  linarith only [hle, mul_lt_mul_of_pos_left hm.1 hm.2]

/-- Rectangle height. -/
theorem height_rect (robust : Robust T) (hx : IsInd x) (hy : IsInd y)
    (px : T.h x ≠ ⊤) (py : T.h y ≠ ⊤) :
    T.h (event false x y) = ↑(len x) * T.h y + ↑(len y) * T.h x := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp px
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp py
  have low (u : Bool) :
      ↑(rateAt u (len x) * b + rateAt u (len y) * a : ℝ) ≤ T.h (event u x y) := by
    rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul, ha, hb, add_comm]
    simpa only [fit, T.h_shift, T.h_ten, T.h_dil (rate_nonneg hy u),
      T.h_dil (rate_nonneg hx u)] using height_lower robust hx hy u
  rw [← ha, ← hb, ← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
  refine le_antisymm ?_ (low false)
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
    ((add_le_add le_rfl (low true)).trans ?_)
  refine (T.h_submod _ _).trans ?_
  rw [T.h_ten, T.h_ten, T.h_zero, T.h_zero, add_zero, zero_add, ← ha, ← hb,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  simp only [rateAt, ↓reduceIte]
  exact le_of_eq (by ring)

end OAI.NumberTheory.HeckeWeil.G.Screen
