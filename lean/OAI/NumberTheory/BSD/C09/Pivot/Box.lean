module
public import OAI.NumberTheory.BSD.C09.Pivot.BoxAPI
import OAI.NumberTheory.BSD.C09.Pivot.CallMeet
import OAI.NumberTheory.BSD.C03.Slope.Generate
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

/-! Tensor-interval call identity with clear spectators.
Apply the cell convolution theorem. -/

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C09.Pivot

variable {A : AC} {B C : A.Bundle}
    {x : B.Cut} {y z : C.Cut}

private theorem clear_call
    (hy : C.Clear y) (hyz : y ≤ z) (hz : C.Clear z) (t : ℝ) :
    C.D.callBetween y z t =
      max (-t) 0 * (len z - len y) := by
  have h0 := C.D.callBetween_nonneg hy.good hyz t
  have h1 := C.D.le_callBetween hz.good hyz le_rfl t
  have ey : C.D.d y = 0 := hy.price_zero
  have ez : C.D.d z = 0 := hz.price_zero
  refine le_antisymm ?_ (by cash)
  apply C.D.callBetween_le hy.good hyz
  intro u _ hlo hhi
  have h : C.D.d u ≤ 0 := hy.neutral.price_nonpos _
  cash only [h, ey, len_mono hlo, len_mono hhi]

variable [A.Tensor] [A.Ambient]

private theorem box
    (hx : B.Good x) (hy : C.Clear y) (hyz : y ≤ z) (hz : C.Clear z) (t : ℝ) :
    (B ⊗ᵦ C).D.callBetween (x ⊗ₛ y) (x ⊗ₛ z) t =
      B.D.callOn x t * (len z - len y) := by
  have h := B.cellConv C bot_le hyz B.D.reg_bot hx hy.good hz.good
  rw [Rect.corner_bot_left] at h
  change (B ⊗ᵦ C).D.lawBetween (x ⊗ₛ y) (x ⊗ₛ z) =
    B.D.lawOn x * C.D.lawBetween y z at h
  rw [← (B ⊗ᵦ C).closed_D.call_lawBetween
      (hx.tens hy.good) (Obj.Cut.tens_mono le_rfl hyz) (hx.tens hz.good),
    h, Law.call_mul, C.closed_D.call_lawBetween hy.good hyz hz.good,
    ← B.closed_D.call_lawOn hx]
  simp_rw [clear_call hy hyz hz, neg_sub]
  rw [MeasureTheory.integral_mul_const]
  rfl

private theorem boxTop
    (hx : B.Good x) (hy : C.Clear y) (t : ℝ) :
    (B ⊗ᵦ C).D.callBetween (x ⊗ₛ y) (x ⊗ₛ ⊤) t =
      B.D.callOn x t * (total C.Cut - len y) := by
  simpa using box hx hy le_top hy.neutral.clear_top t

private theorem meetBox
    {U : (B ⊗ᵦ C).Cut}
    (hx : B.Good x) (hy : C.Clear y) (hU : U ≤ x ⊗ₛ ⊤)
    {s t : ℝ} (hst : s ≤ t) :
    let V := U ⊓ (⊤ ⊗ₛ y)
    (B ⊗ᵦ C).D.callOn U s - (B ⊗ᵦ C).D.callOn V s ≤
      B.D.callOn x t * (total C.Cut - len y) + (t - s) * (len U - len V) := by
  dsimp only
  have eqn : U ⊓ (x ⊗ₛ y) = U ⊓ (⊤ ⊗ₛ y) := by
    rw [Obj.Cut.tens_eq_inf, ← inf_assoc, inf_eq_left.mpr hU]
  rw [← eqn, ← boxTop hx hy]
  exact (B ⊗ᵦ C).D.callOn_meet_le (hx.tens hy.good) hU
    (Obj.Cut.tens_mono le_rfl le_top) hst

public theorem boxAPI : BoxAPI where
  callOn_tens_clear hx hy t := by
    simpa only [Degree.callOn, Obj.Cut.tens_bot, len_bot, sub_zero] using
      box hx hy.neutral.clear_bot bot_le hy t
  callBetween_tens_clear := boxTop
  callOn_meet_tens_le := meetBox

end OAI.NumberTheory.BSD.C09.Pivot
