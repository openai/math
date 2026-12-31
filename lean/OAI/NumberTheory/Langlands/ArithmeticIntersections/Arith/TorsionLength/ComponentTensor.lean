module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Component
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLatticeTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Bip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip

/-! Tensor behavior of relative degrees. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R) {P Q : R.G}
  {L L' : Form P} {M M' : Form Q}

private theorem finite (h : edist L L' < ⊤) :
    ℓ.pole L L' (aid P) ≠ ⊤ :=
  (ℓ.pole_lt_top.mpr (Form.edist_lt_top.mp h)).ne

theorem delta_bip (h : edist L L' < ⊤) (k : edist M M' < ⊤) :
    ℓ.delta (L.bip M) (L'.bip M') = ℓ.delta L L' + ℓ.delta M M' := by
  rw [delta, ← bip.map_aid, pole_bip, pole_bip,
    ENNReal.toReal_add (ℓ.finite h) (ℓ.finite k),
    ENNReal.toReal_add (ℓ.finite ((edist_comm L' L).trans_lt h))
      (ℓ.finite ((edist_comm M' M).trans_lt k)), add_sub_add_comm]
  rfl

private theorem delta_wr (h : edist L L' < ⊤) (M : Form Q) :
    ℓ.delta (L.tensor M) (L'.tensor M) = R.rank Q * ℓ.delta L L' := by
  have e := ℓ.pole_wr (Form.edist_lt_top.mp h) M
  have d := ℓ.pole_wr (Form.edist_lt_top.mp ((edist_comm L' L).trans_lt h)) M
  simp only [tMap_aid] at e d
  rw [delta, e, d, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
    ENNReal.toReal_ofReal (R.rank_nonneg _), delta]

private theorem delta_wl (h : edist L L' < ⊤) (M : Form Q) :
    ℓ.delta (M.tensor L) (M.tensor L') = R.rank Q * ℓ.delta L L' := by
  have e := ℓ.pole_wl (Form.edist_lt_top.mp h) M
  have d := ℓ.pole_wl (Form.edist_lt_top.mp ((edist_comm L' L).trans_lt h)) M
  simp only [tMap_aid] at e d
  rw [delta, e, d, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
    ENNReal.toReal_ofReal (R.rank_nonneg _), delta]

theorem delta_tensor (h : edist L L' < ⊤) (k : edist M M' < ⊤) :
    ℓ.delta (L.tensor M) (L'.tensor M') =
      R.rank P * ℓ.delta M M' + ℓ.delta L L' * R.rank Q := by
  have p : edist (L.tensor M) (L.tensor M') < ⊤ := by
    rw [Form.edist_tensor_left k]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top k
  have q : edist (L.tensor M') (L'.tensor M') < ⊤ := by
    rw [Form.edist_tensor_right h]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  rw [ℓ.delta_add p q, ℓ.delta_wl k, ℓ.delta_wr h, mul_comm (R.rank Q)]

variable (X : L.Component) (Y : M.Component)

theorem deg_bip : ℓ.deg (X.bip Y) = ℓ.deg X + ℓ.deg Y :=
  ℓ.delta_bip X.finite Y.finite

theorem deg_tensor : ℓ.deg (X.tensor Y) = R.rank P * ℓ.deg Y + ℓ.deg X * R.rank Q :=
  ℓ.delta_tensor X.finite Y.finite

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
