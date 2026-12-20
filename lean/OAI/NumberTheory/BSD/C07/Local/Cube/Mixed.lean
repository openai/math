module

public import OAI.NumberTheory.BSD.C12.Test.Pos

/-! Pattern of a mixed pair on two axes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open scoped Quaternion

structure Mixed (x z : Axis) (p : ℝ) (c : ℍ) (Q : QPair) : Prop where
  diagX : Q.diag x.qrow = p
  diagZ : Q.diag z.qrow = 1
  off : Q x.qrow z.qrow = c

theorem Mixed.bound {x z : Axis} {p : ℝ} {c : ℍ} {Q : QPair}
    (h : Mixed x z p c Q) (hp : Q.Pos) : ‖c‖^2 ≤ p := by
  rw [← h.off]
  exact (hp.cauchy_schwarz ..).trans_eq (by rw [h.diagX, h.diagZ, mul_one])

end OAI.NumberTheory.BSD.C07.Local
