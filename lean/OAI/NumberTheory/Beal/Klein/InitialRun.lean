module

public import OAI.NumberTheory.Beal.Klein.InitialScan
import OAI.NumberTheory.Beal.Tactic.InlineNat

/-! Kernel evaluation of the local checker in `Klein/InitialScan.lean`. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

noncomputable def fast : Config → Bool :=
  inline_nat [Config.survey, vectors, Config.relevant, tensor] Config.check

theorem same : fast = Config.check := by inline_nat_rfl

set_option maxHeartbeats 100000000 in
public theorem checked : Checked := by
  unfold Checked
  rw [← same]
  decide +kernel

end OAI.NumberTheory.Beal.Klein.Initial
