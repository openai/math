module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cancel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rotate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.RoseDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Twist


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames

open P4 Lambda SampleSeed Common

variable [HighOn] (B : Basin)

public theorem circle_power (n : ℕ) :
    (panel B.pool tate n).frame.key = (n+1) • (panel B.pool rose 0).frame.key := by
  induction n with
  | zero => rw [zero_add, one_smul, rotate]
  | succ n ih =>
    obtain ⟨Q, d, law⟩ := off B.pool (panel _ rose 0) (Rose.tether B)
    rw [panel_eq _ Q tate, ← rotate, ← shift _ _ d, law, ← panel_eq B.pool Q, ih,
      add_smul (n+1), one_smul, add_comm]

public theorem weight_key (Y : SampleSeed) (n : ℕ) (h : 0 < n)
    (hy : ∀ E, Y = ell E → E.HasPeer) :
    (panel B.pool Y n).frame.key = Y.w n • (panel B.pool rose 0).frame.key := by
  cases Y with
  | tate => exact circle_power B n
  | rose => exact (rotate _ n).trans (circle_power B n)
  | ell E =>
    obtain (_|n) := n
    · cases h
    rw [cancel B E n (hy E rfl), circle_power, circle_power, ← add_smul]
    exact congrArg (· • _) (by rw [w]; omega)

public theorem weight (Y : SampleSeed) (n : ℕ) (h : 0 < n)
    (hy : ∀ E, Y = ell E → E.HasPeer) :
    (panel B.pool Y n).frame.val = inc (Y.w n * B.degree (GS.Gm ℚ)) := by
  rw [Frame.val_eq_reduce, weight_key B Y n h hy, map_nsmul, rotate, panel_tate,
    ← Pool.charge_eq_reduce, ← Basin.lambda_eq, Basin.lambda_gm_summed,
    ← map_nsmul, nsmul_eq_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
