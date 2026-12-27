module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.Pad

/-! Homogeneous padding and switch costs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

private lemma rescale {z : ℝ} (hz : 0 < z) (p : P2.Seam) (d : ℝ) :
    (z*d)⁻¹ • z • p = d⁻¹ • p := by
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ hz.ne']

open P4.RibbonPads

namespace P2.Seam

/-- A (reverse) allowance cost for a seam and given forward allowance d>0.
Pairs themselves will be exposed separately. -/
def credit (p : Seam) (d : ℝ) : ℝ :=
  max 0 (d * (unitPair (d⁻¹ • p)).total.nu)

lemma credit_nonneg (p : Seam) (d) : 0 ≤ p.credit d := le_max_left ..

lemma credit_smul {z : ℝ} (hz : 0 < z) (p : Seam) (d) :
    (z • p).credit (z*d) = z * p.credit d := by
  unfold credit
  rw [rescale hz, mul_max_of_nonneg _ _ hz.le, mul_zero, mul_assoc]

end P2.Seam

namespace P4.Spoke
open P2

def reach (w : Spoke) : ℝ := max (-w.lo) w.hi + 1

/-- Pad in the packet of w with prescribed leaf mass d>0.
It is apart from w with a unit time gap. It may have a lower time tail,
but its times are bounded above by `stop`. -/
def pad (w : Spoke) (d : ℝ) : Seam :=
  d • unitPad (d⁻¹ • w.seam) w.reach

def stop (w : Spoke) (d : ℝ) : ℝ :=
  unitStop (d⁻¹ • w.seam) w.reach

namespace Zoom

variable {z : ℝ} {w w' : Spoke}

lemma reach (h : Zoom z w w') : w'.reach = w.reach := by
  unfold Spoke.reach; rw [h.lo, h.hi]

lemma pad (h : Zoom z w w') (d) : w'.pad (z*d) = z • w.pad d := by
  unfold Spoke.pad; rw [h.reach, h.seam, rescale h.pos, mul_smul]

lemma stop (h : Zoom z w w') (d) : w'.stop (z*d) = w.stop d := by
  unfold Spoke.stop; rw [h.reach, h.seam, rescale h.pos]

end Zoom

end P4.Spoke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
