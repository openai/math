module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving

open Bead P3 Real Filter

/-- Strict endpoint fit of legs over the slope band. -/
def Fits (J : Slope) (s t : Spec) : Prop :=
  s.lo + log J.hi < t.lo ∧ t.hi < s.hi + log J.lo

/-- Ready for decoding on this band: the target leg has room for a
retraction. -/
theorem spans (J : Slope) (h : J.hi < 1.01 * J.lo) (b : ℝ) :
    ∃ s t, Fits J s t ∧ b < t.leg.charge := by
  let x := log J.lo + log 1.05
  let y := log J.lo + log 1.2
  have hx : log J.hi < x := by
    rw [show x = log (J.lo * 1.05) from (log_mul J.pos.ne' (by norm_num)).symm]
    exact log_lt_log (J.pos.trans_le J.le) (by linarith [J.pos])
  have hy : y < log J.lo + log 1.3 :=
    add_lt_add_right (log_lt_log (by norm_num) (by norm_num)) _
  have ord : x < y :=
    add_lt_add_right (log_lt_log (by norm_num) (by norm_num)) _
  have r : 0 < log 1.3 := log_pos (by norm_num)
  have e : log 1.3 < log 2 := log_lt_log (by norm_num) (by norm_num)
  have grows : Tendsto (fun a => exp (a+y) - exp (a+x)) atTop atTop := by
    simp only [exp_add, ← mul_sub]
    exact tendsto_exp_atTop.atTop_mul_const (sub_pos.mpr (exp_strictMono ord))
  obtain ⟨a,ha⟩ := (grows.eventually (eventually_gt_atTop b)).exists
  let s : Spec := ⟨a,a + log 1.3,by linarith,by linarith⟩
  let t : Spec := ⟨a+x,a+y,by linarith,by linarith [log_le_log J.pos J.le]⟩
  refine ⟨s,t,⟨add_lt_add_right hx _,?_⟩,?_⟩
  · change a+y < a + log 1.3 + log J.lo
    linarith
  · rw [Spec.charge]
    exact ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
