module
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Wake

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

namespace Drift.Movie
open ScaleSeq Igneous Disk Curve
set_option synthInstance.maxSize 4096
variable {V : Disk scl} {T : Type} [AddCommGroup T]
variable (q : Movie V T)

def widthWeight (k : ℕˢ) : scl.R := 1 + scl.res (min (k:ℝˢ) kTop) * (200 * R⁻¹)

private theorem count_ok (k : ℕˢ) :
    0 ≤ (k:ℝˢ) := by standardize; positivity

private theorem weight_ok (k : ℕˢ) : 1 ≤ widthWeight k ∧ widthWeight k ≤ 2 := by
  have : 0 ≤ scl.res (min (k:ℝˢ) kTop) := by
    rtrop [count_ok k,bounds]
  unfold widthWeight
  constructor
  · cash
  · rtrop [bounds, count_ok k]

@[legal] theorem legal_weight : Legal widthWeight := by
  have : Legal (fun k : ℕˢ => scl.res (min (k:ℝˢ) kTop)) :=
    Scale.legal_res_of_mod (by legal) (fun k => by trop [bounds, count_ok k])
  unfold widthWeight; legal

theorem weight_step (k : ℕˢ) (hk : k < kTop) :
    (1+100*R⁻¹)*widthWeight k ≤ widthWeight (k+1) := by
  have e : widthWeight (k+1) = widthWeight k + 200*R⁻¹ := by
    have m : scl.Mod (k:ℝˢ) := mod_below mod_top hk.le
    unfold widthWeight
    rw [min_eq_left (by standardize with hk; exact_mod_cast hk),
      min_eq_left (by standardize with hk; exact_mod_cast hk.le),
      hnatCast_add,hnatCast_one,Scale.res_add m scl.mod_one,Scale.res_one]
    ring
  cash only [e,weight_ok k]

/-- Final defect in mesh units is suppressed by the total dyadic
dilation (squared) relative to the original mesh squared cost. -/
theorem accel :
    q.step endTime 0 ≤ 2 * q.e 0 0 * shrinkBy kTop ^ 2 := by
  let f k := widthWeight k * (q.bag (slot k) k * shrinkBy k ^ 4)
  have h : f 0 ≤ f kTop := by
    refine Legal.ascend (by unfold f; legal) mod_top ?_
    intro k hk
    obtain ⟨s,p,e⟩ := has_root _ (q.bag_nn (slot (k+1)) (k+1) (by cash))
    have j := q.refine k hk p e.ge
    unfold f; rw [← shrink_step k hk.le, ← e]
    calc
      _ = widthWeight k * (16 * q.bag (slot k) k * shrinkBy (k+1)^4) := by ring
      _ ≤ widthWeight k * ((1+100*R⁻¹)*s^2*shrinkBy (k+1)^4) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right j (by positivity)) (by cash [weight_ok k])
      _ = (1+100*R⁻¹)*widthWeight k * (s^2*shrinkBy (k+1)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (weight_step k hk) (by positivity)

  have init : q.bag 0 kTop ≤ q.e 0 kTop + q.gap 0 kTop := by
    have s : q.step 0 kTop ≤ q.e 0 kTop := by unfold step; cash
    unfold bag
    cash only [q.gap_nn 0 kTop le_rfl,s,show 1 ≤ R^12 by rtrop [bounds]]
  have bound : q.bag 0 kTop * shrinkBy kTop ^ 4 ≤ q.e 0 0 * shrinkBy kTop ^ 2 := by
    have g := q.gap_eq 0 kTop
    unfold energy at g
    rw [shrink_zero,one_pow,mul_one] at g
    linear_combination shrinkBy kTop^4 * init - shrinkBy kTop^2 * g
  unfold f at h
  rw [shrink_zero,one_pow,mul_one,
    show slot 0 = endTime by unfold slot endTime; standardize; simp,
    show slot kTop = 0 by unfold slot; standardize; simp] at h
  cash only [h,bound,q.bag_nn 0 kTop le_rfl,weight_ok 0,weight_ok kTop,
    q.bag_nn endTime 0 (by cash),q.bag_step endTime 0]

end Drift.Movie
end OAI.NumberTheory.RankCircuits.Ramp
