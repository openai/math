module

public import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Triangle and reverse triangle inequalities for calls on a convolution

Consequences of monotonicity and Lipschitz continuity of calls.
-/

public section

open MeasureTheory

namespace OAI.NumberTheory.BSD.Law

variable (m n : Law)

private theorem move_call (x y : ℝ) : m.call x ≤ max (y-x) 0 * m.mass + m.call y := by
  rcases le_total y x with h|h
  · cash only [h, m.call_anti h]
  · cash only [h, m.call_lip x y]

theorem call_mul_add_le (a b) :
    (m * n).call (a + b) ≤ m.call a * n.mass + m.mass * n.call b := by
  rw [call_mul]
  calc
    _ ≤ ∫ x, (max (x - a) 0 * n.mass + n.call b) ∂m.μ := by
      refine integral_mono (call_mul_int ..)
        (((m.call_int a).mul_const _).add (integrable_const _)) fun x => ?_
      simpa only [show b - (a + b - x) = x - a by abel] using move_call n (a + b - x) b
    _ = _ := by
      rw [integral_add ((m.call_int a).mul_const _) (integrable_const _),
        integral_mul_const, integral_const]
      rfl

theorem sub_le_call_mul_add (a b) :
    m.mass * n.call b - m.put a * n.mass ≤ (m * n).call (a + b) := by
  calc
    _ = ∫ x, (n.call b - max (a - x) 0 * n.mass) ∂m.μ := by
      rw [integral_sub (integrable_const _) ((m.put_int a).mul_const _),
        integral_mul_const, integral_const]
      rfl
    _ ≤ _ := by
      rw [call_mul]
      refine integral_mono ((integrable_const _).sub ((m.put_int a).mul_const _))
        (call_mul_int ..) fun x => sub_le_iff_le_add'.mpr ?_
      simpa only [show a + b - x - b = a - x by abel] using move_call n b (a + b - x)

theorem put_mul_add_le (a b) :
    (m * n).put (a + b) ≤ m.put a * n.mass + m.mass * n.put b := by
  rw [put_eq, put_eq, put_eq, mean_mul, mass_mul]
  cash only [m.call_mul_add_le n a b]

theorem sub_le_put_mul_add (a b) :
    m.mass * n.put b - m.call a * n.mass ≤ (m * n).put (a + b) := by
  rw [put_eq, put_eq, mean_mul, mass_mul, ← sub_nonneg]
  have h := m.sub_le_call_mul_add n a b
  rw [put_eq] at h
  cash only [h]

theorem absMean_mul_le :
    (m * n).absMean ≤ m.absMean * n.mass + m.mass * n.absMean := by
  have hc := m.call_mul_add_le n 0 0
  have hp := m.put_mul_add_le n 0 0
  rw [zero_add] at hc hp
  rw [absMean_eq, absMean_eq, absMean_eq]
  cash only [hc, hp]

theorem abs_sub_call_mul_le (b) :
    |(m * n).call b - m.mass * n.call b| ≤ m.absMean * n.mass := by
  have h := m.call_mul_add_le n 0 b
  have k := m.sub_le_call_mul_add n 0 b
  rw [zero_add] at h k
  rw [absMean_eq]
  cash only [h, k, m.call_nonneg 0, m.put_nonneg 0, n.mass_nonneg]

theorem abs_sub_put_mul_le (b) :
    |(m * n).put b - m.mass * n.put b| ≤ m.absMean * n.mass := by
  have h := m.put_mul_add_le n 0 b
  have k := m.sub_le_put_mul_add n 0 b
  rw [zero_add] at h k
  rw [absMean_eq]
  cash only [h, k, m.call_nonneg 0, m.put_nonneg 0, n.mass_nonneg]

theorem abs_sub_absMean_mul_le :
    |(m * n).absMean - m.mass * n.absMean| ≤ m.absMean * n.mass := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add.mpr (m.absMean_mul_le n)
  · have h := m.sub_le_call_mul_add n 0 0
    have k := m.sub_le_put_mul_add n 0 0
    rw [zero_add] at h k
    rw [absMean_eq, absMean_eq, absMean_eq]
    cash only [h, k]

end OAI.NumberTheory.BSD.Law
