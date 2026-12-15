module

public import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import OAI.NumberTheory.Beal.Numerics

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Shape

lemma expense_six : six.expense 1 ≤ 3.002 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  beal_num

lemma valid_six : six.Valid 3 0.40026 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

lemma expense_four : four.expense 1 ≤ 2.020 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  beal_num

lemma expense_three : three.expense 1 ≤ 1.586 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  beal_num

lemma valid_four : four.Valid 4 0.54638 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

lemma valid_three : three.Valid 7 0.70260 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

lemma d_three : three.d = 3 := by simp [d, k, s, n]
lemma d_four : four.d = 4 := by simp [d, k, s, n]; norm_num
lemma d_six : six.d = 6 := by simp [d, k, s, n]; norm_num

end OAI.NumberTheory.Beal.Cyclic.Fiber
