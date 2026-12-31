module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure

/-!
# Window passage laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

attribute [local instance] Arith.GoodModelAPI.proved

theorem windowAPI : WindowAPI where
  laws {_ _ _ _ _ _ _} r {_ _} k _ _ :=
    ⟨r.win_top k, r.win_bot k, r.win_inf k, r.win_sup k,
    r.tendsto_len_win k, r.win_mono k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
