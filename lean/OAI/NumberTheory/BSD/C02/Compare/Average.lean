module

public import OAI.NumberTheory.BSD.C02.Compare.Bench
public import OAI.NumberTheory.BSD.C02.Transfer.Mean

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

def Bench.placeMean (B : Bench) : RankCircuits.Mean B.V where
  avg f := (∑ v, B.wt v * f v) / B.W
  const c := by
    rw [← Finset.sum_mul]
    exact mul_div_cancel_left₀ _ B.W_pos.ne'
  add f g := by simp only [mul_add, Finset.sum_add_distrib, add_div]
  const_mul c f := by simp only [mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  mono _ _ h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (B.wt_pos _).le) B.W_pos.le

def Run.allMean {B : Bench} (R : Run B) : RankCircuits.Mean R.All :=
  B.placeMean.bindSigma R.mean

theorem Run.allMean_avg {B : Bench} (R : Run B) (f : R.All → ℝ) :
    R.allMean.avg f =
      (∑ v, B.wt v * (R.mean v).avg (fun s => f ⟨v, s⟩)) / B.W :=
  rfl

end OAI.NumberTheory.BSD.C02
