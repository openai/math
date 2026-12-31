module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.RankLimit

/-! # Ultralimit on windows in an arithmetic passage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

variable [GoodModelAPI]
variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  (q : Bridge p A B) (a b : ℝ)

def winRank :
    RankLimit U (fun i ↦ Sb ((v i).reduce a b (A i).obj)) 1 (Sb (w.reduce a b B.obj)) where
  toFun := br.win q a b
  map_sup' := br.win_sup q
  map_inf' := br.win_inf q
  map_top' := br.win_top q
  map_bot' := br.win_bot q
  nonneg := Filter.Eventually.of_forall (fun _ ↦ zero_le_one)
  tendsto_rk' x := by
    simp only [Pi.one_apply,one_mul]
    exact br.tendsto_deg_win q x

@[simp] theorem winRank_apply (x) :
    br.winRank q a b x = br.win q a b x := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
