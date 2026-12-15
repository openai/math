module

public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.Degree.DegreeBound

set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real

public theorem ScaledModel.rate {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    Degree.Rate L.u L.lab L.b := by
  have ht := L.tendsto_bt.mul_const (-log (v.abv v.resPrime.val))
  obtain ⟨C,hC⟩ := exists_gt (κ * (-log (v.abv v.resPrime.val)))
  have hp : 0 < v.abv v.resPrime.val :=
    v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)
  refine ⟨L.tendsto_b, C, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds hC)] with i hi
  rw [← map_natCast L.emb, L.av_emb, log_rpow hp, ← mul_neg, ← mul_assoc]
  exact hi

end OAI.NumberTheory.Beal
