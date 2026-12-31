module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Compass
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.HighTrip
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Tiny travel
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}

lemma tiny (tr : Trip) {b : ℝ} (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Tendsto f tr.u.f atTop)
    (band : ∀ i p, p ∈ (tr.w i).s →
      f i ≤ logPrime p ∧ (tr.w i).d p = b * (logPrime p / (p : ℕ))) :
    tr.Tiny := by
  refine ⟨fun i => b * (2 / Real.exp (f i / 2)), fun i => by positivity, ?_, ?_⟩
  · have h : Tendsto (fun i => f i / 2) tr.u.f atTop := hf.atTop_div_const (by norm_num)
    simpa using (tendsto_const_nhds (x := b)).mul (tendsto_const_nhds.div_atTop
      (Real.tendsto_exp_atTop.comp h) (a := (2 : ℝ)))
  · intro i p hp
    obtain ⟨a, eq⟩ := band i p hp
    rw [eq, ← exp_logPrime]
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2
    nth_rw 2 [show logPrime p = logPrime p / 2 + logPrime p / 2 by ring]
    rw [Real.exp_add, ← mul_assoc]
    gcongr
    linarith [Real.add_one_le_exp (logPrime p / 2)]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
