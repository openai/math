module

public import OAI.NumberTheory.Langlands.HadamardAPI
import OAI.NumberTheory.Langlands.MerUnits.HadamardGrowth
import OAI.NumberTheory.Langlands.MerUnits.HadamardZeroFree
import OAI.NumberTheory.Langlands.MerUnits.HadamardReal
import OAI.NumberTheory.Langlands.Canonical
import OAI.NumberTheory.Langlands.MerLogDeriv
import OAI.NumberTheory.Langlands.MerUnits.OrderAlgebra

/-!
# Hadamard formula: conclusion
-/

public section
noncomputable section

namespace OAI.Analysis.Langlands

open NumberTheory.Langlands

open MerUnits

private theorem formula {f : MerUnits} (hf : f.QuotOrderOne)
    {s t : ℂ} (hs : f s ≠ 0) (ht : f t ≠ 0) :
    HasSum (fun z : ℂ ↦ (f.ord z : ℂ) * ((s - z)⁻¹ - (t - z)⁻¹))
      (logDeriv f s - logDeriv f t) := by
  obtain ⟨g,hg,ho,h⟩ := canonicalProductTheorem (goodCount_of_quot hf)
  let u := f / g
  have hu (z) : u.ord z = 0 := by simp [u, ho]
  have hc := (hf.div hg).logDeriv_const hu s t
  have he (z) (hz : f.ord z = 0) :
      logDeriv f z = logDeriv u z + logDeriv g z :=
    (congrArg (fun v : MerUnits ↦ logDeriv v z) (show f = u*g from (div_mul_cancel ..).symm)).trans
      (MerUnits.logDeriv_mul ((ord_eq_zero_iff _ _).mp (hu z))
        ((ord_eq_zero_iff _ _).mp (by rw [ho, hz])))
  rw [← ord_eq_zero_iff] at hs ht
  change logDeriv u s = logDeriv u t at hc
  rw [he s hs, he t ht, hc, add_sub_add_left_eq_sub]
  exact h s t hs ht

theorem hadamard : Hadamard where
  entireOrderOne h := entireOrderOne_of_quot h
  goodCount h := goodCount_of_quot h
  hasSum_logDeriv_sub h := formula h
  hasSum_logDeriv_re {_} h {_} hs {ε} he {_} hb :=
    real_formula_of_sub (formula h) (ε := ε) (c := 1) (by simpa using he)
      (fun z hz ↦ (le_abs_self _).trans (hb z hz)) hs

end OAI.Analysis.Langlands
