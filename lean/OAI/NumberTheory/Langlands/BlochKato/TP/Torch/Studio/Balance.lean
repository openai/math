module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Tare
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-!
The product formula balances a flake.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter

private lemma flake_charge {F : LField} (b : F) (hb : b ≠ 0)
    (p : Place F →₀ ℝ) (h : ∀ v, p v = Real.log (v.abv b)) :
    Pin.charge p = 0 := by
  let r : ℝ := Module.finrank ℚ F
  have hr : r ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have e (v : Place F) :
      (modulus v.Comp (algebraMap F _ b) : ℝ) = Real.exp (r * (p v * v.weight)) := by
    have hm : r * (p v * v.weight) = absDegree v.Comp * p v := by
      change r * (p v * ((absDegree _ : ℝ) / r)) = _
      field_simp
    rw [coe_modulus, v.norm_algebraMap, hm, Real.exp_nat_mul, h,
      Real.exp_log (v.abv.pos hb)]
  have hpf := Place.product_formula_real hb
  simp_rw [e] at hpf
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := p.support)] at hpf
  · apply (mul_eq_zero.mp (show r * Pin.charge p = 0 from ?_)).resolve_left hr
    rw [← Real.exp_eq_one_iff, Pin.charge, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.mul_sum, Real.exp_sum]
    exact hpf
  · intro v hv
    refine Finsupp.mem_support_iff.mpr (fun h0 => hv ?_)
    simp [h0]

theorem balance : Balance where
  width_flake a := by
    obtain ⟨F,hF,h⟩ := ((over_eventually a).and (flake a).eventually_galois).exists
    obtain ⟨b,rfl⟩ := LField.mem_subfield.mp hF
    by_cases hb : b = 0
    · rw [hb,map_zero,show flake 0 = 0 from Voice.ext fun _ => by simp [flake_eq],map_zero]
    rw [h.width]
    refine flake_charge b hb _ fun v => ?_
    rw [Pin.down_apply, flake_eq, ← PinPoint.abv_place]
    simp

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
