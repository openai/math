module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

/-!
# Real powers on gauge estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom

set_option autoImplicit false

public section

variable {G : Gauge} {a b : ℋ ℝ} {p : ℝ}

lemma rpow (h : G.Dom a b) (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b)) (hp : 0 ≤ p) :
    G.Dom (a ^ p) (b ^ p) := by
  obtain ⟨c, hc, hc'⟩ := h.factor
  obtain ⟨n, hn⟩ := exists_nat_gt p
  have hcn : G.Dom (c ^ n) 1 := by simpa using hc.pow n
  apply hcn.apply
  evt [hc', ha, hb] with hc ha hb
  have hc0 := zero_le_one.trans hc.1
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc a ^ p
    _ ≤ (c * b) ^ p := Real.rpow_le_rpow ha (by
      simpa [abs_of_nonneg ha, abs_of_nonneg hb] using hc.2) hp
    _ = _ := Real.mul_rpow hc0 hb
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hc.1 hn.le) (by positivity)

lemma rpow_comparable (h : G.Dom a b) (g : G.Dom b a)
    (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b)) (p : ℝ) :
    G.Dom (a ^ p) (b ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact rpow h ha hb hp
  have hp' := neg_nonneg.mpr hp
  have h' := rpow g hb ha hp'
  have g' := rpow h ha hb hp'
  rcases Ev.or_iff.mp (Ev.all (em (a ^ (-p) = 0))) with h0 | hn
  · apply Dom.zero.congr
    evt [h0, ha] with h0 ha
    rw [Real.rpow_neg ha, inv_eq_zero] at h0
    exact h0.symm
  refine ((h'.inv_real (g'.ne_of_ne hn)).congr ?_).congr_right ?_
  · exact ha.mono fun ha => by rw [Real.rpow_neg ha, inv_inv]
  · exact hb.mono fun hb => by rw [Real.rpow_neg hb, inv_inv]

lemma rpow_nonpos (h : G.Dom a b) (ha : Ev (0 < a)) (hb : Ev (0 ≤ b)) (hp : p ≤ 0) :
    G.Dom (b ^ p) (a ^ p) := by
  have h' := h.rpow (ha.mono fun h => h.le) hb (neg_nonneg.mpr hp)
  have hn : Ev (a ^ (-p) ≠ 0) := ha.mono fun h => by positivity
  refine ((h'.inv_real hn).congr ?_).congr_right ?_
  · exact hb.mono fun hb => by rw [Real.rpow_neg hb, inv_inv]
  · exact ha.mono fun ha => by rw [Real.rpow_neg ha.le, inv_inv]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom
