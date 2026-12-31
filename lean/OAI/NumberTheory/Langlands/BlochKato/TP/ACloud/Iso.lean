module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope

/-! Isomorphism invariance. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (A : ACloud E X) (B : ACloud E Y)

theorem fee_triangle (x : X) (r s) : A.fee x s ≤ A.fee x r + E.h (A.ball r) (A.ball s) := by
  unfold fee
  refine E.payBind le_rfl fun m h => ?_
  simp only [mul_smul]
  exact E.le_h h _

theorem automatic_modulus (f : A.tame →ₗ[E.R] B.tame)
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ x : A.tame, ∀ r : ℝ≥0, 0 < r →
      B.fee (f x) (K*r) ≤ A.fee x r + c := by
  obtain ⟨K,h⟩ := A.automatic B f 1 c hc
  refine ⟨K+1, by positivity, fun x r hr => ?_⟩
  rw [← B.fee_scale (f x) (inv_pos.mpr hr), ← A.map_act,
    mul_comm _ r, inv_mul_cancel_left₀ hr.ne', ← A.fee_scale x (inv_pos.mpr hr),
    inv_mul_cancel₀ hr.ne']
  exact (B.fee_anti _ le_self_add).trans (A.fee_map B f h _)

theorem rank_le_retract (f : A.tame →ₗ[E.R] B.tame) (g : B.tame →ₗ[E.R] A.tame)
    (id : Function.LeftInverse g f) : A.rank ≤ B.rank := by
  by_cases hf : B.rank = ∞
  · rw [hf]
    exact le_top
  obtain ⟨K,k,h⟩ := A.automatic_modulus B f zero_lt_one
  obtain ⟨M,m,j⟩ := B.automatic_modulus A g zero_lt_one
  let c := 1 + B.H (M*K) + 1
  have comp (r) (hr : 0 < r) : A.H r ≤ c + B.H r := by
    refine E.h_le.mpr fun x hx => ?_
    let u : A.tame := ⟨x,A.bounded hx⟩
    specialize j (f u) M⁻¹ (inv_pos.mpr m)
    rw [id u,mul_inv_cancel₀ m.ne'] at j
    have d := B.fee_triangle (f u) (K*r) M⁻¹
    rw [B.h_eq (inv_pos.mpr m),div_inv_eq_mul,mul_comm _ M,← mul_assoc] at d
    specialize h u r hr
    rw [A.fee_free hx, zero_add] at h
    refine j.trans ((add_le_add_left (d.trans (add_le_add h (B.H_mul _ _))) _).trans ?_)
    unfold c
    exact le_of_eq (by ac_rfl)
  have cn : c ≠ ∞ := by simp [c,B.H_fin hf]
  have t : Tendsto (fun b => c / .ofReal b) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div tendsto_const_nhds
      (Or.inr ENNReal.top_ne_zero) ENNReal.tendsto_ofReal_atTop (Or.inr cn)
  rw [← zero_add B.rank]
  refine le_of_tendsto_of_tendsto' A.tendsto_rank (t.add B.tendsto_rank) ?_
  intro b
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div (comp _ (amp_pos b)) le_rfl

theorem rank_congr (e : A.tame ≃ₗ[E.R] B.tame) : A.rank = B.rank :=
  le_antisymm (A.rank_le_retract B e.toLinearMap e.symm.toLinearMap e.left_inv)
    (B.rank_le_retract A e.symm.toLinearMap e.toLinearMap e.right_inv)

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
