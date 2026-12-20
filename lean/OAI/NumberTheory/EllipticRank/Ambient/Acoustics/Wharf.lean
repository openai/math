module

public import OAI.NumberTheory.EllipticRank.Gate.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits

namespace Wharf
open Real

variable (d : Gate.Dial)

lemma bound : 0 < d.eps ∧ d.eps ≤ (d.n : ℝ)⁻¹^100 := by
  exact ⟨d.eps_pos,by
    lcash [d.eps_s,d.n_H,d.H_s,d.s_pos,d.n_large]⟩

lemma small : d.eps ≤ 1/4 := by lcash [bound d,d.n_large]

lemma beat : (d.N*((d.n : ℝ)*d.N+1)) * d.eps ≤ 1 := by
  have u : (d.n:ℝ) * d.N + 1 ≤ (d.n:ℝ)^3 := by
    have le : (d.N:ℝ) ≤ d.n := by lcash only [d.N_large,d.N_n]
    lcash only [le,d.n_large]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (by positivity)) d.eps_pos.le)
  lcash only [bound d,d.N_large,d.N_n]

lemma room : d.N + 7 + (d.N:ℝ)^2 + d.n * (d.N * (d.N * (2*(d.N:ℝ)⁻¹^100))) ≤
    d.n * (d.N:ℝ)⁻¹^10 := by
  have a : d.N + 7 + (d.N:ℝ)^2 ≤ (d.N:ℝ)^3 := by lcash only [d.N_large]
  have b : (d.N:ℝ)^3 ≤ d.n * (d.N:ℝ)⁻¹^10 / 2 := by
    lcash only [d.N_large,d.N_n]
  apply (add_le_add (a.trans b)
    (show _ ≤ d.n * (d.N:ℝ)⁻¹^10 / 2 from ?_)).trans_eq
  · ring
  · lcash only [d.N_large,d.N_n]

lemma wage : 100 * exp (-((d.N:ℝ)^2)) ≤
    d.eps^2 / (1+d.eps^2) * d.eps^101 := by
  have a : 200 * log d.eps⁻¹ ≤ (d.N:ℝ)^2 := by
    lcash [d.eps_N,d.N_large]
  have b : exp (-((d.N:ℝ)^2)) ≤ d.eps^200 := by lcash [a,d.eps_pos]
  lcash [b,d.eps_pos,small d]

end Wharf

end OAI.NumberTheory.EllipticRank.Casting
