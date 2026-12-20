module

public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke
-- Need file-local ChebAux.densityOne (the exported result only
-- states a consequence). Kept private to isolate this dependency.
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof

/-!
# Theta sums in log-prime windows
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C04.Theta
open ExtendedRiemannHypothesis.Primes Filter Finset Module Real
open ChebAux
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]

def term (g : Gal(K/ℚ)) (x : ℝ) (p : Nat.Primes) : ℝ :=
  (exp x)⁻¹ * (p.val : ℝ) * primeWeight g p

lemma limit_le (g : Gal(K/ℚ)) (a : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesLE (x+a), term g x p)
      atTop (𝓝 (exp a / finrank ℚ K)) := by
  obtain ⟨_, h⟩ := frobAnalytic K g
  have h' := (densityOne finrank_pos h).limit (exp_pos a)
  have ht := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_exp_atTop
  refine ((h'.comp ht).div_const _).congr fun x => ?_
  simp only [Function.comp_apply, sum_div]
  refine sum_congr ?_ fun p _ => ?_
  · ext p
    rw [mem_segment (by positivity), inv_mul_le_iff₀ (exp_pos _), mem_primesLE,
      ← exp_add, ← exp_logp, exp_le_exp]
  · have : (0:ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
    unfold term
    field_simp

lemma limit_oc (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b), term g x p)
      atTop (𝓝 (max (exp b - exp a) 0 / finrank ℚ K)) := by
  rcases le_total a b with h | h
  · rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr h)), sub_div]
    refine ((limit_le g b).sub (limit_le g a)).congr fun x => ?_
    exact (sum_sdiff_eq_sub fun _ hp =>
      mem_primesLE.mpr ((mem_primesLE.mp hp).trans (add_le_add_right h x))).symm
  · rw [max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr h)), zero_div]
    refine tendsto_const_nhds.congr fun x => ?_
    refine (sum_eq_zero fun p hp => ?_).symm
    obtain ⟨h₁, h₂⟩ := mem_primesOC.mp hp
    exact absurd h₁ (not_lt.mpr (h₂.trans (add_le_add_right h x)))

omit [IsGalois ℚ K] in
lemma nn (g : Gal(K/ℚ)) (x : ℝ) (p : Nat.Primes) : 0 ≤ term g x p :=
  mul_nonneg (by positivity) (primeWeight_nonneg ..)

omit [IsGalois ℚ K] in
lemma eq (g : Gal(K/ℚ)) (x : ℝ) (p : Nat.Primes) :
    mass g p * (logp p / exp x) = term g x p * (1 + 1 / (p.val - 1 : ℝ)) := by
  have : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have := sub_pos.mpr this
  unfold term primeWeight dLog RankCircuits.PNT.logp
  field_simp
  ring

public theorem theta (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b), mass g p * (logp p / exp x))
      atTop (𝓝 (max (exp b - exp a) 0 / finrank ℚ K)) := by
  have h : Tendsto (fun x => 1 + 2 / exp (x+a)) atTop (𝓝 1) := by
    have he := tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ a tendsto_id)
    simpa only [add_zero, Function.comp_apply, id_eq] using (he.const_div_atTop 2).const_add 1
  have hup := (limit_oc g a b).mul h
  rw [mul_one] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (limit_oc g a b) hup
  · refine fun x => sum_le_sum fun p _ => ?_
    have : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    rw [eq]
    exact le_mul_of_one_le_right (nn g x p)
      (le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr this.le)))
  · intro x
    dsimp only
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    rw [eq]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (nn g x p)
    have hp' : exp (x+a) < p.val := by
      rw [← exp_logp]
      exact exp_lt_exp.mpr (mem_primesOC.mp hp).1
    have : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    rw [div_le_div_iff₀ (by linarith only [this]) (exp_pos _)]
    linarith only [this, hp']

end OAI.NumberTheory.BSD.C04.Theta
