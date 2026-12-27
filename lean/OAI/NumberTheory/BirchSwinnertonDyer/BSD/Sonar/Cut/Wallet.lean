module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paying for spectral tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open Real Filter
open scoped Topology

/-- Polynomial factors may be absorbed at slight exponential cost. -/
private lemma poly_absorb_nat (d : ℕ) {a b : ℝ} (h : b < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (x+1)^d * exp (-a*x) ≤ C * exp (-b*x) := by
  have h' := sub_pos.mpr h
  refine ⟨(d.factorial / (a-b)^d) * exp (a-b), by positivity, fun x hx => ?_⟩
  have p := pow_div_factorial_le_exp ((a-b)*(x+1)) (by positivity) d
  rw [div_le_iff₀ (by positivity), mul_pow, mul_comm, ← le_div_iff₀ (by positivity)] at p
  refine (mul_le_mul_of_nonneg_right p (exp_pos _).le).trans ?_
  rw [show (a-b)*(x+1) = (a-b) + (-b*x) - (-a*x) by ring, exp_sub, exp_add]
  apply le_of_eq
  field_simp

lemma poly_absorb (d : ℝ) {a b : ℝ} (h : b < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (x+1)^d * exp (-a*x) ≤ C * exp (-b*x) := by
  obtain ⟨C,hC,e⟩ := poly_absorb_nat ⌈d⌉₊ h
  refine ⟨C,hC,fun x hx => le_trans ?_ (e x hx)⟩
  rw [← Real.rpow_natCast]
  gcongr
  · linarith
  · exact Nat.le_ceil d

lemma summable_poly (d : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => (j+1:ℝ)^d * exp (-a*j)) := by
  obtain ⟨C,hC,e⟩ := poly_absorb d (half_lt_self ha)
  exact .of_nonneg_of_le (fun _ => by positivity) (fun _ => e _ (by positivity))
    ((summable_exp_nat_mul_of_ge (neg_neg_of_pos (half_pos ha)) (fun _ => le_rfl)).mul_left C)

def spend (d : ℝ) (p n : ℕ) : ℝ :=
  (n+1 : ℝ) ^ d * exp (-(n:ℝ) / (max p 2 : ℕ))

def wallet (d C : ℝ) (p n : ℕ) : ℝ :=
  C * ((max p 2 : ℕ) : ℝ) ^ (d+1) * spend d p n

lemma spend_nonneg (d : ℝ) (p n : ℕ) : 0 ≤ spend d p n := by unfold spend; positivity

lemma wallet_nonneg {d C : ℝ} {p n : ℕ} (hC : 0 ≤ C) : 0 ≤ wallet d C p n :=
  mul_nonneg (by positivity) (spend_nonneg ..)

lemma wallet_zero (d C : ℝ) (p : ℕ) :
    wallet d C p 0 = C * ((max p 2 : ℕ) : ℝ) ^ (d+1) := by simp [wallet, spend]

lemma wallet_two (d C : ℝ) (n : ℕ) :
    wallet d C 2 n = C * 2 ^ (d+1) * ((n+1 : ℝ)^d * exp (-(n:ℝ) / 2)) :=
  by norm_num [wallet, spend]

lemma summable_spend (d : ℝ) (p : ℕ) : Summable (spend d p) := by
  refine (summable_poly d (by positivity : 0 < (((max p 2 : ℕ) : ℝ))⁻¹)).congr ?_
  intro j; rw [spend, div_eq_mul_inv, neg_mul, neg_mul, mul_comm _ (_:ℝ)⁻¹]

lemma summable_wallet (d C : ℝ) (p : ℕ) : Summable (wallet d C p) :=
  (summable_spend d p).mul_left _

lemma wallet_tends (d C : ℝ) (p : ℕ) : Tendsto (wallet d C p) atTop (𝓝 0) :=
  (summable_wallet d C p).tendsto_atTop_zero

private lemma geometric {q : ℝ} (hq : 1 ≤ q) (s : Finset ℕ) :
    ∑ j ∈ s, exp (-(j:ℝ) / (2*q)) ≤ 3*q := by
  have h : 0 < q := by linarith
  let x := 1 / (2*q)
  have hx : 0 < x := by unfold x; positivity
  have hs : exp (-x) < 1 := by simpa
  have g := hasSum_geometric_of_lt_one (exp_pos _).le hs
  calc
    _ = ∑ j ∈ s, exp (-x)^j := Finset.sum_congr rfl (fun j _ => by
      rw [← exp_nat_mul]; unfold x; ring_nf)
    _ ≤ (1-exp (-x))⁻¹ := by
      rw [← g.tsum_eq]; exact g.summable.sum_le_tsum s (by intros; positivity)
    _ ≤ 2*q + 1 := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hs), exp_neg]
      field_simp
      have := add_one_le_exp x
      have : 2*q*x = 1 := by unfold x; field_simp
      nlinarith
    _ ≤ _ := by linarith

lemma can_spend {d D : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p n : ℕ) (s : Finset ℕ),
      ∑ j ∈ s, D * spend d p (n+j) ≤ wallet d C p n := by
  obtain ⟨K,hK,k⟩ := poly_absorb d (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨3*K*D, by positivity, fun p n s => ?_⟩
  let q : ℝ := ↑(max p 2)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (by omega : 1 ≤ max p 2)
  have h : 0 < q := by linarith
  calc
    _ ≤ K * D * q^d * spend d p n * ∑ j ∈ s, exp (-(j:ℝ) / (2*q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have e : (n:ℝ) + j + 1 ≤ q*((n:ℝ)+1) * ((j:ℝ)/q+1) := by
        field_simp; nlinarith
      rw [spend, spend, Nat.cast_add]; change D * (_ * exp (-((n:ℝ) + j) / q)) ≤ _
      rw [show -((n:ℝ)+j)/q = -n/q + -1*((j:ℝ)/q) by ring, exp_add]
      calc
        _ ≤ D * ((q*((n:ℝ)+1) * ((j:ℝ)/q+1))^d *
            (exp (-n/q) * exp (-1*((j:ℝ)/q)))) := by gcongr
        _ = D * q^d * spend d p n * (((j:ℝ)/q+1)^d * exp (-1*((j:ℝ)/q))) := by
          rw [mul_rpow (by positivity) (by positivity), mul_rpow h.le (by positivity)]
          unfold spend q
          ring
        _ ≤ D * q^d * spend d p n * (K * exp (-(1/2)*((j:ℝ)/q))) :=
          mul_le_mul_of_nonneg_left (k _ (by positivity))
            (mul_nonneg (by positivity) (spend_nonneg ..))
        _ = _ := by unfold spend q; ring_nf
    _ ≤ K * D * q^d * spend d p n * (3*q) := mul_le_mul_of_nonneg_left
      (geometric hq s) (mul_nonneg (by positivity) (spend_nonneg ..))
    _ = _ := by rw [wallet, rpow_add h, rpow_one]; unfold q; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
