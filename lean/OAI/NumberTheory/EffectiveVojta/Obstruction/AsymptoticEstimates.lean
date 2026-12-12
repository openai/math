module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.HelperAndTargetStacks
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.ScaleLogs
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

@[expose] public section

/-- Helpers: indices other than the target. -/
abbrev Helper (P : ProbeParameters) := {i : Fin P.σ.N // i ≠ P.star}

/-- Simulation modulus attached to a helper. -/
def modulus (P : ProbeParameters) (T : ℕ) (i : Helper P) : ℤ :=
  (P.prime i : ℤ) ^ P.prec T

/-- Helper probe log-size budget. -/
def helperHeight (P : ProbeParameters) (T : ℕ) : ℝ := exp (-160 * P.X) * (T * P.H)

/-- Late-stage estimates needed for transfer. -/
structure Stage.SizeEstimates {P : ProbeParameters} {T : ℕ} (d : Stage P T) : Prop where
  height : 2 ≤ T * P.H
  floor : 1 ≤ helperHeight P T
  supply : 5 * (T * P.H) ≤ log |(↑(∏ i, modulus P T i) : ℝ)|
  size : ∀ m : ℕ, 1 ≤ m → m ≤ P.σ.mstar →
    16 + 8 * log (Nat.card (Fin m × (Fin m → d.Index))) ≤ P.σ.zeta * (T * P.H)

end

variable (P : ProbeParameters)

public lemma H_pos : 0 < P.H := (Real.exp_pos _).trans_le P.H_lo

public lemma zeta_small : 2 * P.σ.zeta ≤ 1 := by
  rw [Scale.zeta, ← mul_div_assoc, mul_one, div_le_one P.σ.S_pos]
  exact le_trans (by norm_num) P.σ.hS

/-- Multiples of the helper budget are negligible on the target scale,
even at maximum test length. -/
public lemma helperHeight_small (T : ℕ) {m : ℕ} (hm : m ≤ P.σ.mstar) :
    m * (3 * helperHeight P T) ≤ P.σ.zeta * (T * P.H) / 4 := by
  scl unfold [helperHeight, Scale.zeta, ProbeParameters.X, Scale.B] only
    [hm, H_pos P, P.σ.mstar_le, P.σ.hn, P.σ.hS]

public lemma pairwise_modulus (T : ℕ) :
    Pairwise (fun i j => IsCoprime (modulus P T i) (modulus P T j)) := by
  intro i j hij
  exact ((Nat.coprime_primes (P.prime_prime _ i.2) (P.prime_prime _ j.2)).mpr
    (P.prime_distinct _ _ i.2 j.2 (Subtype.coe_injective.ne hij))).isCoprime.pow

private lemma count : card (Helper P) = P.σ.N - 1 := by
  change card {i // ¬ i = P.star} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

public lemma helper_nonempty : Nonempty (Helper P) := by
  rw [← Fintype.card_pos_iff, count]
  exact Nat.sub_pos_of_lt P.σ.N_gt_one

private lemma supply_factor :
    ∀ᶠ T : ℕ in atTop, 5 * T ≤ card (Helper P) * P.prec T * exp (-400 * P.X) := by
  rw [count]
  have hX : 1 ≤ P.X := P.σ.one_le_nB
  have hN : exp (1000 * P.X) ≤ P.σ.N := by
    rw [ProbeParameters.X, ← mul_assoc]
    exact Nat.le_ceil _
  scl unfold [ProbeParameters.prec] only [hX, hN]

private lemma supply :
    ∀ᶠ T : ℕ in atTop, 5 * (T * P.H) ≤ log |(↑(∏ i, modulus P T i) : ℝ)| := by
  filter_upwards [supply_factor P] with T hT
  have pos (i : Helper P) : 0 < (P.prime i : ℝ) := by
    exact_mod_cast (P.prime_prime _ i.2).pos
  rw [Int.cast_prod]
  simp only [modulus, Int.cast_pow, Int.cast_natCast]
  rw [abs_of_pos (Finset.prod_pos fun i _ => pow_pos (pos i) _),
    Real.log_prod (fun i _ => (pow_pos (pos i) _).ne'), ← mul_assoc]
  simp only [Real.log_pow]
  refine (mul_le_mul_of_nonneg_right hT (H_pos P).le).trans ?_
  rw [mul_assoc, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (P.prime_lo _ i.2) (Nat.cast_nonneg _)

private def degree (u v : ℕ) := 1 + 2 * u + 4 * (v * P.σ.n)

/-- Polynomial size of one stack. -/
private lemma size_index {T u v : ℕ} (hT : P.σ.N ≤ T) (d : Stage P T)
    (hr : card d.Row ≤ T ^ u) (hc : card d.Col ≤ T ^ u) (hd : card d.D ≤ T ^ v) :
    card d.Index ≤ T ^ degree P u v := by
  have ha : card d.Minus ≤ T ^ v :=
    (Nat.le_of_dvd Fintype.card_pos d.even_minus.dvd).trans hd
  have hb : card d.Plus ≤ T ^ v :=
    (Nat.le_of_dvd Fintype.card_pos d.even_plus.dvd).trans hd
  simp only [Stage.Index, Cost.StackBound.Shape, Stage.MLeg, Stage.DN, Stage.MinusN, Stage.PlusN,
    Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin]
  let W := (T ^ v) ^ P.σ.n
  calc
    _ ≤ W * (W * ((T * (W * T ^ u)) * W)) * T ^ u := by unfold W; gcongr
    _ = _ := by
      rw [degree, mul_comm 2 u, mul_comm 4]
      simp only [pow_add, pow_mul, pow_one]
      unfold W
      ring

private lemma log_budget (e : ℕ) :
    ∀ᶠ T : ℕ in atTop, 16 + 8 * (e * log T) ≤ P.σ.zeta * (T * P.H) := by
  scl only [P.σ.zeta_pos, H_pos P]

private lemma baseline :
    ∀ᶠ T : ℕ in atTop, 2 ≤ T * P.H ∧ 1 ≤ helperHeight P T := by
  scl unfold [helperHeight] only [H_pos P]

/-- All late-stage estimates hold at once, uniformly in the data of a stage
subject to polynomial dimension bounds. -/
public theorem eventually_sizeEstimates (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : Stage P T,
      card d.Row ≤ T ^ u → card d.Col ≤ T ^ u → card d.D ≤ T ^ v → d.SizeEstimates := by
  filter_upwards [baseline P, supply P, eventually_ge_atTop P.σ.N,
    eventually_ge_atTop P.σ.mstar, log_budget P (1 + degree P u v * P.σ.mstar)] with
    T base supplyT hT hT' budget d hr hc hd
  refine ⟨base.1, base.2, supplyT, ?_⟩
  intro m hm hm'
  let : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  rw [← Real.log_pow] at budget
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) ?_) (by norm_num)) _) budget
  rw [← Nat.cast_pow, Nat.cast_le]
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul (hm'.trans hT') (le_trans
    (pow_le_pow_right₀ Fintype.card_pos hm')
    (Nat.pow_le_pow_left (size_index P hT d hr hc hd) _))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
