module

public import OAI.NumberTheory.Beal.Edwards.Spec
public import OAI.NumberTheory.Beal.ReducedPowers
public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Height reduction to the `Bad` predicate (see Form, Spec)

We invoke the cyclic inequalities in their D6 and D12 interface forms.
When T (the cube) is among the largest terms, D12 is very effective.
When it is very small, D6 is effective with the fifth power as short and
fourth as long.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

open Real

lemma log_close {M B : ℕ} (m : 0 < (M:ℝ)) (b : 0 < (B:ℝ)) (h : 31*M ≤ 32*B) :
    log M ≤ log B + 1/31 := by
  have hh : (M:ℝ)/B ≤ 32/31 := by
    have : 31*(M:ℝ) ≤ 32*B := by exact_mod_cast h
    apply (div_le_iff₀ b).mpr
    linarith only [this]
  have l := log_le_sub_one_of_pos (div_pos m b)
  rw [log_div m.ne' b.ne'] at l
  linarith only [hh,l]

set_option exponentiation.threshold 300

lemma bound (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) {T N Q : ℕ}
    (h : PrimitiveSum T N Q) (t : Full 3 T) (n : Full 4 N) (q : Full 5 Q) :
    max T (max N Q) ≤ 2^270 := by
  let M := max T (max N Q)
  have hT : 0 < (T:ℝ) := by exact_mod_cast h.a_pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.b_pos
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast h.c_pos
  have hM : 0 < (M:ℝ) := by
    exact_mod_cast h.a_pos.trans_le (le_max_left T (max N Q))
  by_contra! big
  have hi : 187 < log M := by
    have bigger : (2:ℝ)^270 < M := by exact_mod_cast big
    have l := log_lt_log (by positivity) bigger
    rw [log_pow, Nat.cast_ofNat] at l
    linarith only [l, log_two_gt_d9]
  rcases le_total M (32*T) with large | small
  · have gain := d12.bound h t n (q.mono (by decide))
      (show 60 ≤ log M by linarith only [hi])
    have lT : log M ≤ 5*log 2 + log T := by
      have lh : (M:ℝ) ≤ 2^5 * T := by exact_mod_cast large
      have l := log_le_log hM lh
      rwa [log_mul (by positivity) hT.ne', log_pow, Nat.cast_ofNat] at l

    have ls : log (sqrt N + sqrt Q) ≤ log 2 + log M / 2 := by
      have s : sqrt N + sqrt Q ≤ 2 * sqrt M := by
        rw [two_mul]
        apply add_le_add <;> apply sqrt_le_sqrt <;> exact_mod_cast (by omega)
      have l := log_le_log (by positivity) s
      rwa [log_mul (by norm_num) (by positivity), log_sqrt hM.le] at l
    linarith only [lT, ls, gain, hi, log_two_lt_d9]
  · have gain := d6.bound h.cba .five .four q n t
    have mx : logHt Q N T = log M := by
      unfold logHt
      rw [show max Q (max N T) = M by omega]
    rw [mx, max_eq_left (by linarith only [hi] : 10 ≤ log M / 3)] at gain
    have hh := h.eqn
    have nclose := log_close hM hN (by omega)
    have qclose := log_close hM hQ (by omega)
    linarith only [gain, nclose, qclose, hi]

public theorem via_bad (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve)
    (contra : ∀ z y, ¬Bad z y) :
    Exclude 3 4 5 := by
  intro a b c h
  have base_pos {a k : ℕ} (k0 : k ≠ 0) (hp : 0 < a^k) : 0 < a := by
    cases a
    · rw [zero_pow k0] at hp; exact hp
    · omega
  have pa := base_pos (by decide) h.a_pos
  have pb := base_pos (by decide) h.b_pos
  have pc := base_pos (by decide) h.c_pos
  obtain ⟨z,y,hz,hy,eqn⟩ : ∃ z y : ℤ, z.natAbs = c ∧ y.natAbs = a ∧
      z^5 + y^3 + (b:ℤ)^4 = 0 := by
    rcases h.eqn with ha|hb|hc
    · have e : (a:ℤ)^3 = (b:ℤ)^4 + (c:ℤ)^5 := by exact_mod_cast ha
      exact ⟨c,-(a:ℤ), by simp, by simp, by linarith only [e]⟩
    · have e : (b:ℤ)^4 = (a:ℤ)^3 + (c:ℤ)^5 := by exact_mod_cast hb
      exact ⟨-(c:ℤ),-(a:ℤ), by simp, by simp, by linarith only [e]⟩
    · have e : (c:ℤ)^5 = (a:ℤ)^3 + (b:ℤ)^4 := by exact_mod_cast hc
      exact ⟨-(c:ℤ),a, by simp, by simp, by linarith only [e]⟩

  apply contra z y
  constructor
  · exact Int.natAbs_pos.mp (hz.symm ▸ pc)
  · exact Int.natAbs_pos.mp (hy.symm ▸ pa)
  · change z.natAbs.Coprime y.natAbs
    rw [hz,hy]
    exact Nat.Coprime.of_dvd (dvd_pow_self _ (by decide))
      (dvd_pow_self _ (by decide)) h.ac.symm
  · simp only [height, hz, hy]
    apply le_trans _ (bound d6 d12 h (Full.pow pa 3) (Full.pow pb 4) (Full.pow pc 5))
    exact max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
  · exact ⟨b,pb,eqn⟩

end OAI.NumberTheory.Beal.Edwards
