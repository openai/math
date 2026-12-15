module

public import OAI.NumberTheory.Beal.Cyclic.RationalBounds
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

namespace Fiber

variable {F : Fiber} {T U V m u v : ℕ} {r j : ℝ}

private def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma ν_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ ν p U :=
  Nat.cast_nonneg _

private lemma ν_order (p : Nat.Primes) (full : Full u U) :
    ν p U = 0 ∨ (u : ℝ) ≤ ν p U := by
  by_cases hd : p.val ∣ U
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [ν, Nat.factorization_eq_zero_of_not_dvd hd]

private lemma ν_min (p : Nat.Primes) (h : PrimitiveSum T U V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma pays_int (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Full u U) (nn : 0 ≤ r) (rate : 1 ≤ r*u + u / F.d) :
    F.Pays (X : PadicAlgCl p.val) (ν p U) (r * ν p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨ν_nonneg p U, one, ?_⟩
  rcases ν_order p full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · have := F.d_pos
    exact one.mono (sub_le_sub_left (rate.trans (by gcongr)) _)

private lemma signed (h : PrimitiveSum T U V) (full : Full m T) (hm : 2 ≤ m) :
    ∃ X Y : ℤ, X.natAbs = U ∧ Y.natAbs = V ∧ X - Y = T ∧ X ≠ -Y := by
  have ne : U ≠ V := by
    rintro rfl
    have u : U = 1 := by simpa using h.bc
    have t : T = 2 := by have := h.eqn; have := h.a_pos; omega
    rw [t] at full
    have lo := hm.trans (full 2 Nat.prime_two (dvd_refl _))
    simp [Nat.prime_two.factorization] at lo
  rcases h.eqn with e | e | e
  · exact ⟨U, -(V:ℤ), by omega⟩
  · exact ⟨U, V, by omega⟩
  · exact ⟨-(U:ℤ), -(V:ℤ), by omega⟩

private lemma on_PrimSum (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full m T) (fU : Full u U) (fV : Full v V)
    (good : F.Valid m j) (nn : 0 ≤ r)
    (rateU : 1 ≤ r*u + u / F.d) (rateV : F.d ≤ v)
    {A : ℝ} (big : 9 ≤ A)
    (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j * log T - r * log U ≤ A + F.expense 1 := by
  have m3 : 3 ≤ m := by exact_mod_cast good.min_three
  obtain ⟨X,Y,absX,absY,diff,opp⟩ := signed h fT (by omega)
  have fam : F.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by have := h.b_pos; omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by have := h.c_pos; omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by have := h.a_pos; omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun _ _ => by exact_mod_cast opp, by simp⟩
  rw [← Fintype.card_unit]
  refine bound global good fam
    (((HasPrimeSum.factorization T).const_mul j).sub
      ((HasPrimeSum.factorization U).const_mul r)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    have inp : F.Input m j (X : PadicAlgCl p.val) Y (j * ν p T - r * ν p U) := by
      have tax := mul_nonneg nn (ν_nonneg p U)
      refine .mk (pays_int p h.b_pos absX fU nn rateU) ?_ (ν_min p h) ?_
        (ν_order p fT) tax le_rfl
      · exact (pays_int p h.c_pos absY fV (le_refl 0)
          (by simpa using (one_le_div F.d_pos).mpr rateV)).mono (by simpa using tax)
      · rw [← Int.cast_sub, diff, Int.cast_natCast, ν, Nat.factorization_def _ p.property]
        exact .natCast h.a_pos.ne'
    exact ⟨fun _ => _, fun _ => inp, by simp [ν]⟩

private lemma c6 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 3 T) (fU : Full 5 U) (fV : Full 6 V) :
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30 := by
  let A := log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3))
  change _ ≤ A + _ + _
  rcases le_total 9 A with big | small
  · have g : six.Valid (3 : ℕ) 0.40026 := by exact_mod_cast valid_six
    have b := on_PrimSum global h fT fU fV g
      (show (0:ℝ) ≤ 1/30 from by norm_num)
      (by norm_num [d_six]) (by norm_num [d_six]) big
      (by rw [show 2 / six.d = 1/3 by norm_num [d_six]])
    linarith only [b, expense_six]
  · have tp := h.a_pos
    have a : (1/3)*log T ≤ A := by
      rw [← log_rpow (by positivity : 0 < (T : ℝ))]
      refine log_le_log (by positivity) (le_trans ?_
        (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)))
      gcongr
      exact_mod_cast h.a_le
    linarith only [a,small, log_natCast_nonneg U]

private lemma bitlog {n : ℕ} (h : 2^n ≤ T) : n * log 2 ≤ log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private lemma c4 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) :
    T < 2^74 := by
  by_contra! ge
  have low : 74 * log 2 ≤ log T := by exact_mod_cast bitlog ge
  have g : four.Valid (4 : ℕ) 0.54638 := by exact_mod_cast valid_four
  have tp := h.a_pos
  have up := h.b_pos
  have big : 9 ≤ (log 2 + log T)/2 := by linarith only [low,log_two_gt_d9]
  have top : log ((U : ℝ) ^ (2/four.d) + (V : ℝ) ^ (2/four.d))
      ≤ (log 2 + log T)/2 := by
    rw [show 2/four.d = 1/2 by norm_num [d_four], ← sqrt_eq_rpow,
      ← sqrt_eq_rpow, ← log_mul (by norm_num) (by positivity),
      ← log_sqrt (by positivity), eq, Nat.cast_add]
    refine log_le_log (by positivity) (le_sqrt_of_sq_le ?_)
    linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]
  have b := on_PrimSum global h fT fU fV g le_rfl
    (by norm_num [d_four]) (by norm_num [d_four]) big top
  linarith only [b, expense_four, low, log_two_gt_d9]

private lemma c3 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 7 T) (fU : Full 3 U) (fV : Full 3 V)
    (le : max U V ≤ 2*T) :
    max T (max U V) < 2^112 := by
  by_contra! ge
  have tp := h.a_pos
  have up := h.b_pos
  have low : 112 * log 2 ≤ log 2 + log T := by
    have l := bitlog (show 2^112 ≤ 2*T from ge.trans (max_le (by omega) le))
    push_cast at l
    rwa [log_mul (by norm_num) (by positivity)] at l
  have big : 9 ≤ log 2 + (2/3)*(log 2 + log T) := by
    linarith only [low,log_two_gt_d9]
  have top : log ((U : ℝ) ^ (2/three.d) + (V : ℝ) ^ (2/three.d))
      ≤ log 2 + (2/3)*(log 2 + log T) := by
    rw [d_three, ← log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (T:ℝ)≠0),
      ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    rw [two_mul]
    obtain ⟨u,v⟩ := max_le_iff.mp le
    gcongr
    · exact_mod_cast u
    · exact_mod_cast v
  have g : three.Valid (7 : ℕ) 0.70260 := by exact_mod_cast valid_three
  have b := on_PrimSum global h fT fU fV g le_rfl
    (by norm_num [d_three]) (by norm_num [d_three]) big top
  linarith only [b, expense_three, low, log_two_gt_d9]

end Fiber

public theorem rationalBounds (global : Global Shape.Local) : RationalBounds where
  c4_lt h fT fU fV := by
    rcases h.eqn with e|e|e
    · have := Fiber.c4 global h fT fU fV e
      omega
    · have := Fiber.c4 global h.bac fU fT fV e
      omega
    · have := Fiber.c4 global h.cab fV fT fU e
      omega
  c6 := Fiber.c6 global
  c3_lt := Fiber.c3 global

end OAI.NumberTheory.Beal.Cyclic
