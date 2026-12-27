module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Wax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PaceSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Cooling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Binary cooling

Slot estimates when summing an arbitrary number of binary digits.
Low rank decaying exponentially with bit height gives Pace even with
the terms scaled at *twice* the bit height.
Use cooling to absorb summation lengths.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace P5.Lie.Spine
open P4.Hol

variable {p : Nat.Primes} {O : Ops p}
  {M : Type*} [Ring M] {s : Log.Shape} {S : Spine O M s} [S.Laws]
  {I : Type} {d k l : ℕ} {u : I → ℝ}

theorem over_nsmul {f : Sec M} (h : S.toll k l f) (j) (b : ℕ) :
    S.over k l j (b • f) = b • S.over k l j f := by
  induction b with
  | zero => simp [S.over_zero h.1]
  | succ b ih =>
    rw [succ_nsmul, over_add ⟨h.1, nsmul_mem h.2 _⟩ h, ih, succ_nsmul]


variable [O.Laws] [O.Complete] {f : I → ℕ → Sec M}

private theorem over_two_weight
    (h : S.Pace (fun z : I × ℕ => u z.1) d
      (fun z => (2^z.2 : ℕ) • f z.1 z.2))
    (h' : S.Pace (fun z : I × ℕ => u z.1) d
      (fun z => (4^z.2 : ℕ) • f z.1 z.2))
    (hl : k+d ≤ l) :
    O.Weight (paced (fun z : I × ℕ => u z.1))
      (fun z => 0 - log 2 * z.1.2)
      (fun z => S.over k l z.2 ((2^z.1.2 : ℕ) • f z.1.1 z.1.2)) := by
  have hi (j : ℕ) : |((2:ℝ)^j)⁻¹| ≤ exp (0 - log 2 * j) := by
    rw [zero_sub, exp_neg, mul_comm, exp_nat_mul, exp_log (by norm_num),
      abs_of_nonneg (by positivity)]
  refine (((h'.tame k l hl).smul (fun z => hi z.1.2)).of_le (fun _ => (add_zero _).le)).congr
    fun z => ?_
  rw [show (4:ℕ) = 2*2 by decide, mul_pow, mul_smul, over_nsmul (h.toll hl _),
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat, inv_smul_smul₀ (by positivity)]

theorem Pace.two_pow_sum
    (h : S.Pace (fun z : I × ℕ => u z.1) d
      (fun z => (2^z.2 : ℕ) • f z.1 z.2))
    (h' : S.Pace (fun z : I × ℕ => u z.1) d
      (fun z => (4^z.2 : ℕ) • f z.1 z.2))
    (len : I → ℕ) :
    S.Pace u d (fun i => ∑ j ∈ Finset.range (len i), (2^j : ℕ) • f i j) := by
  refine ⟨fun i => sum_mem (fun j _ => h.mem (i,j)), fun k l hl => ?_⟩
  simp_rw [over_sum (show k ≤ l by omega) _ _ (fun j => h.toll hl (_,j))]
  refine Ops.Weight.cool (log_pos (show (1:ℝ)<2 by norm_num)) ?_ _
  exact (over_two_weight h h' hl).reindex (fun z : (I × ℕ) × ℕ => ((z.1.1,z.2),z.1.2))

theorem Dark.two_pow_sum {n : I → ℕ}
    (h : S.Dark (fun z : I × ℕ => n z.1) d
      (fun z => (2^z.2 : ℕ) • f z.1 z.2))
    (h' : S.Base (fun z : I × ℕ => n z.1) d
      (fun z => (4^z.2 : ℕ) • f z.1 z.2))
    (len : I → ℕ) :
    S.Dark n d (fun i => ∑ j ∈ Finset.range (len i), (2^j : ℕ) • f i j) := by
  refine ⟨h.toPace.two_pow_sum h' _, fun k l hl => ?_⟩
  simp_rw [final, over_sum (show k ≤ l by omega) _ _ (fun j => h.toPace.toll hl (_,j))]
  refine Ops.Weight.ultra_cool (log_pos (show (1:ℝ)<2 by norm_num)) ?_
    (h.ultra k l hl) (.const _ 0) _
  exact ((over_two_weight (u := fun i => n i) h.toPace h' hl).reindex
    (fun z : I × ℕ => (z,N (n z.1)))).mono (.add (.abs (.refl _))
      (Poly.trans (by unfold pc; growth_bound) (Ops.poly_pc_N (fun z : I × ℕ => n z.1))))

end P5.Lie.Spine

namespace P4.Bead

open Log _root_.CategoryTheory CategoryTheory P2 P5.Lie

variable {I : Type} {u : I → ℝ}


private lemma rank_tame {R : Realization} {p}
    {X Y : I → Raw R.A} {f : ∀ i, X i ⟶ Y i} {bit : I → ℕ} {M : I → ℝ}
    (ht : (R.lie p).Tame u (fun i => am (f i)))
    (hm : Moderate u M)
    (hr : ∀ i, R.rankA.raw (f i) ≤ M i / 2^(bit i))
    {c : ℕ} (hc : c ≤ 4) :
    (R.lie p).Tame u (fun i => (c ^ bit i) • am (f i)) := by
  have hs (i) : |((c ^ bit i : ℕ):ℝ)| ≤ exp (4 * bit i) := by
    rw [abs_of_nonneg (by positivity), Nat.cast_pow, mul_comm, exp_nat_mul]
    gcongr
    linarith [add_one_le_exp 4, (show (c:ℝ) ≤ 4 by exact_mod_cast hc)]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ]
  suffices h : (R.lie p).Weight u (fun i => 0 - |4 * (bit i:ℝ)|) (fun i => am (f i)) from
    (h.smul hs).of_le fun i => by linarith [le_abs_self (4*(bit i:ℝ))]

  obtain ⟨P,hP⟩ : Poly (fun z : I × ℝ => |u z.1| + |z.2|)
      (fun z => 8 * (ell (M z.1) + z.2)) := by
    have h := hm.ell.comp (Prod.fst (β := ℝ))
    growth_bound
  apply Ops.Weight.of_arrow
  refine P3.Vol.Weight.rank_gain
    (r := fun i => ENNReal.ofReal (R.rankA.raw (f i))) ?_ ?_ P ?_

  · exact (ht.mono (by growth_bound)).arrow
  · intro i t d _
    rw [mul_comm]
    simpa only [add_sub_cancel_left] using! am_shrink p (f i) t (t+d)
  · intro i k hk h
    apply ENNReal.ofReal_le_ofReal
    refine (hr i).trans ?_
    have hv := (le_abs_self _).trans (hP (i,k))
    dsimp at hv
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (zero_le_one.trans hk)] at hv
    rw [abs_of_nonneg (a := 4 * (bit i:ℝ)) (by positivity)] at h
    have hm' : M i ≤ exp (ell (M i)) := by rw [exp_ell]; linarith [le_abs_self (M i)]
    refine (div_le_div_of_nonneg_right hm' (by positivity)).trans ?_
    have hl : (1:ℝ)/2 ≤ log 2 := by
      simpa [show (1:ℝ) - 2⁻¹ = 1/2 by norm_num] using
        one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (bit i))
    rw [← exp_log (show (0:ℝ) < 2 by norm_num), ← exp_nat_mul, ← exp_sub, exp_le_exp]
    linarith


/-- Amplifying up to twice the bit rate, using decay of slot ranks. -/
theorem Rail.pace_pow {C : Context} {B : Bead C} {τ : ℕ} (r : B.Rail τ)
    (p : Nat.Primes) {f : I → B.Blend} {d : ℕ} {bit : I → ℕ}
    (ht : (r.spine p).Pace u d f)
    (hr : ∀ k l, k+d ≤ l → ∃ M : I × ℕ → ℝ, Moderate (paced u) M ∧
      ∀ i j, C.R.rankA.raw (r.slip k l j (f i)) ≤ M (i,j) / 2^(bit i))
    {c : ℕ} (hc : c ≤ 4) :
    (r.spine p).Pace u d (fun i => (c ^ bit i) • f i) := by
  refine ⟨fun i => nsmul_mem (ht.mem i) _, fun k l hl => ?_⟩
  simp_rw [Spine.over_nsmul (ht.toll hl _)]
  obtain ⟨M,hm,h⟩ := hr k l hl
  exact rank_tame (I := I × ℕ) (p := p) (R := C.R) (bit := fun z => bit z.1)
    (f := fun z => r.slip k l z.2 (f z.1))
    (ht.tame k l hl) hm (fun z => h z.1 z.2) hc

end P4.Bead
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
