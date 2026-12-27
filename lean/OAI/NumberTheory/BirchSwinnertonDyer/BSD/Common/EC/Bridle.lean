module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Couple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed

/-!
# Backing, beat and lift comparisons
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {n : ℕ} {y : E.cofShape → ℤ} {x : Symbol (E.cof.shift n)}

lemma Vane.couple_backed (hy : E.Vane ((-1)^n) y) (hx : x.Backed) (i) :
    (E.couple y n x i).Backed := by
  obtain ⟨i,rfl⟩ := E.scope.surjective i
  rw [couple_scope]
  fin_cases i
  · exact Symbol.backed_loop (E.cof.shift n) _ ((shift_fixed hy ℚ _).mpr (hy.cast ℚ))
  · exact hx

lemma couple_bk (hk : x.BK) (i) : (E.couple y n x i).BK := by
  obtain ⟨i,rfl⟩ := E.scope.surjective i
  rw [couple_scope]
  fin_cases i
  · exact Symbol.BK.loop _ _
  · exact hk

lemma Vane.couple_test (hy : E.Vane ((-1)^n) y) (hx : x.Backed) :
    (ell E).period n (E.couple y n x) ≠ 0 ↔ star x.arch ≠ x.arch := by
  rw [← hx.arch_real, ne_eq, ne_eq, hy.fixed_shift]
  simp [couple_period, Real.pi_ne_zero]

/-- Strict lifts differ by a multiple of the beat. -/
lemma Vane.ascertain (hy : E.Vane ((-1)^n) y) {p : Primes}
    {z t : Γ → E.cofShape → ℚ_[p]}
    (hc : Coin ((E.cof.shift n).actQ p) z t)
    (hz : z qbarConj = 0) (ht : t qbarConj = 0) :
    ∃ r : ℚ_[p], z = t + r • (E.beat y n).z p := by
  obtain ⟨w,rfl⟩ := hc
  rw [Pi.add_apply, ht, zero_add, post, act_eq, Coeff.actQ_conj,
    sub_eq_zero, shift_fixed hy] at hz
  obtain ⟨r,rfl⟩ := hy.spans (IsRegular.of_ne_zero (by norm_num)) hz
  exact ⟨r, by rw [post_smul_ring, beat_z]; rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
