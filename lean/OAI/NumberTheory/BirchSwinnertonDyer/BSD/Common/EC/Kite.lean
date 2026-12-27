module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Bridle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Indep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed

/-!
# Strict column criterion

Before fullness. The period is nonzero for our two marks
iff the second gives a nonzero real Deligne class.
Thus strict independence, and the ordinary p-adic class too
is nonzero.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {n : ℕ} {y : E.cofShape → ℤ} {x : Symbol (E.cof.shift n)}

lemma Vane.couple_li (hy : E.Vane ((-1)^n) y) (hn : 0 < n)
    (hb : x.Backed) (hk : x.BK) (hne : star x.arch ≠ x.arch) (p : Primes) :
    LinearIndependent ℚ_[p] (fun i => (E.couple y n x i).z p) :=
  (ell E).independent_bk n _ hn (hy.couple_backed hb) (couple_bk hk)
    ((hy.couple_test hb).mpr hne) p

lemma z_nonsplit (hn : 0 < n) (hb : x.Backed) (hk : x.BK)
    (hne : star x.arch ≠ x.arch) (p : Primes) :
    ¬ Coin ((E.cof.shift n).actQ p) (x.z p) 0 := by
  obtain ⟨y,hy⟩ := E.exists_vane (neg_one_pow_eq_or _ n)
  intro hc
  obtain ⟨r,hr⟩ := hy.ascertain hc (hb.z_conj p) rfl
  rw [zero_add] at hr
  have hi := (hy.couple_li hn hb hk hne p).comp _ E.scope.injective
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hi ![-r,1]
    (by simp [Fin.sum_univ_two, couple_scope, hr]) 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
