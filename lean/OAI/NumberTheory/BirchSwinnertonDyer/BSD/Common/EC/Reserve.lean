module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Insertion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Purse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Indep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

/-!
# General fullness for all positive weights

The one-sided bound at a single prime suffices. We input nonzero
period determinant and transfer independence via P4; match
specialized cyclotomic columns; read expected dimension by the
determinant argument; propagate.

For first positive we may have to adjust omissions.

Used as an auxiliary result. On the sample-comparison path (n ≥ 2),
we do this together with the actual value formula, using the common
marks, with the adjusted p-factor (Ticket); that invocation also uses
a more direct determinant argument. Here we use Sluice, which allows
a mismatch between ledger support and the specialization tested.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {S : Finset Primes} {p : Primes} {n : ℕ} {y : E.cofShape → ℤ}
variable {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
variable {D : Screen (Λ p) (Γ × E.cofShape)} {h : Λ p}

variable {T : Finset Primes} {x : Symbol (E.cof.shift n)}

lemma Ledger.amplify (f : E.Ledger S n y D b z h) (hn : 0 < n)
    (hx : E.Peal p y n T x) (hp : p ∈ T) (hd : E.dues T (-(n:ℤ)) ≠ 0) (q : Primes) :
    (E.cof.shift n).Frost q := by
  refine (ell E).ready_bk n _ hn (f.kato.vane_power.couple_backed hx.backed)
    (couple_bk hx.bk) (hx.toSigned.couple_ne_of_ne hn hd) ?_ q
  intro hi
  exact ⟨_, f.sluice hn ((f.kato.awake hx (by simp [leaf,hp])).mp (hi p))⟩

variable (E)

theorem frost (hn : 0 < n) (q : Primes) : (E.cof.shift n).Frost q := by
  obtain ⟨p,hc,hg⟩ := (E.current_eventually.and E.degree_eventually).exists
  obtain ⟨S,hs⟩ := E.exists_eligible p
  obtain ⟨_,hy⟩ := E.exists_vane (sign_cases (n : Branch p))
  obtain ⟨_,hd⟩ := hs.model n
  obtain ⟨_,_,f⟩ := hc _ _ _ _ hs hy hd
  -- Omit just where the factor does not vanish.
  -- Thus in the range n ≥ 2 we will use T = S.
  let T := S.filter fun r => E.pFactor r (-(n:ℤ)) ≠ 0
  obtain ⟨_,hx⟩ := peal_good f.kato.vane_power hn hg T
  refine f.amplify hn hx (Finset.mem_filter.mpr ⟨hs.mem, E.pFactor_ne_zero hg _⟩) ?_ q
  exact Finset.prod_ne_zero_iff.mpr fun _ hr => (Finset.mem_filter.mp hr).2

theorem full_positive (hn : 2 ≤ n) (p : Primes) : (E.cof.shift n).Full p :=
  ((ell E).ready_iff_full n hn p).mp (E.frost (by omega) p)

theorem example_mark (hn : 0 < n) :
    ∃ x : Symbol (E.cof.shift n), x.Backed ∧ x.BK ∧ star x.arch ≠ x.arch := by
  obtain ⟨_,hy⟩ := E.exists_vane (neg_one_pow_eq_or _ n)
  obtain ⟨_,x,hx⟩ := peal_standard hy hn
  exact ⟨x,hx.backed,hx.bk,hx.toSigned.nonreal_of_ne hy hn (by simp [dues])⟩

theorem example_marks (hn : 0 < n) :
    ∃ ms : (ell E).coeff.ι → Symbol ((ell E).obj n),
      (∀ i, (ms i).Backed) ∧ (∀ i, (ms i).BK) ∧ (ell E).period n ms ≠ 0 := by
  obtain ⟨_,hb,hk,hne⟩ := E.example_mark hn
  obtain ⟨_,hy⟩ := E.exists_vane (neg_one_pow_eq_or _ n)
  exact ⟨_,hy.couple_backed hb,couple_bk hk,(hy.couple_test hb).mpr hne⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
