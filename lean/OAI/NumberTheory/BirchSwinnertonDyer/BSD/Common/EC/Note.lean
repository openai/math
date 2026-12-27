module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Taste
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

/-!
# The note

One signed BK mark for all primes, matched with the
critically normalized Kato class at every prime.
And the variant Peal: just one-prime match (but still BK everywhere).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4

structure Note (E : EC ℚ) (y : E.cofShape → ℤ) (n : ℕ)
    (S : Finset Primes) (x : Symbol (E.cof.shift n)) : Prop extends Signed E y n S x where
  bk : x.BK
  taste (p : Primes) : E.Taste p y n S x

structure Peal (E : EC ℚ) (p : Primes) (y : E.cofShape → ℤ) (n : ℕ)
    (S : Finset Primes) (x : Symbol (E.cof.shift n)) : Prop extends Signed E y n S x where
  bk : x.BK
  taste : E.Taste p y n S x

variable {E : EC ℚ} {y : E.cofShape → ℤ} {p : Primes} {n : ℕ}
  {S : Finset Primes} {x : Symbol (E.cof.shift n)}

lemma Note.peal (h : E.Note y n S x) (p : Primes) : E.Peal p y n S x :=
  ⟨h.toSigned, h.bk, h.taste p⟩

lemma Peal.scale (h : E.Peal p y n ∅ x) (hn : 0 < n) (S : Finset Primes) :
    E.Peal p y n S (E.dues S (-(n:ℤ)) • x) :=
  ⟨h.toSigned.scale hn (by simp [dues]), h.bk.smul _, h.taste.scale S⟩

lemma Peal.restore (h : E.Peal p y n S x) (hn : 0 < n) (hd : E.dues S (-(n:ℤ)) ≠ 0) :
    E.Peal p y n ∅ ((E.dues S (-(n:ℤ)))⁻¹ • x) := by
  have hde : E.dues (S.erase p) (-(n:ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => Finset.prod_ne_zero_iff.mp hd _ (Finset.mem_of_mem_erase hr)
  refine ⟨h.toSigned.scale hn ?_, h.bk.smul _, .restore (by rw [smul_inv_smul₀ hd]; exact h.taste) hde⟩
  rw [inv_mul_cancel₀ hd]
  simp [dues]

lemma Note.scale (h : E.Note y n ∅ x) (hn : 0 < n) (S : Finset Primes) :
    E.Note y n S (E.dues S (-(n:ℤ)) • x) :=
  ⟨h.toSigned.scale hn (by simp [dues]), h.bk.smul _, fun p => (h.taste p).scale S⟩

lemma Note.restore (h : E.Note y n S x) (hn : 0 < n) (hd : E.dues S (-(n:ℤ)) ≠ 0) :
    E.Note y n ∅ ((E.dues S (-(n:ℤ)))⁻¹ • x) := by
  have f (p) := (h.peal p).restore hn hd
  exact ⟨(f ⟨2,Nat.prime_two⟩).toSigned, h.bk.smul _, fun p => (f p).taste⟩

lemma post_dwells (V : Coeff) (p : Primes) (w : V.ι → ℚ_[p]) :
    post (V.actQ p) w ∈ V.dwells p := by
  rw [V.mem_dwells]
  intro q
  refine (V.mem_sponge p q ((V.atPrime q p).V.coboundary w)).mpr ?_
  rw [CRep.H1.mk_coboundary]
  exact Submodule.zero_mem _

variable {D : Finset Primes} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

/-- Positive specialization. Here the branch is n and the
Kato class has denominator b as usual; the LHS uses the class
adjusted for omissions insert p S. Divide throughout by b to get
the class in Kato normalization, the same one for every n on a
branch (`Kato.imprimitive` or `Crit.fare` for the corresponding
critical formula). -/
theorem Note.positive (h : E.Note y n S x) (hk : E.Kato D n y b z) :
    Coin ((E.cof.shift n).actQ p)
      (rinse (cash p n) (E.fare p (wind (n : Branch p)) (insert p S) • z))
      ((b : ℚ_[p]) • (if p ∈ S then 1 else (E.pFactor p (-(n:ℤ)) : ℚ_[p])) • x.z p) :=
  h.taste p hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
