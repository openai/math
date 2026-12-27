module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Signed

/-!
# Positive match at one prime

Taste: relation to the given power, in ordinary cohomology.
It's stated with Euler factors so it works for all omissions,
even at the first positive power. We call the version for
empty omissions primitive.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4

def Taste (E : EC ℚ) (p : Primes) (y : E.cofShape → ℤ) (n : ℕ)
    (S : Finset Primes) (x : Symbol (E.cof.shift n)) : Prop :=
  ∀ ⦃D b z⦄, E.Kato D (n : Branch p) y b z →
    Coin ((E.cof.shift n).actQ p)
      (rinse (cash p n) (E.fare p (wind (n : Branch p)) (insert p S) • z))
      ((b : ℚ_[p]) • (if p ∈ S then 1 else (E.pFactor p (-(n:ℤ)) : ℚ_[p])) • x.z p)

variable {E : EC ℚ} {y : E.cofShape → ℤ} {n : ℕ}
    {p : Primes} {S : Finset Primes} {x u : Symbol (E.cof.shift n)}

lemma taste_of_mem (hp : p ∈ S) :
    E.Taste p y n S x ↔ ∀ ⦃D b z⦄, E.Kato D (n : Branch p) y b z →
      Coin ((E.cof.shift n).actQ p)
        (rinse (cash p n) (E.fare p (wind (n : Branch p)) S • z))
        ((b : ℚ_[p]) • x.z p) := by
  simp [Taste,hp]

lemma Taste.congr (hx : E.Taste p y n S x)
    (h : Coin ((E.cof.shift n).actQ p) (x.z p) (u.z p)) :
    E.Taste p y n S u :=
  fun _ _ _ hk => (hx hk).trans ((h.smul _).smul _)

private lemma scaled :
    E.Taste p y n S (E.dues S (-(n:ℤ)) • x) ↔
      ∀ ⦃D b z⦄, E.Kato D (n : Branch p) y b z →
      let d : ℚ_[p] := E.dues (S.erase p) (-(n:ℤ))
      Coin ((E.cof.shift n).actQ p)
        (d • rinse (cash p n) z)
        (d • (b : ℚ_[p]) • (E.pFactor p (-(n:ℤ)) : ℚ_[p]) • x.z p) := by
  unfold Taste
  refine forall_congr' fun _ => forall_congr' fun b => forall_congr' fun z =>
    imp_congr_right fun _ => ?_
  dsimp only
  rw [rinse_smul, cash_fare, Symbol.z_smul, Pi.smul_apply, ← Rat.cast_smul_eq_qsmul ℚ_[p]]
  by_cases hp : p ∈ S
  · rw [_root_.ite_eq_left hp, one_smul, Finset.insert_eq_of_mem hp, ← dues_erase hp, Rat.cast_mul,
      mul_smul, smul_comm (b : ℚ_[p])]
  · rw [_root_.ite_eq_right hp, Finset.erase_insert hp, Finset.erase_eq_of_notMem hp,
      smul_comm _ ((E.dues S (-(n:ℤ))) : ℚ_[p]), smul_comm (b : ℚ_[p])]

/-- Move from primitive omission to any omission. -/
lemma Taste.scale (hx : E.Taste p y n ∅ x) (S : Finset Primes) :
    E.Taste p y n S (E.dues S (-(n:ℤ)) • x) := by
  refine scaled.mpr fun _ _ _ hk => ?_
  apply Coin.smul
  have h := hx hk
  rw [rinse_smul, cash_fare] at h
  simpa [dues] using h

/-- Restore omissions. Only the factors *away* from p
have to be nonzero. When p itself cuts out a zero, this
proves the corresponding trivial zero for the primitive column. -/
lemma Taste.restore (hx : E.Taste p y n S (E.dues S (-(n:ℤ)) • x))
    (hd : E.dues (S.erase p) (-(n:ℤ)) ≠ 0) :
    E.Taste p y n ∅ x := by
  intro D b z hk
  have h := scaled.mp hx hk
  rw [rinse_smul, cash_fare]
  have hd : ((E.dues (S.erase p) (-(n:ℤ))) : ℚ_[p]) ≠ 0 := by exact_mod_cast hd
  have h := h.smul ((E.dues (S.erase p) (-(n:ℤ))) : ℚ_[p])⁻¹
  rw [inv_smul_smul₀ hd, inv_smul_smul₀ hd] at h
  simpa [dues] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
