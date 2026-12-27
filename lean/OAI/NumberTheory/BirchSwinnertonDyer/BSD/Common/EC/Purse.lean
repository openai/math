module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Accord

/-!
# Supply from modular constructions

Through Peals at any power and prime; Notes already in the
range n ≥ 2. Note the independence from fullness of these
claims. For n=1 the simultaneous match (Note) is to be
obtained later, as a consequence of fullness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Nat (Primes)

variable {E : EC ℚ} {n : ℕ} {y : E.cofShape → ℤ}

theorem exists_note_high (hy : E.Vane ((-1)^n) y) (hn : 2 ≤ n) (S : Finset Primes) :
    ∃ x, E.Note y n S x := by
  exact P6.Anthem.high hy hn S

theorem peal_first (hy : E.Vane ((-1)^(1:ℕ)) y) (p : Primes) :
    ∃ S : Finset Primes, p ∈ S ∧ E.dues (S.erase p) (-1) ≠ 0 ∧ ∃ x, E.Peal p y 1 S x := by
  exact P6.Anthem.first_twist hy p

theorem peal (hy : E.Vane ((-1)^n) y) (hn : 0 < n) (p : Primes) :
    ∃ S : Finset Primes, p ∈ S ∧ E.dues (S.erase p) (-(n:ℤ)) ≠ 0 ∧ ∃ x, E.Peal p y n S x := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with hn'|hn'
  · subst n
    simpa only [Nat.cast_one] using peal_first hy p
  obtain ⟨_,h⟩ := exists_note_high hy hn' {p}
  exact ⟨{p}, by simp, by simp [dues], _, h.peal p⟩

theorem peal_good (hy : E.Vane ((-1)^n) y) (hn : 0 < n) {p : Primes} (hg : E.degree p = 2)
    (S : Finset Primes) :
    ∃ x, E.Peal p y n S x := by
  obtain ⟨T,hp,hd,_,h⟩ := peal hy hn p
  have hT : E.dues T (-(n:ℤ)) ≠ 0 := by
    rw [← dues_erase hp]
    exact mul_ne_zero hd (E.pFactor_ne_zero hg _)
  exact ⟨_, (h.restore hn hT).scale hn S⟩

theorem peal_standard (hy : E.Vane ((-1)^n) y) (hn : 0 < n) :
    ∃ p x, E.Peal p y n ∅ x :=
  let ⟨p,hp⟩ := E.degree_eventually.exists
  ⟨p, peal_good hy hn hp ∅⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
