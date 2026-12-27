module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Puncture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Accord

/-!
# A common modular choice for varying twists

Allows the simultaneous elliptic pricing arguments to use
positive marks from actual single modular prescriptions, even at a
common level: see also `P6.joint_level`.

To see the prescriptions, see the definition behind `Sings`
(the definition itself is hidden at this API level).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P4 P6

/-- Marks x are realized by one modular prescription at level D,
with parity vectors y. -/
def Sings (E : EC ℚ) (D : ℕ) (y : ℤ → E.cofShape → ℤ)
    (x : (n : ℕ) → 2 ≤ n → Symbol (E.cof.shift n)) : Prop := by
  exact Anthem.Singing E D y x

variable {E : EC ℚ} {D : ℕ} {y : ℤ → E.cofShape → ℤ}
variable {x : (n : ℕ) → 2 ≤ n → Symbol (E.cof.shift n)}

lemma Sings.vane (h : E.Sings D y x) (ε : ℤ) (he : ε = 1 ∨ ε = -1) :
    E.Vane ε (y ε) := by
  exact Anthem.Singing.axes h ε he

lemma Sings.note (h : E.Sings D y x) (n : ℕ) (hn : 2 ≤ n) :
    E.Note (y ((-1)^n)) n (omitAt D) (x n hn) := by
  exact Anthem.Singing.note h n hn

theorem exists_bank_of_axis (hy : ∀ ε, ε = 1 ∨ ε = -1 → E.Vane ε (y ε)) (D : ℕ)
    [NeZero D] (hD : E.conductor ∣ D) : ∃ x, E.Sings D y x := by
  exact Anthem.Singing.supply hy D hD

theorem exists_bank (E : EC ℚ) (D : ℕ) [NeZero D] (hD : E.conductor ∣ D) :
    ∃ y x, E.Sings D y x := by
  obtain ⟨y,hy⟩ : ∃ y : ℤ → _, ∀ ε, ε = 1 ∨ ε = -1 → E.Vane ε (y ε) := by
    choose y hy using fun ε (he : ε = 1 ∨ ε = -1) => E.exists_vane he
    exact ⟨fun ε => if he : ε = 1 ∨ ε = -1 then y ε he else 0,
      fun ε he => by simpa [he] using hy ε he⟩
  exact ⟨y, exists_bank_of_axis hy D hD⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
