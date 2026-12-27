module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size

/-!
# Open places for arithmetic stars
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common

variable {S T : Finset Nat.Primes}

lemma finite_opens (S : Finset Nat.Primes) : (Splaces ℚ S).Finite :=
  Set.toFinite _

/-- The set of open places (punctured, including infinity). -/
def opens (S : Finset Nat.Primes) : Finset (Place ℚ) :=
  (finite_opens S).toFinset

@[simp] lemma coe_opens (S : Finset Nat.Primes) :
    (opens S : Set (Place ℚ)) = Splaces ℚ S :=
  Set.Finite.coe_toFinset _

lemma mem_opens {v : Place ℚ} : v ∈ opens S ↔ v ∈ Splaces ℚ S :=
  Set.ext_iff.mp (coe_opens S) v

@[simp] lemma infinite_mem_opens (S : Finset Nat.Primes) (v) :
    .infinite v ∈ opens S :=
  mem_opens.mpr trivial

@[simp] lemma finite_mem_opens (p : Nat.Primes) : .finite p ∈ opens S ↔ p ∈ S :=
  mem_opens

lemma opens_mono : Monotone opens := by
  intro S T h v hv
  exact mem_opens.mpr (Splaces_mono h (mem_opens.mp hv))

namespace Guarded

lemma two_mem {s : Set Nat.Primes} (h : Guarded s) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s := by
  apply h.spaced.mem
  norm_num
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), T₀_large]

lemma three_mem {s : Set Nat.Primes} (h : Guarded s) :
    (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ s := by
  apply h.spaced.mem
  norm_num
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3), T₀_large]

lemma two_mem_opens (h : Guarded S) :
    .finite (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ opens S :=
  (finite_mem_opens _).mpr h.two_mem

lemma three_mem_opens (h : Guarded S) :
    .finite (⟨3,Nat.prime_three⟩ : Nat.Primes) ∈ opens S :=
  (finite_mem_opens _).mpr h.three_mem

end Guarded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
