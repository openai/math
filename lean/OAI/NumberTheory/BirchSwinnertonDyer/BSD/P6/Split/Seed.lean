module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed

/-!
Common names for the two root-of-unity sample cases.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
open P4

/-- false = Tate; true = Rose (Gaussian twist). -/
@[instance_reducible] def Y : Bool → SampleSeed
  | false => .tate
  | true => .rose

def tested (d : Bool) (n : ℕ) : Prop := 0 < n ∧ Odd (n + d.toNat)

@[instance_reducible] def column (d : Bool) : Unique (Y d).coeff.ι := by
  cases d <;> exact inferInstanceAs (Unique Unit)

/-- The single split mark, as a one-column family. -/
def splitLoop (d : Bool) (n : ℕ) : (Y d).coeff.ι → Symbol ((Y d).obj n) :=
  fun _ => Symbol.loop ((Y d).obj n) (fun _ => 1)

lemma tested.major {d : Bool} {n : ℕ} (h : tested d n) : (Y d).major n := by
  cases d <;> exact h.1

lemma tested_false (n : ℕ) : tested false n ↔ Even (n+1) := by
  simp only [tested, Bool.toNat_false, Nat.add_zero, Nat.odd_iff, Nat.even_iff]
  omega

lemma tested_true (n : ℕ) : tested true n ↔ 0 < n ∧ Odd (n+1) := .rfl

lemma tested_progression (d : Bool) (k : ℕ) : tested d (d.toNat + 1 + 2*k) := by
  rw [tested, Nat.odd_iff]
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
