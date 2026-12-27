module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-! Size of a rational place. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place

/-- Prime (or one at infinity), for measuring control of families. -/
def size : Place ℚ → ℕ
  | .finite p => p.val
  | .infinite _ => 1

@[simp] lemma size_finite (p : FPlace ℚ) : (Place.finite p).size = p.val := rfl
@[simp] lemma size_infinite (i : IPlace ℚ) : (Place.infinite i).size = 1 := rfl

lemma size_pos (v : Place ℚ) : 0 < v.size := by
  cases v with
  | infinite => simp
  | finite p => exact p.property.pos

lemma size_injective : Function.Injective size := by
  rintro (⟨p⟩|⟨i⟩) (⟨q⟩|⟨j⟩) h
  · exact congrArg finite (Subtype.ext h)
  · exact (p.property.ne_one h).elim
  · exact (q.property.ne_one h.symm).elim
  · exact congrArg infinite (Subsingleton.elim ..)

lemma finite_size_le (B : ℝ) : {v : Place ℚ | v.size ≤ B}.Finite :=
  ((Set.finite_Iic ⌊B⌋₊).preimage size_injective.injOn).subset fun _ hv => Nat.le_floor hv

def small (B : ℝ) : Finset (Place ℚ) := (finite_size_le B).toFinset

@[simp] lemma mem_small {v} {B} : v ∈ small B ↔ (v.size : ℝ) ≤ B := by simp [small]

lemma card_small_le (B) : (small B).card ≤ ⌊B⌋₊ := by
  have h : (small B).card ≤ (Finset.Ioc 0 ⌊B⌋₊).card :=
    Finset.card_le_card_of_injOn size (fun v hv => Finset.mem_Ioc.mpr

      ⟨v.size_pos, Nat.le_floor (mem_small.mp hv)⟩) size_injective.injOn
  simpa using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place
