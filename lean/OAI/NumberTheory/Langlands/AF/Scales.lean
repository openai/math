module

public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Exact functors scaling length

Core definition. More lemmas in `ScalesBasic`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

variable {C D E : Ac}
  [Abel C] [Measured C] [Abel D] [Measured D] [Abel E] [Measured E]

/-- An exact functor scaling distinguished length by the given nonnegative factor. -/
structure Scales (F : AF C D) (r : ℝ) : Prop where
  exact : F.Exact
  len_mul : ∀ X, len D (F X) = r * len C X
  nonneg : 0 ≤ r

theorem scales_id (C : Ac) [Abel C] [Measured C] : (id C).Scales 1 :=
  ⟨fun _ _ _ _ _ h => h, fun _ => (one_mul _).symm, zero_le_one⟩

variable {F : AF C D} {G : AF D E} {r s : ℝ}

namespace Scales

theorem seq (h : F.Scales r) (k : G.Scales s) : (F.seq G).Scales (r*s) where
  exact := fun _ _ _ _ _ a => k.exact (h.exact a)
  len_mul X := by
    change len E (G (F X)) = _
    rw [k.len_mul, h.len_mul, ← mul_assoc, mul_comm s]
  nonneg := mul_nonneg h.nonneg k.nonneg

theorem seq_one (h : F.Scales r) (k : G.Scales 1) : (F.seq G).Scales r := by
  simpa only [mul_one] using h.seq k

theorem one_seq (h : F.Scales 1) (k : G.Scales s) : (F.seq G).Scales s := by
  simpa only [one_mul] using h.seq k

theorem len_eq (h : F.Scales 1) (X) : len D (F X) = len C X := by rw [h.len_mul, one_mul]

end Scales

theorem scales_one_iff :
    F.Scales 1 ↔ F.Exact ∧ ∀ X, len D (F X) = len C X :=
  ⟨fun h => ⟨h.exact, h.len_eq⟩, fun ⟨h, k⟩ => ⟨h, fun X => by rw [one_mul, k], zero_le_one⟩⟩

end OAI.NumberTheory.Langlands.AF
