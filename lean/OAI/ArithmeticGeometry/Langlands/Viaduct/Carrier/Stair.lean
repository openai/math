module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Integer chains
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]
  {k l : ℕ}


@[ext]
structure Stair (L : Type*) [CompleteLattice L] (k : ℕ) where
  rung : ℕ → L
  anti : Antitone rung
  zero : rung 0 = ⊤
  tail {n} : k < n → rung n = ⊥

namespace Stair

open NumberTheory.Langlands

variable (f : Stair L k)

def score : Score L where
  ge t := f.rung ⌈t⌉₊
  ge_eq t := by
    refine le_antisymm (le_iInf₂ fun s h => f.anti (Nat.ceil_mono h.le)) ?_
    cases h : ⌈t⌉₊ with
    | zero => rw [f.zero]; exact le_top
    | succ n =>
      obtain ⟨s,lo,hi⟩ := exists_between (Nat.lt_ceil.mp (show n < ⌈t⌉₊ by omega))
      exact iInf₂_le_of_le s hi (f.anti (Nat.lt_ceil.mpr lo))
  iSup_ge_eq_top := top_unique (le_iSup_of_le 0 (by simp [f.zero]))
  iInf_ge_eq_bot := bot_unique (iInf_le_of_le (k + 1 : ℝ)
    (by rw [f.tail (Nat.lt_ceil.mpr (by linarith))]))

lemma ge_score (t : ℝ) : f.score.ge t = f.rung ⌈t⌉₊ := rfl
lemma rung_eq (n : ℕ) : f.rung n = f.score.ge n := by rw [ge_score, Nat.ceil_natCast]

lemma range : f.score.InRange 0 k := by
  constructor
  · intro t
    rw [Score.ge_constant, ge_score]
    split <;> rename_i h
    · rw [show ⌈t⌉₊ = 0 by simpa using h, f.zero]
    · exact bot_le
  · intro t
    rw [Score.ge_constant, ge_score]
    split
    · exact le_top
    · rename_i h
      rw [f.tail (Nat.lt_ceil.mpr (lt_of_not_ge h))]

lemma bounded : f.score.Bounded := ⟨_,_,f.range⟩

/-- Form a stair out of possibly nonmonotone candidate levels, meeting earlier ones. -/
def close (k : ℕ) (x : ℕ → L) : Stair L k where
  rung n := if n ≤ k then (Finset.range n).inf (fun i => x (i + 1)) else ⊥
  anti := by
    intro m n h
    dsimp only
    by_cases hn : n ≤ k
    · rw [ite_eq_left hn, ite_eq_left (h.trans hn)]
      exact Finset.inf_mono (Finset.range_mono h)
    · rw [ite_eq_right hn]; exact bot_le
  zero := by simp
  tail h := ite_eq_right h.not_ge

instance : Inhabited (Stair L k) := ⟨close k (fun _ => ⊥)⟩

end Stair

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
