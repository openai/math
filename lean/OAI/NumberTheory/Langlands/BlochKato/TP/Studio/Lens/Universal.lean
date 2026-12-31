module

public import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Schedules containing prescribed intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

variable {α : Type}

/-- Every prescribed word occurs on an arbitrarily late interval. -/
def Universal (f : ℕ → α) : Prop :=
  ∀ (n : ℕ) (g : ℕ → α) (k : ℕ), ∃ m ≥ k, ∀ i < n, f (m + i) = g i

private def off (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => off p n + p n

lemma exists_universal [Countable α] (n : ℕ) (f : ℕ → α) :
    ∃ s : ℕ → α, Universal s ∧ ∀ i < n, s i = f i := by
  let : Inhabited α := ⟨f 0⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ × List α)
  let p (k : ℕ) := (g k).1 + (g k).2.length
  let u (k : ℕ) := n + off p k + (g k).1
  have mono : Monotone (off p) := monotone_nat_of_le_succ fun _ => by rw [off]; omega
  let φ : (Σ k, Fin (g k).2.length) → ℕ := fun ⟨k,i⟩ => u k + i
  have lt {k l} (h : k < l) (i : Fin (g k).2.length) : u k + i.val < u l := by
    have := mono (show k+1 ≤ l from h)
    rw [off] at this
    dsimp only [u,p] at *; omega
  have inj : Function.Injective φ := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    change u k + _ = u l + _ at h
    obtain hk | rfl | hk := lt_trichotomy k l
    · exact (Nat.not_lt_of_ge (h.symm ▸ Nat.le_add_right ..) (lt hk i)).elim
    · have e : i = j := Fin.ext (Nat.add_left_cancel h)
      subst j; rfl
    · exact (Nat.not_lt_of_ge (h ▸ Nat.le_add_right ..) (lt hk j)).elim
  let v : (Σ k, Fin (g k).2.length) → α := fun ⟨k,i⟩ => (g k).2[i.val]
  refine ⟨Function.extend φ v f, ?_, ?_⟩
  · intro t r b
    obtain ⟨k,hk⟩ := hg (b,List.ofFn (fun i : Fin t => r i))
    refine ⟨u k, by simp [u,hk], fun i hi => ?_⟩
    have hii : i < (g k).2.length := by simpa [hk]
    refine (inj.extend_apply v f ⟨k,⟨i,hii⟩⟩).trans ?_
    simp [v,hk]
  · intro i hi
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨⟨k,j⟩,rfl⟩; dsimp [φ,u] at hi; omega

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
