module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Fee

/-!
# Countable envelope
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set Filter
open scoped ENNReal

variable {W : Field} {α ι : Type}

private theorem gather [Finite α] (A : ι → Obs W α) (B : Obs W α) (r : ℝ≥0∞)
    (i : W.I) (s : Set ι) (fin : s.Finite)
    (h : ∀ j ∈ s, W.s i * (W.S i).h ((A j).test i) (B.test i) ≤ r) :
    ∃ C, Pre.stable (W.S i).M C ∧ W.s i * (W.S i).h C (B.test i) ≤ r ∧
      ∀ j ∈ s, (A j).test i ⊆ C := by
  induction s, fin using Finite.induction_on with
  | empty =>
    exact ⟨_,B.stable i,by rw [(W.S i).laws.self (B.stable i),mul_zero]; exact zero_le,
      by simp⟩
  | @insert j s _ _ ih =>
    obtain ⟨C,c,k,t⟩ := ih (fun _ h' => h _ (.inr h'))
    refine ⟨(A j).test i ∪ C,(fun m _ => Or.imp (fun h => (A j).stable i m h) (fun h => c m h)),?_,?_⟩
    · apply le_trans (mul_le_mul_right ((W.S i).laws.union ((A j).stable i) c (B.stable i)) _)
      rw [Monotone.map_max (f := (W.s i * ·)) (fun _ _ h => mul_le_mul_right h _)]
      exact max_le (h _ (mem_insert ..)) k
    · rintro _ (rfl|a)
      · exact subset_union_left
      · exact (t _ a).trans subset_union_right

theorem envelope [Countable ι] (A : ι → Obs W α) (B : Obs W α) (r : ℝ≥0∞)
    (h : ∀ j, fee (A j) B < r) :
    ∃ E, fee E B ≤ r ∧ ∀ j, fee (A j) E = 0 := by
  obtain ⟨k,t⟩ := W.rich
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat ι
  obtain ⟨b⟩ : Nonempty (Code B) := inferInstance
  let s (i) : Set ι := {j | g j ≤ k i ∧ W.s i * read (A j) B i ≤ r}
  choose C c using fun i => gather (fun j => push (A j) b.f) b.test r i (s i)
    (((finite_Iic _).preimage hg.injOn).subset (fun _ m => m.1))
    (fun j m => by simpa only [read_code b,readout] using m.2)
  let E := Obs.mkFinite C (fun i => (c i).1)
  refine ⟨E.sub b.f,?_,?_⟩
  · apply le_of_tendsto' (fee_limit ..)
    intro i
    rw [read_code b]
    refine le_trans (mul_le_mul_right ((W.S i).laws.mono ((push _ _).stable i)
      (E.stable i) (b.test.stable i) (b.test.stable i) ?_ Subset.rfl) _) (c i).2.1
    rintro _ ⟨x,m,rfl⟩
    exact m
  · intro j
    apply fee_zero'
    filter_upwards [t (g j),(fee_limit _ _).eventually_lt_const (h j)] with i l u
    exact fun _ m => (c i).2.2 _ ⟨l,u.le⟩ ⟨_,m,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
