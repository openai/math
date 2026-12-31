module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Spotted.ScalarLicense
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash

/-!
# The scalar pre-room is spanned by ordinary marks
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

private lemma spotted_of_span {C : Room k s}
    (span : ∀ x : C.V, x ∈ Submodule.span k {y | ∃ m : Mark I, m.On s ∧ C.mark m = y}) :
    C.Spotted := by
  intro x
  induction span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨_, Plain.on_single hm 1, by simp⟩
  | zero => exact ⟨0, by simp [Plain.On], map_zero _⟩
  | add x y _ _ ih jh =>
    obtain ⟨m, hm, rfl⟩ := ih
    obtain ⟨n, hn, rfl⟩ := jh
    exact ⟨_, hm.add hn, map_add _ _ _⟩
  | smul a x _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨a • m, fun _ h => hm _ (Finsupp.support_smul h), map_smul _ _ _⟩

theorem Room.cash_spotted {C : Room k s} (h : C.toPre = Counter.Cash.model k s) : C.Spotted := by
  apply spotted_of_span
  rw [h]
  exact Counter.Cash.spans

end OAI.NumberTheory.Langlands.BlochKato.Price
