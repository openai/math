module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Rack

/-!
# Reindexing racks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L L' : Type}

namespace Rack

variable (R S T : Rack s p L)

@[simp] theorem val_nil (l : L) (i : s.ι) (y x) :
    (nil : Rack s p L).val l i y x = 1 := by
  unfold val
  exact finprod_eq_one_of_forall_eq_one fun j => Empty.elim j

@[simp] theorem map_nil (f : Panel s p L → Panel s p L') : nil.map f = nil :=
  congrArg (Rack.mk .nil) (funext fun j => Empty.elim j)

theorem map_join (f : Panel s p L → Panel s p L') :
    (R.join S).map f = (R.map f).join (S.map f) := by
  apply congrArg (Rack.mk (R.board.join S.board))
  ext j
  change f (Sum.elim _ _ ((R.span S).symm j)) =
    Sum.elim _ _ ((R.span S).symm j)
  cases ((R.span S).symm j) <;> rfl

@[simp] theorem legal_nil (M : Osc p L) :
    (nil : Rack s p L).Legal M := fun j => Empty.elim j

@[simp] theorem legal_join (M : Osc p L) :
    (R.join S).Legal M ↔ R.Legal M ∧ S.Legal M := by
  unfold Legal
  rw [← (R.span S).forall_congr_right]
  simp only [cell_join, Sum.forall, Sum.elim_inl, Sum.elim_inr]

namespace Same
variable {R S T} {U : Rack s p L}

@[refl] theorem refl (R : Rack s p L) : R.Same R :=
  ⟨Equiv.refl _, fun _ => rfl⟩

@[symm] theorem symm (h : R.Same S) : S.Same R := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun j => by simpa using (he (e.symm j)).symm⟩

theorem trans (h : R.Same S) (h' : S.Same T) : R.Same T := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun _ => (he _).trans (hf _)⟩

theorem legal (h : R.Same S) {M : Osc p L} (hr : R.Legal M) :
    S.Legal M := by
  obtain ⟨e, he⟩ := h
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [← he]
  exact hr i

theorem map (h : R.Same S) (f : Panel s p L → Panel s p L') :
    (R.map f).Same (S.map f) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun _ => congrArg _ (he _)⟩

theorem reindex {I : Type} (e : I ≃ R.I) (f : I ≃ S.I)
    (h : ∀ j, R.cell (e j) = S.cell (f j)) : R.Same S :=
  ⟨e.symm.trans f, fun i => by simpa using h (e.symm i)⟩

theorem join (h : R.Same S) (h' : T.Same U) : (R.join T).Same (S.join U) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  apply reindex (R.span T) ((e.sumCongr f).trans (S.span U))
  intro j
  rw [cell_join, Equiv.trans_apply, cell_join]
  cases j
  · exact he _
  · exact hf _

theorem comm : (R.join S).Same (S.join R) := by
  apply reindex (R.span S) ((Equiv.sumComm _ _).trans (S.span R))
  intro j
  rw [cell_join, Equiv.trans_apply, cell_join]
  cases j <;> rfl

theorem assoc : ((R.join S).join T).Same (R.join (S.join T)) := by
  apply reindex (((R.span S).sumCongr (Equiv.refl _)).trans ((R.join S).span T))
    ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (S.span T)).trans
      (R.span (S.join T))))
  rintro ((i|i)|i) <;> simp [cell_join]

theorem join_nil : (R.join nil).Same R :=
  @comm _ _ _ _ _ nil

end Same
end Rack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
