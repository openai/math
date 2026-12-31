module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Step

/-!
# Refining half-open time gaps to freeze finitely many cutoff indices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local


open Near ENV

namespace Near.Cell

variable {ℓ : ℝ}

/-- Subdivide to small width with none of finitely many marks strictly inside. -/
lemma marked_subdiv (s : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (P : Cell ℓ → Prop)
    (step : ∀ i j k, Join i j k → P i → P j → P k)
    (small : ∀ i, i.width < δ → (∀ a ∈ s, ¬ (i.lo < a ∧ a < i.hi)) → P i)
    (i : Cell ℓ) : P i := by
  induction s using Finset.induction_on with
  | empty => exact subdiv hδ P step (fun j h => small _ h (by simp)) i
  | @insert a s _ ih =>
    apply ih
    intro j w marks
    have either (k : Cell ℓ) (h : k ≤ j) (ha : ¬ (k.lo < a ∧ a < k.hi)) : P k := by
      apply small
      · exact lt_of_le_of_lt (sub_le_sub h.2 h.1) w
      intro b hb hm
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ha hm
      exact marks b hb ⟨h.1.trans_lt hm.1,hm.2.trans_le h.2⟩
    by_cases h : j.lo < a ∧ a < j.hi
    · let k : Cell ℓ := ⟨j.lo,a,j.low,h.1,h.2.le.trans j.high⟩
      let l : Cell ℓ := ⟨a,j.hi,j.low.trans h.1.le,h.2,j.high⟩
      have g : Join k l j := ⟨rfl,rfl,rfl⟩
      exact step k l j g (either k g.left_le (by simp [k]))
        (either l g.right_le (by simp [l]))
    · exact either _ le_rfl h

end Near.Cell

variable {p : ℕ} [Fact p.Prime]

private lemma ix_time {x y : Ray p} (e : x.t = y.t) (a : ℝ) :
    ix p a x = ix p a y := by
  apply le_antisymm <;> apply cut_le
  all_goals intro k; rw [lt_ix,lt_ix,Ray.h,Ray.h,e]; exact id

lemma Gap.ix_subdiv (s : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (P : Gap p → Prop)
    (step : ∀ I J K, Cell.Join I J K → P I → P J → P K)
    (small : ∀ I, I.width < δ → (∀ a ∈ s, ∃ k, ∀ x ∈ I.zone, ix p a x = k) → P I)
    (I : Gap p) : P I := by
  obtain ⟨K,m,close⟩ := (Ray.step_iff (fun x (a : ↥s) => ix p a x)).mp
    (Raster.step_pi (fun a => (ix p a).2))
  refine Cell.marked_subdiv m hδ P step ?_ I
  intro J w marks
  apply small J w
  intro a ha
  by_cases h : ∃ x, x ∈ J.zone
  · obtain ⟨x,hx⟩ := h
    refine ⟨ix p a x,fun y hy => ?_⟩
    let z := {x with face := y.face}
    have c : Ray.Close K m y z := by
      rw [Cell.mem_zone] at hx hy
      refine ⟨rfl,fun t ht => ?_⟩
      by_cases lo : J.lo < t
      · have hi := not_lt.mp (fun lt => marks t ht ⟨lo,lt⟩)
        exact iff_of_true (hy.2.trans_le hi) (hx.2.trans_le hi)
      · exact iff_of_false (mt (hy.1.trans_lt ·) lo) (mt (hx.1.trans_lt ·) lo)
    exact (congrFun (close c) ⟨a,ha⟩).trans (ix_time (x := z) (y := x) rfl a)
  · exact ⟨⊥,fun x hx => (h ⟨x,hx⟩).elim⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
