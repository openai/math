module

public import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Condition to identify the line after pulling a raw width
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

/-- Each column of ordinary M type enters at most one coordinate,
with real or pure imaginary coefficient. -/
structure SimpleCols (s : Bool) (A : Width) : Prop where
  single : ∀ ⦃j : Axis⦄, j.isDiv s = false → j.color = .M →
    ∀ ⦃i k : Axis⦄, i ≠ k → A i j = 0 ∨ A k j = 0
  pure : ∀ ⦃j : Axis⦄, j.isDiv s = false → j.color = .M →
    ∀ i : Axis, (A i j).re = 0 ∨ (A i j).im = 0

def PullOK (s t : Bool) (A W : Width) : Prop :=
  AGWidth t W ∨ RealMatrix W ∧ RealMatrix A ∨ SimpleCols s A

variable {s t : Bool} {A W : Width} {J : Scope}

lemma AGWidth.pullOK (h : AGWidth t W) : PullOK s t A W := .inl h

lemma GoodWidth.pullOK (h : GoodWidth W) : PullOK s true A W := h.toAGWidth.pullOK

lemma RealMatrix.pullOK (hw : RealMatrix W) (ha : RealMatrix A) :
    PullOK s t A W := .inr (.inl ⟨hw, ha⟩)

lemma SimpleCols.pullOK (h : SimpleCols s A) : PullOK s t A W := .inr (.inr h)

lemma SimpleCols.of_no_cols (h : A.Cols J)
    (hj : ∀ j ∈ J, j.isDiv s = false → j.color ≠ .M) :
    SimpleCols s A where
  single := by
    intro j oj mj i k _
    exact .inl (h fun e => hj j e oj mj)
  pure := by
    intro j oj mj i
    rw [h fun e => hj j e oj mj]
    exact .inl rfl

lemma AllDiv.simpleCols (d : AllDiv J) (h : A.Cols J) :
    SimpleCols true A :=
  .of_no_cols h fun _ hj oj => by simp [d hj] at oj

lemma AllDiv.pullOK (d : AllDiv J) (h : A.Cols J) :
    PullOK true t A W := (d.simpleCols h).pullOK

lemma SimpleCols.diag {f : Axis → ℂ}
    (h : ∀ j ∈ J, j.isDiv s = false → j.color = .M → (f j).re = 0 ∨ (f j).im = 0) :
    SimpleCols s (diag J f) where
  single := by
    intro j _ _ i k ne
    by_cases hi : i = j
    · right
      rw [diag_apply, ite_eq_right fun hk => ne (hi.trans hk.2.symm)]
    · left
      rw [diag_apply, ite_eq_right fun e => hi e.2]
  pure := by
    intro j oj mj i
    rw [diag_apply]
    split
    · rename_i e
      rcases e with ⟨hi, rfl⟩
      exact h _ hi oj mj
    · exact .inl rfl

lemma SimpleCols.proj : SimpleCols s (projW J) :=
  .diag fun _ _ _ _ => .inr rfl

lemma PullOK.proj : PullOK s t (projW J) W := SimpleCols.proj.pullOK

lemma SimpleCols.lev {d : ℚ} : SimpleCols s (lev J d) :=
  .diag fun _ _ _ _ => .inr (by split <;> simp)

lemma PullOK.lev {d : ℚ} : PullOK s t (lev J d) W := SimpleCols.lev.pullOK

lemma SimpleCols.graph {f : Axis → Axis} (h : Set.InjOn f J) :
    SimpleCols s (graphW J f) where
  single := by
    intro j _ _ i k ne
    rw [graph_apply, graph_apply]
    by_cases hi : i ∈ J ∧ f i = j
    · right
      rw [ite_eq_right fun hk => ne (h hi.1 hk.1 (hi.2.trans hk.2.symm))]
    · exact .inl (ite_eq_right hi)
  pure := by
    intro j _ _ i
    right
    rw [graph_apply]
    split <;> rfl

lemma Renames.pullOK {f : Axis → Axis} (h : Renames J f) :
    PullOK s t (graphW J f) W :=
  (SimpleCols.graph h.inj).pullOK

/-- Ordinary M coefficients are real or pure imaginary. -/
def PureRow (t : Bool) (x : MarkRow) : Prop :=
  ∀ ⦃i : Axis⦄, i.isDiv t = false → i.color = .M →
    (x i).re = 0 ∨ (x i).im = 0

variable {x : MarkRow} {c : Color}

lemma BlockRow.pureRow_E (h : BlockRow .E x) : PureRow t x :=
  fun _ _ _ => .inr (h.real rfl _)

lemma RealRow.pureRow (h : RealRow c x) : PureRow true x := by
  intro i hi _
  rw [h.divided hi]
  exact .inl rfl

lemma Axis.pureRow (i : Axis) : PureRow t i.row := by
  intro j _ _
  right
  rw [i.row_apply]
  split <;> rfl

lemma PureRow.rowAt (h : PureRow s x) (i : Axis) : SimpleCols s (rowAt i x) where
  single := by
    intro j _ _ k l ne
    by_cases hk : k = i
    · right
      rw [rowAt_apply, ite_eq_right fun e => ne (hk.trans e.symm)]
    · left
      rw [rowAt_apply, ite_eq_right hk]
  pure := by
    intro j oj mj k
    rw [rowAt_apply]
    split
    · exact h oj mj
    · exact .inl rfl

lemma SimpleCols.pureRow (h : SimpleCols s A) (i : Axis) : PureRow s (A.rf i) :=
  fun _ oj mj => h.pure oj mj i

end OAI.NumberTheory.BSD
