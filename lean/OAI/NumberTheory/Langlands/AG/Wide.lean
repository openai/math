module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.BivWide

/-! # Products of flat maps -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
    {X : Space k} {ι : Type} [ft : Fintype ι] {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}
    {d : ι → ℕ}

open Space.wide

lemma BSmooth.wide (h : ∀ i, BSmooth (f i) (d i)) :
    BSmooth (π f) (∑ i, d i) := by
  classical
  induction ι, ft using Space.wide.inductionF with
  | empty => simpa using (BSmooth.iso (π f))
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [Fintype.sum_eq_add_sum_subtype_ne d i, ← rest_π f (Subtype.val (p := (· ≠ i)))]
    exact ((h i).base (isPullback f i)).comp (ih i (fun j => h j))

lemma BFlat.wide (h : ∀ i, BFlat (f i) (d i)) :
    BFlat (π f) (∑ i, d i) := by
  classical
  induction ι, ft using Space.wide.inductionF with
  | empty => simpa using (BSmooth.iso (π f)).flat
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [Fintype.sum_eq_add_sum_subtype_ne d i, ← rest_π f (Subtype.val (p := (· ≠ i)))]
    exact ((h i).base (isPullback f i)).comp (ih i (fun j => h j))


lemma flatOp_wide (h : ∀ i, BFlat (f i) (d i)) :
    flatOp (π f) = Op.wide (fun i => flatOp (f i)) := by
  classical
  induction ι, ft using Space.wide.inductionF with
  | empty => rw [Op.wide_empty, flatOp_iso]
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [Op.wide_step _ i rfl, ← ih i (fun j => h j), flatOp_base (h i),
        flatOp_thenAs (BFlat.wide (fun j : Tail i => h j)) ((h i).base (isPullback f i))]

end OAI.NumberTheory.Langlands.AG
