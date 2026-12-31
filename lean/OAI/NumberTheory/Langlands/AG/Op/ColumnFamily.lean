module

public import OAI.NumberTheory.Langlands.AG.Op.ColumnCap
public import OAI.NumberTheory.Langlands.AG.BivTuple

/-!
# Tuple orientations and Tate decompositions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {I : Type} [Fintype I]

open Classical

def caps {Y : I → Space k} (a : ∀ i, A (Y i)) : A (pi Y) :=
  ∏ i, A.pull (pi.π Y i) (a i)

lemma caps_split [DecidableEq I] {Y : I → Space k} (a : ∀ i, A (Y i)) (i : I) :
    caps a = A.pull (pi.separate Y i)
      (A.pull prod.fst (a i) * A.pull prod.snd (caps (fun j : wide.Tail i => a j))) := by
  unfold caps
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, map_mul, map_prod, map_prod]
  simp only [← A.pull_comp]
  rfl

lemma columns_caps {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] {X Y : I → Space k}
    {f : ∀ i, Y i ⟶ X i} {a : ∀ i, J i → A (Y i)} {o : ∀ i, Op (f i)}
    (h : ∀ i, Columns (fun j => capOut (a i j) _ (o i))) :
    Columns (fun j : (∀ i, J i) => capOut (caps fun i => a i (j i)) _ (family o)) := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    have := pi.map_iso f isEmptyElim
    rw [family_empty]
    simp only [caps, Fintype.prod_empty, capOut_one (.iso _)]
    exact Columns.equiv _
  | inr e =>
    let i := Classical.choice e
    rw [family_step o i rfl]
    have ih := columns_caps (I := wide.Tail i) (f := fun j => f j)
      (a := fun j => a j) (o := fun j => o j) (fun j : wide.Tail i => h j)
    simp only [fun a => caps_split a i]
    have q := (((h i).outer ih).base (pi.separate_pb i f)).reindex (Equiv.piSplitAt i J)
    simp only [outer_capOut (h i).rep ih.rep, capOut_base _ ((h i).rep.prod_map ih.rep)] at q
    exact q
termination_by Nat.card I
decreasing_by exact wide.tail_lt _

lemma columns_tuple [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    {Y : I → Space k} {a : ∀ i, J i → A (Y i)} {o : ∀ i, Op (Y i).toPt}
    (h : ∀ i, Columns (fun j => capOut (a i j) _ (o i))) :
    Columns (fun j : (∀ i, J i) => capOut (caps fun i => a i (j i)) _ (tuple o)) := by
  have q := columns_caps h
  have := q.base (center_pb Y)
  simp only [capOut_base _ q.rep, A.pull_id] at this
  exact this

end OAI.NumberTheory.Langlands.AG.Op
