module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Small codes for finite index types

For cell matrices, we want finite indexing sets *definitionally* unit, product,
disjoint union, without quantifying over a whole universe. Designed for `simp`:
`simp only [Fidx.el, Fidx.fintype]` reduces types and instances to underlying.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

inductive Fidx : Type
  | zero : Fidx
  | one : Fidx
  | cube : ℕ → Fidx
  | fin : ℕ → Fidx
  | sum : Fidx → Fidx → Fidx
  | prod : Fidx → Fidx → Fidx

@[instance_reducible] def Fidx.el : Fidx → Type
  | zero => Empty
  | cube n => Fin n → Bool
  | one => Unit
  | fin n => Fin n
  | sum a b => a.el ⊕ b.el
  | prod a b => a.el × b.el

instance : CoeSort Fidx Type := ⟨Fidx.el⟩

instance Fidx.fintype : ∀ a : Fidx, Fintype a
  | zero => inferInstanceAs (Fintype Empty)
  | cube n => inferInstanceAs (Fintype (Fin n → Bool))
  | one => inferInstanceAs (Fintype Unit)
  | fin n => inferInstanceAs (Fintype (Fin n))
  | sum a b =>
    letI := Fidx.fintype a; letI := Fidx.fintype b
    inferInstanceAs (Fintype (a ⊕ b))
  | prod a b =>
    letI := Fidx.fintype a; letI := Fidx.fintype b
    inferInstanceAs (Fintype (a × b))

end OAI.CategoryTheory.Langlands
