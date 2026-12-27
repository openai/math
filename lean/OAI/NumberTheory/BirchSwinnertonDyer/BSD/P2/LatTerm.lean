module

public import Mathlib.Order.Lattice

/-!
Finite lattice terms for transferring tables of lengths of cuts.
We don't include constants ⊤ and ⊥, so that these commute with
homomorphisms preserving just binary meets and binary joins.
-/

@[expose] public section

universe u v w

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

inductive LatTerm (ι : Type u) where
  | atom (i : ι)
  | inf (a b : LatTerm ι)
  | sup (a b : LatTerm ι)

namespace LatTerm

variable {ι : Type u} {κ : Type v} {L : Type w}

instance : Min (LatTerm ι) := ⟨inf⟩
instance : Max (LatTerm ι) := ⟨sup⟩

@[simp] def eval [Min L] [Max L] (f : ι → L) : LatTerm ι → L
  | atom i => f i
  | inf a b => eval f a ⊓ eval f b
  | sup a b => eval f a ⊔ eval f b

abbrev subst (f : ι → LatTerm κ) : LatTerm ι → LatTerm κ :=
  eval f

def map (f : ι → κ) : LatTerm ι → LatTerm κ :=
  subst (atom ∘ f)

variable [Min L] [Max L]

@[simp] theorem eval_min (f : ι → L) (a b : LatTerm ι) :
    (a ⊓ b).eval f = a.eval f ⊓ b.eval f := rfl

@[simp] theorem eval_max (f : ι → L) (a b : LatTerm ι) :
    (a ⊔ b).eval f = a.eval f ⊔ b.eval f := rfl

@[simp] theorem eval_subst (f : ι → LatTerm κ) (g : κ → L) (t : LatTerm ι) :
    (t.subst f).eval g = t.eval (fun i => (f i).eval g) := by
  unfold subst
  induction t <;> simp_all

@[simp] theorem eval_map (f : ι → κ) (g : κ → L) (t : LatTerm ι) :
    (t.map f).eval g = t.eval (fun i => g (f i)) := by
  rw [map, eval_subst]; rfl

theorem map_eval {M : Type*} [Min M] [Max M] (h : L → M)
    (hi : ∀ x y, h (x ⊓ y) = h x ⊓ h y)
    (hs : ∀ x y, h (x ⊔ y) = h x ⊔ h y)
    (f : ι → L) (t : LatTerm ι) :
    h (t.eval f) = t.eval (fun i => h (f i)) := by
  induction t <;> simp_all

end LatTerm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
