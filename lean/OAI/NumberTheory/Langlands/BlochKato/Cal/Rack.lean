module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack
public import Mathlib.Data.Fintype.Sum

/-!
# Join two racks of marker blocks

For covariance charts, a join `Join a b c` means we identify the coordinates
of rack c with the concatenation a,b respecting the stack decorations.
Joins permit reindexing (everywhere including insertion into empty).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

/-- Bundled stack. -/
structure Rack {κ : Type} (E : κ → Type) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  stack : Stack E ι

attribute [instance] Rack.fintype Rack.decEq

variable {κ : Type} {E : κ → Type}

abbrev Rack.nil (E : κ → Type) : Rack E where
  ι := Empty
  stack := .nil ..

abbrev Rack.single (E : κ → Type) (k : κ) [Fintype (E k)] [DecidableEq (E k)] : Rack E where
  ι := E k
  stack := .single ..

abbrev Rack.sum (a b : Rack E) : Rack E where
  ι := a.ι ⊕ b.ι
  stack := a.stack.sum b.stack

/-- Coordinate-preserving identification, allowing reindexing.
All blocks on the two sides embed into blocks by assumption.
When each kind has nonempty shape this says exactly that those on the two sides
are in bijection with those in the target. -/
structure Join (a b c : Rack E) where
  equiv : a.ι ⊕ b.ι ≃ c.ι
  left_mem : ∀ {x}, x ∈ a.stack →
    x.push (Function.Embedding.inl.trans equiv.toEmbedding) ∈ c.stack
  right_mem : ∀ {y}, y ∈ b.stack →
    y.push (Function.Embedding.inr.trans equiv.toEmbedding) ∈ c.stack

namespace Join
variable {a b c : Rack E}

def left (j : Join a b c) : a.ι ↪ c.ι :=
  Function.Embedding.inl.trans j.equiv.toEmbedding

def right (j : Join a b c) : b.ι ↪ c.ι :=
  Function.Embedding.inr.trans j.equiv.toEmbedding

@[ext]
theorem ext {j j' : Join a b c} (hl : ∀ i, j.left i = j'.left i)
    (hr : ∀ i, j.right i = j'.right i) : j = j' := by
  have : j.equiv = j'.equiv := Equiv.ext fun
    | .inl i => hl i
    | .inr i => hr i
  cases j; cases j'; congr

def plain (a b : Rack E) : Join a b (a.sum b) where
  equiv := .refl _
  left_mem h := Stack.mem_sum_inl h
  right_mem h := Stack.mem_sum_inr h

def nil (a : Rack E) : Join a (.nil E) a where
  equiv := Equiv.sumEmpty a.ι Empty
  left_mem h := h
  right_mem := by intro y h; cases h

def swap (j : Join a b c) : Join b a c where
  equiv := (Equiv.sumComm ..).trans j.equiv
  left_mem := j.right_mem
  right_mem := j.left_mem

/-- The target stack is the concatenation reindexed. -/
theorem stack [∀ k, Nonempty (E k)] (j : Join a b c) :
    (a.stack.sum b.stack).reindex j.equiv = c.stack := by
  apply Stack.eq_of_subset
  rintro _ ⟨_, (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩), rfl⟩
  · exact j.left_mem hx
  · exact j.right_mem hx

variable {ab bc ac t : Rack E}

/-- Two-stage insertion versus inserting as one block. -/
structure Assoc (j : Join a b ab) (k : Join ab c t) (g : Join b c bc)
    (h : Join a bc t) : Prop where
  one (i) : k.left (j.left i) = h.left i
  two (i) : k.left (j.right i) = h.right (g.left i)
  three (i) : k.right i = h.right (g.right i)

/-- Group two insertions as one. -/
def group (j : Join a b ab) (k : Join ab c t) : Join a (b.sum c) t where
  equiv := (Equiv.sumAssoc ..).symm.trans
    ((Equiv.sumCongr j.equiv (.refl _)).trans k.equiv)
  left_mem h := k.left_mem (j.left_mem h)
  right_mem := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact k.left_mem (j.right_mem hx)
    · exact k.right_mem hx

lemma assoc_group (j : Join a b ab) (k : Join ab c t) : Assoc j k (.plain ..) (j.group k) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Last insertion when ungrouping. -/
def ungroup (g : Join b c bc) (h : Join a bc t) : Join (a.sum b) c t where
  equiv := (Equiv.sumAssoc ..).trans
    ((Equiv.sumCongr (.refl _) g.equiv).trans h.equiv)
  left_mem := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact h.left_mem hx
    · exact h.right_mem (g.left_mem hx)
  right_mem hx := h.right_mem (g.right_mem hx)

lemma assoc_ungroup (g : Join b c bc) (h : Join a bc t) :
    Assoc (.plain ..) (g.ungroup h) g h :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Exchange two insertions. -/
structure Square (j : Join a b ab) (k : Join ab c t) (l : Join a c ac)
    (m : Join ac b t) : Prop where
  one (i) : k.left (j.left i) = m.left (l.left i)
  two (i) : k.left (j.right i) = m.right i
  three (i) : k.right i = m.left (l.right i)

lemma Square.symm {j : Join a b ab} {k : Join ab c t} {l : Join a c ac}
    {m : Join ac b t} (e : Square j k l m) : Square l m j k :=
  ⟨fun _ ↦ (e.one _).symm, fun _ ↦ (e.three _).symm, fun _ ↦ (e.two _).symm⟩

/-- Last insertion when exchanging them. -/
def exchange (j : Join a b ab) (k : Join ab c t) : Join (a.sum c) b t :=
  (plain b c).swap.ungroup (j.group k)

lemma square_exchange (j : Join a b ab) (k : Join ab c t) :
    Square j k (.plain ..) (j.exchange k) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Join

end OAI.NumberTheory.Langlands.BlochKato.Cal
