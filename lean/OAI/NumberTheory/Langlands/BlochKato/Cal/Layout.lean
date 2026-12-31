module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Marker
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Port

/-!
# Layouts for matching

A layout has internal slots in a row of scalar coordinates (`I`). Each of
these coordinates has a corresponding *location* among all the coordinates
(`C`). The remaining coordinates are external scalars (tagged early or late).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open port

variable {R J : Type}

/-- Internal tag. `aid r j l` is the matrix source of the D marker. -/
inductive Tag (R J : Type)
| showM (m : Marker R J)
| aid (r : R) (j : J) (l : Fin 20)
deriving Fintype, DecidableEq

abbrev Tag.rep : Tag R J → Option R
  | .showM m => m.kind.rep
  | .aid r _ _ => some r

abbrev Tag.dim (n : R → ℕ) (t : Tag R J) := optDim n t.rep

abbrev Tag.shape (n : R → ℕ) (t : Tag R J) := Sq (t.dim n)

/-- Internal slot plan. `late` is only used on the external coordinates. -/
structure Layout {κ : Type} (E : κ → Type) (I C : Type) where
  stack : Stack E I
  loc : I ↪ C
  late : C → Bool

variable {κ : Type} {E : κ → Type} {I C I' C' : Type}

namespace Layout

/-- Predicate that a port is a slot location. -/
def Has (L : Layout E I C) (k : κ) (p : E k ↪ C) : Prop :=
  ∃ s, (⟨k,s⟩ : Block E I) ∈ L.stack ∧ s.trans L.loc = p

/-- Predicate that a coordinate is external. -/
def Free (L : Layout E I C) (x : C) : Prop := ∀ i, L.loc i ≠ x

def inner (S : Stack E I) : Layout E I I := ⟨S, .refl _, fun _ => false⟩

def outer (E : κ → Type) (late : C → Bool) : Layout E Empty C :=
  ⟨.nil .., ⟨Empty.elim, fun {x} => Empty.elim x⟩, late⟩

def sum (L : Layout E I C) (M : Layout E I' C') :
    Layout E (I ⊕ I') (C ⊕ C') :=
  ⟨L.stack.sum M.stack, L.loc.sumMap M.loc, Sum.elim L.late M.late⟩

variable {k l : κ} {p : E k ↪ C} {q : E l ↪ C} {x : C} {L : Layout E I C}

lemma Has.apart (h : L.Has k p) (g : L.Has l q) (d : k ≠ l) : Apart p q := by
  obtain ⟨_,h,rfl⟩ := h
  obtain ⟨_,g,rfl⟩ := g
  intro i j e
  exact d (congrArg Block.kind (L.stack.uniq h g (L.loc.injective e)))

lemma Free.apart (g : L.Free x) (h : L.Has k p) : Apart (one x) p := by
  obtain ⟨_,_,rfl⟩ := h
  exact fun _ _ => (g _).symm

lemma Has.inl (h : L.Has k p) (M : Layout E I' C') :
    (L.sum M).Has k (p.trans .inl) := by
  obtain ⟨s,h,rfl⟩ := h
  exact ⟨_, Stack.mem_sum_inl h, rfl⟩

lemma Has.inr (h : L.Has k p) (M : Layout E I' C') :
    (M.sum L).Has k (p.trans .inr) := by
  obtain ⟨s,h,rfl⟩ := h
  exact ⟨_, Stack.mem_sum_inr h, rfl⟩

lemma Free.inl (g : L.Free x) (M : Layout E I' C') :
    (L.sum M).Free (.inl x) := by
  rintro (_ | _) e
  · exact g _ (Sum.inl.inj e)
  · cases e

lemma Free.inr (g : L.Free x) (M : Layout E I' C') :
    (M.sum L).Free (.inr x) := by
  rintro (_ | _) e
  · cases e
  · exact g _ (Sum.inr.inj e)

lemma outer_free (E : κ → Type) (b : C → Bool) (x : C) :
    (outer E b).Free x := fun i => Empty.elim i

def full (E : κ → Type) : Layout E (Σ k, E k) (Σ k, E k) :=
  inner (.sigma (Stack.single E))

lemma full_has (E : κ → Type) (k : κ) :
    (full E).Has k (.sigmaMk k) := by
  refine ⟨.sigmaMk k, ?_, rfl⟩
  exact Stack.mem_sigma.mpr ⟨k,_,rfl,rfl⟩

end Layout

end OAI.NumberTheory.Langlands.BlochKato.Cal
