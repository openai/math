module

public import Mathlib.Logic.Embedding.Set

/-!
Axis names and supporting block for a finite matrix window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Function

/-- Axis window and ambient support. -/
@[ext] structure AxBlock (A I : Type) where
  k : I ↪ A
  s : Set A
  mem : ∀ i, k i ∈ s

namespace AxBlock

variable {A A' I J K : Type}

/-- Passive enlargement along an embedding of axes, possibly increasing support too. -/
structure Sub (B : AxBlock A I) (e : I ↪ J) (B' : AxBlock A J) : Prop where
  subset : B.s ⊆ B'.s
  eq : ∀ i, B'.k (e i) = B.k i

variable {e : I ↪ J} {e' : J ↪ K} {B : AxBlock A I} {B' : AxBlock A J} {B'' : AxBlock A K}

theorem Sub.refl (B : AxBlock A I) : B.Sub (.refl _) B := ⟨Set.Subset.rfl, fun _ => rfl⟩

theorem Sub.trans (h : B.Sub e B') (h' : B'.Sub e' B'') : B.Sub (e.trans e') B'' :=
  ⟨h.subset.trans h'.subset, fun i => (h'.eq _).trans (h.eq i)⟩

theorem range_subset (B : AxBlock A I) : Set.range B.k ⊆ B.s :=
  Set.range_subset_iff.mpr B.mem

theorem Sub.unique (h : B.Sub e B') {e₂} (h₂ : B.Sub e₂ B') : e = e₂ := by
  ext i
  exact B'.k.injective ((h.eq i).trans (h₂.eq i).symm)

theorem Sub.disjoint {e₂ : K ↪ J} (h : B.Sub e B') (h₂ : B''.Sub e₂ B')
    (hd : Disjoint B.s B''.s) : Disjoint (Set.range e) (Set.range e₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hij⟩
  apply Set.disjoint_left.mp hd (B.mem i)
  rw [← h.eq, ← hij, h₂.eq]
  exact B''.mem _

/-- Minimal support. -/
def of (k : I ↪ A) : AxBlock A I := ⟨k, Set.range k, fun i => ⟨i, rfl⟩⟩

@[simp] theorem of_k (k : I ↪ A) : (of k).k = k := rfl
@[simp] theorem of_s (k : I ↪ A) : (of k).s = Set.range k := rfl

theorem of_sub (B : AxBlock A I) : (of B.k).Sub (.refl _) B := ⟨B.range_subset, fun _ => rfl⟩

/-- Map axis names and support. -/
def map (B : AxBlock A I) (f : A ↪ A') : AxBlock A' I :=
  ⟨B.k.trans f, f '' B.s, fun i => Set.mem_image_of_mem _ (B.mem i)⟩

@[simp] theorem map_k (f : A ↪ A') : (B.map f).k = B.k.trans f := rfl
@[simp] theorem map_s (f : A ↪ A') : (B.map f).s = f '' B.s := rfl

theorem Sub.map (h : B.Sub e B') (f : A ↪ A') : (B.map f).Sub e (B'.map f) :=
  ⟨Set.image_mono h.subset, fun i => congrArg f (h.eq i)⟩

theorem disjoint_map (f : A ↪ A') (h : Disjoint B.s B'.s) :
    Disjoint (B.map f).s (B'.map f).s := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain rfl := f.injective hyx
  exact Set.disjoint_left.mp h hx hy

end AxBlock

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
