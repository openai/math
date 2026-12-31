module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rho

/-! Parametrizing a word's basis by colorings of an arbitrary finite set. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n : ℕ} {E : Type}

/-- Label word positions by `ι`, with the indices in each step identified
with a common set `α`. -/
structure Chart (A : Word n E) (ι α : Type) where
  pos : ι ≃ Fin A.length
  step : ι → Step n E
  get : ∀ i, A.get (pos i) = step i
  point : ∀ i, α ≃ (step i).Idx

namespace Chart

variable {A : Word n E} {ι α : Type}

section
variable (c : Chart A ι α)

/-- Order of the chart labels. -/
def order : List ι := List.ofFn c.pos.symm

/-- Colorings as basis indices. -/
def index : (ι → α) ≃ Idxs A :=
  Equiv.piCongr c.pos fun i =>
    (c.point i).trans (Equiv.cast (congrArg Idx (c.get i).symm))

lemma index_pos (x : ι → α) (i) :
    c.index x (c.pos i) = Equiv.cast (congrArg Idx (c.get i).symm) (c.point i (x i)) := by
  simp [index]

private lemma cast_idx₂ {R : Type*} (f : (s : Step n E) → s.Idx → s.Idx → R)
    {s t} (h : s = t) (a b : t.Idx) :
    f s (Equiv.cast (congrArg Idx h.symm) a) (Equiv.cast (congrArg Idx h.symm) b) = f t a b := by
  cases h; rfl

lemma index_pos_val (x : ι → α) (i) :
    (c.index x (c.pos i)).val = (c.point i (x i)).val := by
  rw [index_pos]
  exact cast_idx₂ (fun _ a _ => a.val) (c.get i) _ (c.point i (x i))

lemma coords (x : ι → α) :
    Idxs.coords (c.index x) = c.order.map (fun i => (c.point i (x i)).val) := by
  rw [Idxs.coords, order, List.map_ofFn]
  congr 1
  funext j
  obtain ⟨i, rfl⟩ := c.pos.surjective j
  rw [index_pos_val, Function.comp_apply, Equiv.symm_apply_apply]

lemma prod₂ {R : Type*} [CommMonoid R] [Fintype ι]
    (f : (s : Step n E) → s.Idx → s.Idx → R) (x y : ι → α) :
    ∏ j, f _ (c.index x j) (c.index y j) =
      ∏ i, f (c.step i) (c.point i (x i)) (c.point i (y i)) := by
  rw [← c.pos.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [index_pos, index_pos, cast_idx₂ f (c.get i)]

lemma rho_index {R : Type} [CommRing R] [Fintype ι] (g : D n E R) (x y : ι → α) :
    rho A g (c.index x) (c.index y) =
      ∏ i, exterior _ g (c.point i (x i)) (c.point i (y i)) :=
  c.prod₂ (fun s => exterior s g) ..

end

section OfFn

variable {m : ℕ}

/-- Chart in natural order. -/
def ofFn (s : Fin m → Step n E) (point : ∀ i, α ≃ (s i).Idx)
    (h : List.ofFn s = A) : Chart A (Fin m) α where
  pos := finCongr (by rw [← h, List.length_ofFn])
  step := s
  get i := by subst A; simp
  point := point

lemma coords_ofFn (s : Fin m → Step n E) (point : ∀ i, α ≃ (s i).Idx)
    (h : List.ofFn s = A) (x : Fin m → α) :
    Idxs.coords ((ofFn s point h).index x) =
      List.ofFn (fun i => (point i (x i)).val) := by
  rw [coords, order, List.map_ofFn]
  rw [List.ofFn_congr (show A.length = m by rw [← h, List.length_ofFn])]
  rfl

end OfFn
end Chart

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
