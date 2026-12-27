module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Arrays

/-!
# Repetition of arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

lemma Rows.Refines.comp
    {α β : Type} [Fintype α] [Fintype β] {V : C}
    {r : Rows ι X Y} {s : Rows κ Y Z} {a : Rows α X V} {b : Rows β Y V} {c : Rows μ Z V}
    (h : r.Refines a b) (k : s.Refines b c) : (r.prod s).Refines a c := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨(Equiv.prodAssoc ..).trans ((Equiv.prodCongr (.refl _) f).trans e), fun i j => ?_⟩
  rw [prod_π, Category.assoc, hf, he]
  rfl

namespace Tray

/-- A coordinated repetition of one tray inside another. -/
structure Repeat (a b : Tray C) where
  ι : Type
  [fintype : Fintype ι]
  rows (X : C) : Rows ι (a.obj X) (b.obj X)
  grid (X : C) : (rows X).Refines (a.rows X) (b.rows X)
  along {X Y : C} (f : X ⟶ Y) : (rows X).Matches (rows Y) (a.map f) (b.map f)

attribute [instance] Repeat.fintype

variable (a b : Tray C)

def left : (a.comp b).Repeat a where
  ι := b.ι
  rows _ := b.rows _
  grid := a.refines_left b
  along _ := b.uniform _

def right : (a.comp b).Repeat b where
  ι := a.ι
  rows X := (a.rows X).fmap b.toFunctor
  grid := a.refines_right b
  along f := (a.uniform f).fmap b.toFunctor

namespace Repeat

variable {a b} {c : Tray C} (r : a.Repeat b)

open scoped ZeroObject in
lemma card : a.n = Fintype.card r.ι * b.n :=
  (r.grid 0).card

def comp (s : b.Repeat c) : a.Repeat c where
  ι := r.ι × s.ι
  rows X := (r.rows X).prod (s.rows X)
  grid X := (r.grid X).comp (s.grid X)
  along f := (r.along f).prod (s.along f)

lemma align (A : Act σ X) (s) : (r.rows X).Aligns (A.array a) (A.array b) s :=
  (r.grid X).aligns (A.align_array ..) (A.align_array ..)

end Repeat

variable {J : Type*} (a : J → Tray C)

/-- The array on the product of the axes indexed by a list. -/
def box : List J → Tray C
  | [] => unit C
  | i::l => (box l).comp (a i)

lemma box_pos (l : List J) (h : ∀ i, 0 < ((a i).n)) : 0 < ((box a l).n) := by
  induction l with
  | nil => simp [box]
  | cons i l ih =>
    rw [box,n_comp]
    exact mul_pos (h i) ih

open scoped Classical

/-- Repeat along one axis (use with nodup lists). -/
def axis (i : J) : (l : List J) → i ∈ l → (box a l).Repeat (a i)
  | [], h => False.elim (List.not_mem_nil h)
  | j::l, h => if e : i = j then
      show ((box a l).comp (a j)).Repeat (a i) from by subst i; exact right ..
    else (left ..).comp (axis i l ((List.mem_cons.mp h).resolve_left e))

lemma axis_head (i l h) : axis a i (i::l) h = right (box a l) (a i) := by
  rw [axis,_root_.dite_eq_left rfl]

lemma axis_tail {i j : J} {l} (h : i ∈ l) (e : i ≠ j) :
    axis a i (j::l) (by simp [h]) =
      (left (box a l) (a j)).comp (axis a i l h) := by
  rw [axis,_root_.dite_eq_right e]

end Tray
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
