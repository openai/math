module

public import OAI.NumberTheory.Langlands.AG.Limits
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fin.SuccPred

/-!
# Affine simplices indexed by vertex count

Face map inserting coordinate zero, and in general the cosimplicial
(and symmetric) structure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}
    {n m l : ℕ}

variable (k) in
/-- The affine simplex on n vertices, empty if n=0. -/
def simplex (n : ℕ) : Space k where
  obj R := {x : Fin n → R // ∑ i, x i = 1}
  map f x := ⟨fun i => f (x.val i), by rw [←map_sum, x.prop, map_one]⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

namespace simplex

@[simp]
lemma map_coord (f : A ⟶ B) (x : simplex k n A) (i : Fin n) :
    ((simplex k n).map f x).val i = f (x.val i) := rfl

@[ext] lemma ext {x y : simplex k n A} (h : ∀ i, x.val i = y.val i) : x=y := Subtype.ext (funext h)

set_option backward.isDefEq.respectTransparency.types false in
def arrow (e : Fin n → Fin m) : simplex k n ⟶ simplex k m where
  app x := ⟨fun j => ∑ i, if e i = j then x.val i else 0, by
    rw [Finset.sum_comm]; simpa using x.prop⟩
  naturality f x := by
    ext j
    simp [apply_ite f]

lemma arrow_coord (e : Fin n → Fin m) (x : simplex k n A) (j : Fin m) :
    ((arrow e).app x).val j = ∑ i, if e i = j then x.val i else 0 := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma comp (e : Fin n → Fin m) (e' : Fin m → Fin l) :
    arrow (k:=k) e ≫ arrow e' = arrow (e' ∘ e) := by
  apply Space.hom_ext
  intro A x
  ext j
  simp only [comp_app,arrow_coord, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

variable {e : Fin n → Fin m}

lemma arrow_in (h : Function.Injective e) (x : simplex k n A) (i : Fin n) :
    ((arrow e).app x).val (e i) = x.val i := by simp [arrow_coord, h.eq_iff]

lemma id_arrow : arrow (k:=k) (@id (Fin n)) = 𝟙 _ := by
  exact Space.hom_ext fun _ x => ext fun i => arrow_in Function.injective_id x i

lemma arrow_out (x : simplex k n A) {j} (h : j ∉ Set.range e) :
    ((arrow e).app x).val j = 0 := by
  simp [arrow_coord, show ∀ i, e i ≠ j from fun i eq => h ⟨i, eq⟩]

lemma arrow_inj (h : Function.Injective e) :
    Function.Injective ((arrow (k:=k) e).app (A:=A)) :=
  fun _ _ hxy => ext fun i => by rw [←arrow_in h, hxy, arrow_in h]

lemma relift (h : Function.Injective e) {y : simplex k m A}
    (hy : ∀ j ∉ Set.range e, y.val j = 0) :
    ∃ x, (arrow e).app x = y := by
  have hx : ∑ i, y.val (e i) = 1 :=
    (Fintype.sum_of_injective e h _ _ hy (fun _ => rfl)).trans y.prop
  refine ⟨⟨_,hx⟩, ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    erw [arrow_in h]
  · erw [arrow_out _ hj, hy _ hj]

/-- Codimension-one face. -/
abbrev facet (i : Fin (n+1)) : simplex k n ⟶ simplex k (n+1) := arrow i.succAbove

@[simp] lemma zero_facet (i : Fin (n+1)) (x : simplex k n A) :
    ((facet i).app x).val i = 0 :=
  arrow_out _ (by simp)

lemma relift_facet (i : Fin (n+1)) {y : simplex k (n+1) A} (hy : y.val i = 0) :
    ∃ x, (facet i).app x = y :=
  relift (Fin.succAbove_right_injective) fun j hj => by simp at hj; rwa [hj]

end simplex

/-- Ambient space for cycles. -/
abbrev pad (X : Space k) (n : ℕ) := X ×ₛ simplex k n

/-- Horizontal map. -/
abbrev along (f : X ⟶ Y) (n : ℕ) : pad X n ⟶ pad Y n :=
  prod.map f (𝟙 _)

/-- Vertical map. -/
abbrev rush (X : Space k) (e : Fin n → Fin m) : pad X n ⟶ pad X m :=
  prod.map (𝟙 _) (simplex.arrow e)
