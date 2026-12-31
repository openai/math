module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Change one coordinate at a time
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

section

variable {ι : Type*} {L : ι → Type*} [∀ i, LE (L i)]

/-- Increase at coordinate `i`, with other coordinates unchanged. -/
structure Bump (i : ι) (x y : ∀ i, L i) : Prop where
  le : x ≤ y
  eq {j : ι} : j ≠ i → x j = y j

namespace Bump

variable {i : ι} {x y : ∀ i, L i}

lemma map {M : ι → Type*} [∀ i, LE (M i)] (h : Bump i x y)
    (f : ∀ i, L i → M i) (hf : ∀ i {a b}, a ≤ b → f i a ≤ f i b) :
    Bump i (fun j => f j (x j)) (fun j => f j (y j)) :=
  ⟨fun j => hf j (h.le j), fun hj => congrArg _ (h.eq hj)⟩

lemma update_eq [DecidableEq ι] (h : Bump i x y) : Function.update x i (y i) = y := by
  funext j
  by_cases hj : j = i
  · subst j; exact Function.update_self ..
  rw [Function.update_of_ne hj, h.eq hj]

end Bump

end

/-- Each coordinate is taken from the first or second argument. -/
def CornerOf {ι : Type*} {L : ι → Type*} (x y z : ∀ i, L i) : Prop :=
  ∀ i, z i = x i ∨ z i = y i

variable {ι : Type*} {L : ι → Type*} [∀ i, Preorder (L i)] {x y z : ∀ i, L i}

lemma CornerOf.left (h : CornerOf x y z) (hxy : x ≤ y) : x ≤ z := by
  intro i
  rcases h i with hi | hi
  · exact hi.ge
  · exact (hxy i).trans_eq hi.symm

lemma CornerOf.right (h : CornerOf x y z) (hxy : x ≤ y) : z ≤ y := by
  intro i
  rcases h i with hi | hi
  · exact hi.trans_le (hxy i)
  · exact hi.le

namespace Bump

lemma update [DecidableEq ι] {i : ι} {a : L i} (ha : x i ≤ a) :
    Bump i x (Function.update x i a) where
  le j := by
    by_cases hj : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
  eq hj := (Function.update_of_ne hj ..).symm

/-- Transport `P` along a path from `x` to `y`, raising one coordinate at a time.
Steps with identical endpoints needn't be handled. -/
lemma walk [Finite ι] (hxy : x ≤ y) (P : (∀ i, L i) → Prop)
    (base : P x)
    (step : ∀ i u v, CornerOf x y u → CornerOf x y v → Bump i u v →
      u i = x i → v i = y i → x i ≠ y i → P u → P v) : P y := by
  classical
  cases nonempty_fintype ι
  let z (s : Finset ι) (i : ι) := if i ∈ s then y i else x i
  have h (s) : CornerOf x y (z s) := fun i => by dsimp [z]; split <;> simp
  have hP (s) : P (z s) := by
    induction s using Finset.induction_on with
    | empty => simpa [z] using base
    | insert i s hi ih =>
      have hi₀ : z s i = x i := ite_eq_right hi
      have hi₁ : z (insert i s) i = y i := ite_eq_left (Finset.mem_insert_self ..)
      have he {j} (hj : j ≠ i) : z s j = z (insert i s) j := by simp [z, hj]
      by_cases hx : x i = y i
      · have hz : z s = z (insert i s) := by
          funext j
          by_cases hj : j = i
          · subst j; rw [hi₀, hi₁, hx]
          exact he hj
        exact hz ▸ ih
      refine step i _ _ (h _) (h _) ⟨?_, he⟩ hi₀ hi₁ hx ih
      intro j
      by_cases hj : j = i
      · subst j; rw [hi₀, hi₁]; exact hxy i
      exact (he hj).le
  simpa [z] using hP Finset.univ

end Bump

lemma Bump.join {α : Type*} [CompleteLattice α] {i : ι} {u v : ι → α}
    (h : Bump i u v) :
    (⨆ j, u j) ⊔ v i = ⨆ j, v j :=
  le_antisymm (sup_le (iSup_mono h.le) (le_iSup _ _)) (iSup_le fun j => by
    by_cases hj : j = i
    · exact hj ▸ le_sup_right
    · rw [← h.eq hj]
      exact le_sup_of_le_left (le_iSup _ _))

end OAI.Combinatorics.Langlands
