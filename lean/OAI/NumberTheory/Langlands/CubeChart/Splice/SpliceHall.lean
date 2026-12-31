module

public import OAI.NumberTheory.Langlands.CubeChart.Splice
import Mathlib.Combinatorics.Hall.Finite

/-!
# Hall's theorem with leftovers and a deficiency witness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open MeasureTheory Topology Filter
open scoped Finset Classical Pointwise

open Finset

/-- Matching along `R`, with some leftovers. Includes also the list of
leftover indices. -/
structure Seam {α β : Type} (R : α → β → Prop) where
  n : ℕ
  put : α ↪ β ⊕ Fin n
  extra : Fin n → α
  left (x y) : put x = .inl y → R x y
  right (x i) : put x = .inr i → extra i = x

theorem sew {α β : Type} [Fintype α] [Fintype β] (R : α → β → Prop) :
    ∃ F : Seam R, ∃ s : Finset α, ∃ t : Finset β, #s = #t + F.n ∧
      ∀ x ∈ s, ∀ y, R x y → y ∈ t := by
  let N (x : α) := univ.filter (R x)
  obtain ⟨s,_,hs⟩ :=
    exists_max_image univ (fun s : Finset α => (#s : ℤ) - #(s.biUnion N)) univ_nonempty
  have h0 : #(s.biUnion N) ≤ #s := by simpa using hs ∅ (mem_univ _)
  let n := #s - #(s.biUnion N)
  let A (x : α) := (N x).disjSum (univ : Finset (Fin n))
  have h (v : Finset α) : #v ≤ #(v.biUnion A) := by
    rcases v.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have eq : v.biUnion A = (v.biUnion N).disjSum univ := by
      ext (i|i)
      · simp [A]
      · simp [A, show (∃ y, y ∈ v) from ⟨x,hx⟩]
    rw [eq, card_disjSum, card_univ, Fintype.card_fin]
    have := hs v (mem_univ _)
    omega
  obtain ⟨f,hf,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp h
  have fill (i : Fin n) : ∃ x, ∀ y, f y = .inr i → x = y := by
    by_cases q : ∃ y, f y = .inr i
    · obtain ⟨x,hx⟩ := q
      exact ⟨x, fun _ h => hf (hx.trans h.symm)⟩
    have : 0 < #s := by have := i.isLt; omega
    obtain ⟨x,_⟩ := card_pos.mp this
    exact ⟨x, fun y h => (q ⟨y,h⟩).elim⟩
  choose g hg using fill
  have l (x : α) y (e : f x = .inl y) : R x y := by
    have := hN x
    simpa [e, A, N] using this
  exact ⟨⟨n, ⟨f,hf⟩, g, l, fun x i => hg i x⟩, s, s.biUnion N,
    (Nat.add_sub_of_le h0).symm, fun x hx y hy =>
      mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩⟩

end OAI.NumberTheory.Langlands.CubeChart.Splice
