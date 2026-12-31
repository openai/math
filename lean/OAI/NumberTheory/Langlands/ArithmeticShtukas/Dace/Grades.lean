module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sheet
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Batch comparison shortcut

Compare the sets of grades exactly (not coefficients/payments).
We'll exploit regrouping when comparing receipts between joint
and unary slots at one particular joint address.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications PIT
open scoped Pointwise

variable {I : Type} {N : I → Ac.{0}}

def grades (a : Batch N) (i : I) : Set Grade :=
  Set.range fun j => ((a i).term j).g

lemma grades_mul [∀ i, Tensor (N i)] (a b : Batch N) (i : I) :
    grades (a.mul b) i = grades a i + grades b i := by
  ext g
  constructor
  · rintro ⟨⟨s,t⟩, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨⟨s,t⟩, rfl⟩

lemma grades_use {a b : Batch N} {i : I} (h : grades a i = grades b i) :
    a.use i = b.use i := by
  suffices ∀ (a b : Batch N), grades a i = grades b i → a.use i ⊆ b.use i from
    Finset.Subset.antisymm (this _ _ h) (this _ _ h.symm)
  intro a b h x hx
  obtain ⟨j,-,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨k, hk⟩ : ((a i).term j).g ∈ grades b i := h ▸ (show _ ∈ grades a i from ⟨_, rfl⟩)
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by simpa only [word,hk] using hx⟩

/-- At the kernel mask address (`moon`), putting together x/y payments
or evaluating the joint detector yields the same batches up to regrouping. -/
lemma grades_root [∀ i, Tensor (N i)] (sx sy moon e rx ry : Batch N) :
    grades (((sx.mul e).mul rx).mul ((sy.mul moon).mul ry)) =
      grades (((sx.mul sy).mul moon).mul ((e.mul rx).mul ry)) := by
  funext i
  simp only [grades_mul]
  ac_rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
