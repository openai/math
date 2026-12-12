module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx

/-! # Support representations

Every nonnegative positively homogeneous PL function is
* the support of a cell, if convex (`PL.Cvx`, i.e., represented as a finite
  maximum of affine functions);
* in general, a finite minimum of supports;
* convertible into a support by adding a support (DC).

The DC correction can be taken in common for a finite family.
This is the step needed for common Minkowski addition in the finite-read costs proof.
-/

public section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL

variable {f : PL}

/-- Nonnegative homogeneous convex PL functions are supports of cells. -/
lemma Cvx.exists_cell (hf : f.Cvx) (hh : f.Homog) (hn : 0 ≤ f) :
    ∃ K : Cell, K.support = f := by
  obtain ⟨s, hs, eq⟩ := hf.exists_lin hh
  refine ⟨Cell.hull s, PL.ext fun P => eq_of_forall_ge_iff fun r => ?_⟩
  rw [Cell.support_hull_le]
  have h : f P ≤ r ↔ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
    rw [eq, sup'_apply, Finset.sup'_le_iff]
    simp
  rw [← h]
  exact ⟨And.right, fun h => ⟨(hn P).trans h, h⟩⟩

/-- Every finite-read profile has a list representation. -/
lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm

lemma Homog.exists_cvx_add_cell (hf : f.Homog) :
    ∃ K : Cell, (f + K.support).Cvx := by
  obtain ⟨g, hg, gh, hfg⟩ := hf.exists_cvx_add
  -- Translate the correcting polytope so that it contains the origin.
  obtain ⟨s, hs, eq⟩ := hg.exists_lin gh
  obtain ⟨x, hx⟩ := hs
  let p : Pair := ⟨x, 0⟩
  have h : p.pl ≤ g := by
    rw [eq]
    exact Finset.le_sup' (fun x => (Pair.mk x 0).pl) hx
  obtain ⟨K, hK⟩ := (hg.sub_pair p).exists_cell
    (gh.sub (p.homog rfl)) (sub_nonneg.mpr h)
  refine ⟨K, ?_⟩
  rw [hK, ← add_sub_assoc]
  exact hfg.sub_pair _

end PL

namespace Cell

/-- A finite family can be convexified by adding a common support. -/
lemma convexify {s : Finset PL} (h : ∀ f ∈ s, f.Homog) :
    ∃ K : Cell, ∀ f ∈ s, (f + K.support).Cvx := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert f s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨K, hK⟩ := h.1.exists_cvx_add_cell
    obtain ⟨L, hL⟩ := ih h.2
    refine ⟨K + L, ?_⟩
    rw [support_add, Finset.forall_mem_insert]
    constructor
    · rw [← add_assoc]
      exact hK.add L.cvx_support
    · intro g hg
      rw [add_comm K.support, ← add_assoc]
      exact (hL g hg).add K.cvx_support

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
