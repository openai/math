module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ExactLocus
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Vector
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth
public import OAI.AlgebraicGeometry.ZilberPink.Period.RealizeDirection

/-!
# Coordinates and constants
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

/-- Pointwise action of f works on any selected subvector. -/
lemma atIdx_match : ∀ᵂ M, ∀ {i : Ix} {x y : Space i} {f : ★ ℂ → ★ ℂ},
    (∀ j, f (atIdx x j) = atIdx y j) →
      ∀ {z w : ★ ℂ}, ☆(∃ a, z = x a ∧ w = y a) → f z = w := by
  eventually M =>
  intro i x y f h z w s
  obtain ⟨j,rfl,rfl⟩ : ∃ j, z = atIdx x j ∧ w = atIdx y j := by transfer [s]; exact s
  exact h j

lemma tiny_of_algebraic [M : World] [Arith M] (u) {z : ★ ℂ} (h : IsAlgebraic ℚ z) :
    z ∈ tinyField u :=
  mem_algebraicClosure_iff.mpr (h.tower_top _)

lemma tiny_of_int : ∀ᵂ M, ∀ {u H}, Poly u H → ∀ {z : ★ ℂ},
    ☆(∃ n : ℤ, z = n ∧ ‖n‖ ≤ H) → z ∈ tinyField u := by
  eventually M =>
  intro u H h z s
  obtain ⟨n,rfl,hn⟩ : ∃ n : ★ ℤ, z = n ∧ |(n : ★ ℝ)| ≤ H := by
    transfer [s]; exact s
  let K := IntermediateField.adjoin ℚ (tinyInts u)
  exact (algebraicClosure K (★ ℂ)).algebraMap_mem
    ⟨n, IntermediateField.subset_adjoin ℚ (tinyInts u) ⟨n,h.of_le hn,rfl⟩⟩

lemma tiny_mat : ∀ᵂ M, ∀ {i : Ix} {C : iMat ℤ i.E i.E} {u}, Poly u ☆‖C‖ →
    ∀ a b, asMat ℂ i.E i.E ✧(C.map Int.cast) a b ∈ tinyField u := by
  eventually M =>
  intro i C u h a b
  simp only [asMat, of_apply, id_toIx, Equiv.refl_apply]
  apply ‡tiny_of_int h
  transfer
  exact ⟨_,rfl,norm_entry_le_entrywise_sup_norm _⟩

lemma tiny_vec : ∀ᵂ M, ∀ {i : Ix} {v : iVec ℤ i.E} {u}, Poly u ☆‖v‖ →
    ∀ a, asVec ℂ i.E ✧(Int.cast ∘ v) a ∈ tinyField u := by
  eventually M =>
  intro i v u h a
  simp only [asVec_apply, id_toIx, Equiv.refl_apply]
  apply ‡tiny_of_int h
  transfer; exact ⟨_,rfl,norm_le_pi_norm _ _⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
