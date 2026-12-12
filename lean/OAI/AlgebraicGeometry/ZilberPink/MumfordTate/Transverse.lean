module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor

/-!
# Transverse coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation
open scoped Matrix.Norms.Elementwise

-- Test data at an individual column.
variable {a : FI} {X : AffineSystem a} {s : X.H.Mark}

structure TransverseCoordinate (X : AffineSystem a) (s : X.H.Mark)
    (e : TensorExpr) (i j : e.idx X.n) (z : ℂ) (v : e.idx X.n → ℤ) : Prop where
  keeps : FixesTensor (X.V.fiber s).mt e v
  slot : ((e.eval (X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v)) i = z
  eye (l) : (e.eval (X.V.P s))⁻¹.val j l = if l = j then 1 else 0
  lead : v j = 1
  grade : wt e X.grade j = 0
  weight : wt e X.weight j = 0

variable {e : TensorExpr}

lemma cork_find {i : e.idx X.n} {v : e.idx X.n → ℤ}
    (h : FixesTensor (X.V.fiber s).mt e v) {z : ℂ}
    (slot : ((e.eval (X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v)) i = z) :
    ∃ w, TransverseCoordinate X s (e.plus .one) (.inl i) (.inr ()) z w ∧ ‖w‖ ≤ max ‖v‖ 1 := by
  let w := Sum.elim v (fun _ : Unit => 1)
  have read (g : GL X.n ℂ) :
      ((e.plus .one).eval g).val =
        fromBlocks (e.eval g).val 0 0 (1 : Matrix Unit Unit ℂ) := rfl
  have c : Int.cast ∘ w = Sum.elim (Int.cast ∘ v) (fun _ => (1:ℂ)) := by
    funext l; rcases l with _|_ <;> simp [w]
  refine ⟨w,⟨?_,?_,?_,rfl,rfl,rfl⟩, ?_⟩
  · intro g m
    rw [read,c,fromBlocks_mulVec_sumElim,h g m]; simp
  · rw [← map_inv,read,c,fromBlocks_mulVec_sumElim,map_inv]; simpa using slot
  · intro l; rw [← map_inv,read]
    rcases l with _|⟨⟩ <;> simp
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro (a|a)
    · exact (norm_le_pi_norm v a).trans (le_max_left _ _)
    · simp [w]

lemma corks {i : e.idx X.n} {v : e.idx X.n → ℤ}
    (h : FixesTensor (X.V.fiber s).mt e v) {z : ℂ}
    (slot : ((e.eval (X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v)) i = z) :
    ∃ i j, i ≠ j ∧ ∀ t : ℂ, t=z ∨ t= -z →
      ∃ w, TransverseCoordinate X s (e.plus .one) i j t w ∧ ‖w‖ ≤ max ‖v‖ 1 := by
  refine ⟨.inl i,.inr (),by simp,?_⟩
  rintro _ (rfl|rfl)
  · exact cork_find h slot
  have neg : Int.cast ∘ (-v) = -(Int.cast ∘ v : _ → ℂ) := by funext;simp
  rw [← norm_neg v]
  apply cork_find
  · intro g m; rw [neg,mulVec_neg,h g m]
  · rw [neg, mulVec_neg, Pi.neg_apply,slot]

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
