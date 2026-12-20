module

public import OAI.NumberTheory.BSD.C05.Sep.Request

/-!
# Small codes for separation requests

Only need requests with standard ordinal size indices. The reduction to
these codes by relabeling slots is made in `MSeparates.of_codes`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open C02

/-- Separation requests using finite ordinals to index all matrices. -/
structure Code where
  ε : ℝ
  ε_pos : 0 < ε
  d : ℕ+
  large : 2 ≤ d.val
  power : ∃ b : ℕ, d.val = 2 ^ b
  k : Fin 3 → ℕ+
  small (i : Fin 3) : (k i).val ≤ d.val
  mat (i : Fin 3) : Matrix (Fin (k i) × Fin d) (Fin (k i) × Fin d) ℚ
  bij (i : Fin 3) : Function.Bijective (mat i).mulVec

def Code.request (c : Code) : Request where
  ε := c.ε
  ε_pos := c.ε_pos
  D := .of (Fin c.d)
  large := c.large.trans_eq (Fintype.card_fin _).symm
  power := by
    obtain ⟨b, h⟩ := c.power
    exact ⟨b, (Fintype.card_fin _).trans h⟩
  gate i := {
    k := .of (Fin (c.k i))
    small := by
      change Fintype.card (Fin _) ≤ Fintype.card (Fin _)
      simpa only [Fintype.card_fin] using c.small i
    mat := c.mat i
    bij := c.bij i }

end OAI.NumberTheory.BSD.Sep
