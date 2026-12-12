module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.AsymptoticCost
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-! Cost of nilpotent exponential via finite sum. -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix Nonstandard

private def partialExp {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (n : ℕ) : Matrix I I ℂ :=
  ∑ i ∈ Finset.range n, (i.factorial : ℚ)⁻¹ • A ^ i

private lemma partial_succ {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (n : ℕ) :
    partialExp A (n+1) = partialExp A n + (n.factorial : ℂ)⁻¹ • A ^ n := by
  rw [partialExp,Finset.sum_range_succ,
    ← IsScalarTower.algebraMap_smul ℂ ((n.factorial : ℚ)⁻¹),map_inv₀,map_natCast]
  rfl

lemma nilExp_cost : ∀ᵂ M, ∀ {p : ★ℝ → Prop} [Alcove p]
    (I : Type) [FrameIx I] [DecidableEq I] [Fintype I] (A : iMat ℂ I I),
    ☆(IsNilpotent A) → MaxEntry p (asMat ℂ I I A) →
    Both p (asGL ℂ I ✧(nilExp A)) := by
  eventually M =>
  intro p _ I _ _ _ A h a
  have := ‡indexWorld
  have card := ixOf_card I
  have t (B : iMat ℂ I I) (b : MaxEntry p (asMat ℂ I I B)) (n : ℕ) :
      MaxEntry p (asMat ℂ I I ✧(partialExp B (⬡((n : ★ℕ)))) ) := by
    induction n with
    | zero =>
      convert MaxEntry.zero (p := p) (K := ★ℂ) (i := I) (j := I) using 1
      lin_transfer
      simp [partialExp]
    | succ n ih =>
      let c := ☆((((⬡((n : ★ℕ))).factorial : ℂ))⁻¹)
      have hc : Holds p c := by
        apply Holds.of_le OneCut.one
        rw [abv_cnorm]
        transfer +zeta
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
      convert ih.add ((b.pow n).smul hc) using 1
      lin_transfer +zeta +merge [Nat.cast_succ (R := ★ℕ) n]
      intro e
      rw [e]
      exact partial_succ ..
  constructor
  · convert t A a (Fintype.card I) using 1
    lin_transfer [h,card]
    intro h e
    rw [e]
    exact nilExp_val_sum h
  · have e : asMat ℂ I I ✧(-A) = -asMat ℂ I I A := by lin_transfer; rfl
    have u := t _ (e.symm ▸ a.neg : MaxEntry p (asMat ℂ I I ✧(-A))) (Fintype.card I)
    convert u using 1
    lin_transfer [h,card]
    intro h k
    rw [k, ← nilExp_neg]
    exact nilExp_val_sum h.neg

end OAI.AlgebraicGeometry.ZilberPink.Availability
