module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FiltrationDescent
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.HeightScale

/-!
# Size of μ
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

private lemma op_bnd : ∀ᵂ M, ∀ {i : Ix} (f : HeightScale) (A : Mc i),
    (∀ x : Vc i, VB f.red x → VB f.red ☆(A *ᵥ x)) → f.σ.Bnd ☆(‖A‖) := by
  eventually M =>
  intro i f A h
  have n : 0 ≤ ☆(‖A‖) := by transfer; exact norm_nonneg A
  rcases n.eq_or_lt with n0|p
  · rw [← n0]; exact f.σ.zero
  obtain ⟨a,b,s⟩ : ∃ a b : i.E, ☆(‖A‖ / 2 < ‖A a b‖) := by
    transfer [p]
    by_contra! r
    exact (half_lt_self p).not_ge ((Matrix.norm_le_iff (by positivity)).mpr r)
  have u : VB f.red ☆((1 : Matrix i i ℂ).col b) :=
    ⟨☆((1 : Matrix i i ℂ).col b), fun j => byEnds (‡m_one f.cable j b)⟩
  obtain ⟨v,g⟩ := h _ u
  refine ((f.σ.num 2).mul (f.bnd (g a))).of_nonneg n ?_
  transfer [s]
  change _ ≤ 2 * ‖(A * (1 : Matrix i i ℂ)) a b‖
  rw [mul_one]; linarith

private def two : ℂˣ := Units.mk0 2 (by norm_num)

theorem mu_poly : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {k}, Crisp f k →
    ∀ {H H' : Hc i} {t}, ResidueFrame f H H' t →
    ∀ {d}, Standard d → ☆(FlagInterpolation.Fits d H.F) → Poly k ☆(bothMu H) := by
  eventually M =>
  intro i _ f k c H H' t B d sd fit
  have b (z : ★ ℂˣ) (p : f.red ☆z.val ☆z.val) (q : f.red ☆(z.val⁻¹) ☆(z.val⁻¹)) :
      Poly k ☆(‖(H.mu z).val‖) := by
    have v := ‡op_bnd f ☆((H.mu z).val) (fun x h => by
      convert ‡mu_descend B sd fit z p q x h using 1; transfer; rfl)
    refine ((c.bnd _).mp v).of_le ?_
    transfer; exact le_abs_self _
  have p : f.red 2 2 := by simpa using f.cable.rat 2
  have q : f.red (2⁻¹) (2⁻¹) := by simpa using f.cable.rat 2⁻¹
  have g := b ☆two (byEnds p) (byEnds q)
  have s := b ☆(two⁻¹)
    (byEnds q (by transfer; simp [two])) (byEnds p (by transfer; simp [two]))
  refine (g.max s).of_le ?_
  transfer; rw [map_inv]; exact le_rfl

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
