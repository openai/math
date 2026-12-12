module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Segments

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice

theorem inset [M : World] [Arith M] [BandRules M] {r : ★ ℝ} (h : Huge r)
    {J : Band} {d : ℕ} (wide : J.Holds r (d+8)) :
    ∃ K : Band, K.Bounded r ∧ K.Holds r d ∧
      ∀ (L : Band) (p : ★ ℤ), L.lo = K.lo - p → L.hi = K.hi + p →
        digitCost p ≤ 4*r → L ≤ J := by
  obtain ⟨K,a,b⟩ := Band.exists_levels h (trim_mono (show -(d:★ ℝ) ≤ d by simp))
  simp only [map_neg,trim_natCast] at a b
  refine ⟨K, by simp [Band.Bounded,a,b], ⟨a.le,b.ge⟩,fun L p l u cheap => ?_⟩
  have g : level r p ≤ 4 := (zoom_mono h.nonneg cheap).trans_eq (by
    rw [zoom_apply,mul_div_cancel_right₀ _ h.pos.ne',trim_ofNat])
  rw [Band.le_iff,l,u]
  unfold Band.left at a; unfold Band.right at b
  constructor
  · apply le_of_lt; apply (level_mono h.nonneg).reflect_lt
    refine lt_of_le_of_lt wide.1 ?_
    rw [map_sub, a]
    linarith only [g]
  · apply le_of_lt; apply (level_mono h.nonneg).reflect_lt
    refine lt_of_lt_of_le ?_ wide.2
    rw [map_add,b]
    linarith only [g]

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
