module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Pair
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.ImageSizes

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

class IndexKit (M : World) [Arith M] : Prop extends MergeKit M where
  cost_det (K : Band) {i : Ix} (f : IMat i i ℤ) (d : ★ ℤ) : ☆(f.det = d) → d ≠ 0 →
    (K.mapZ f).kernel.cost ≤ 2 * sLog |(d : ★ ℝ)|
  int_ge (d : ★ ℤ) : d ≠ 0 → 1 ≤ |(d : ★ ℝ)|

open DigitWindows in
theorem IndexKit.event : ∀ᵂ M, IndexKit M := by
  eventually M =>
  refine' { toMergeKit := ‡MergeKit.event, .. }
  all_goals transfer
  · intro K i f d e h
    change Real.log (Nat.card (opZ K (dbl f)).ker) ≤ _
    have a : (dbl f).det = d^2 := by simp [dbl,Matrix.det_kronecker,e]
    have le := opZ_ker K (dbl f) (a.trans_ne (pow_ne_zero _ h))
    have log := Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
    rw [a] at log
    simpa [← abs_eq_max_neg,Real.log_pow] using log
  · intro d h; exact_mod_cast (Int.one_le_abs h)

variable [M : World] [Arith M] [IndexKit M] {i : Ix} {k : ★ ℝ}

theorem mapZ_mass (hk : Huge k) (K : Band) (f : IMat i i ℤ)
    {d : ★ ℤ} (e : ☆(f.det = d)) (ne : d ≠ 0) (h : Subpower k |(d : ★ ℝ)|) :
    (K.mapZ f).kernel.mass (sLog k) = 0 := by
  apply le_antisymm _ (Wire.mass_nonneg hk.log.nonneg _)
  refine (zoom_mono hk.log.nonneg (IndexKit.cost_det K f d e ne)).trans ?_
  rw [two_mul,map_add,zoom_zero_iff.mpr ((subpower_iff_log hk (IndexKit.int_ge d ne)).mp h),
    add_zero]

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
