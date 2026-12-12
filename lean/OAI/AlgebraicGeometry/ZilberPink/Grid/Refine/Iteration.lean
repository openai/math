module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Base
import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Path
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open RealAPI ComplexAPI Tuning
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

namespace Base

variable [M : World] [Arith M] [BandRules M] {e : ★ Engine}

abbrev row (b : Base e) (i : ℤ) := b.N i (1-i)

structure RowEstimate (b : Base e) : Prop where
  ht (i : ℤ) : tally (b.row i) = tally (b.row (i+1))
  turn (i j : ℤ) : gap (b.row i) (conj (b.row (j+1))) = gap (b.row (i+1)) (conj (b.row j))
  flick (i j : ℤ) (d : ★ ℝ) : |d| ≤ engineK e →
    gap (scale (sExp (-d)) (b.row i)) (b.row j) =
      gap (scale (sExp (-d)) (b.row (i+1))) (b.row (j+1))

end Base

private def depthCost := track_sweep.choose

theorem sustain : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.RowEstimate := by
  eventually M =>
  intro _ e b
  let err := depthCost * (1 + 2 * (r e / ((b.n:★ ℝ)+1)))
  have tiny : Tiny (err / r e) := by
    unfold err
    rw [mul_div_assoc,add_div,mul_div_assoc,div_right_comm (r e),div_self b.huge.ne_zero]
    exact (Limited.natCast _).mul_tiny
      ((Limited.one.div_huge b.huge).add ((Limited.ofNat _).mul_tiny
        (Limited.one.div_huge (b.large.add_limited Limited.one))))
  have eq_of {x y : ★ ℝ} (le : |x-y| ≤ err) :
      zoom (rig.unit (r e)) x = zoom (rig.unit (r e)) y := by
    rw [← sub_eq_zero, ← map_sub, b.good.zoom_unit_zero]
    apply tiny.of_abs_le
    rw [abs_div,abs_of_pos b.huge.pos]
    exact div_le_div_of_nonneg_right le b.huge.nonneg
  let s := fun i => b.S i (1-i)
  have rep (i) : b.Sound (s i) (b.row i) := b.rep ..
  have carry (i j : ℤ) :
      |(s i).length - (s (i+1)).length| ≤ err ∧
      |(s i).D (s (j+1)).conj - (s (i+1)).D (s j).conj| ≤ err ∧
      ∀ d : ★ ℝ, |d| ≤ engineK e →
        |((s i).scale (sExp (-d))).D (s j) -
          ((s (i+1)).scale (sExp (-d))).D (s (j+1))| ≤ err := by
    dsimp only [s, Base.S]
    push_cast
    have c := b.cert
    have ci := (Limited.intCast i).abs.lt b.large
    have cj := (Limited.intCast j).abs.lt b.large
    have high := b.huge_k depthCost
    transfer +zeta [c,ci,cj,high]
    obtain ⟨x,h,rfl⟩ := c
    have tile_eq (u : ℤ) : tile x u (1-u) = track x u := tile_mid x (by omega)
    simp only [wave,tile_eq, StateSpace.wire_positive_scalar,neg_neg,Nat.cast_ofNat, Int.cast_id,
      ← abs_eq_max_neg] at *
    apply track_sweep.choose_spec _ _ _ h high.le
    · apply Nat.cast_le (α := ℤ) |>.mp
      rw [Int.natCast_natAbs]
      exact_mod_cast ci.le
    · apply Nat.cast_le (α := ℤ) |>.mp
      rw [Int.natCast_natAbs]
      exact_mod_cast cj.le
  constructor
  · intro i
    rw [(rep i).ht,(rep (i+1)).ht]
    exact eq_of (carry i i).1
  · intro i j
    rw [(rep i).gap (rep (j+1)).conj,(rep (i+1)).gap (rep j).conj]
    exact eq_of (carry i j).2.1
  · intro i j d h
    have nz : (sExp (-d) : ★ ℂ) ≠ 0 := by
      rw [Ne,← cnorm_eq_zero,cnorm_of_nonneg (exp_pos _).le]
      exact (exp_pos _).ne'
    rw [((rep i).scale nz).gap (rep j), ((rep (i+1)).scale nz).gap (rep (j+1))]
    exact eq_of ((carry i j).2.2 d h)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
