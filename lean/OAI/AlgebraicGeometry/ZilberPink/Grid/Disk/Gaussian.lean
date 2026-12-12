module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scales
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.BoundaryComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Absolute Smith-band consequence of FullBand.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PairedDisks
open OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric.holds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

def Gaussian (p : ℕ) (z : ℂ) := ∃ a b : ℤ, z = (a + b*Complex.I)/(2:ℂ)^p

abbrev PairRoll (e : Engine) := ComplexState e.arena ScaleCap Bool
def Bright (e : Engine) (x : PairRoll e) := x.Localized ∧ x.Maxwell

def toll (e : Engine) (j : Region) (x y : PairRoll e) :=
  Arena.D (x.restrict (j.all _)) (y.restrict (j.all _))

theorem smith :
    ∃ C : ℕ, ∀ e x y j p z, Bright e x → Bright e y → Gaussian p z →
      toll e j (x.wire (upper z)) (y.wire (upper z)) ≤ toll e (j.widen p) x y + C := by
  by_contra! h
  choose e x y j p z hx hy hz bad using h
  let l n := toll (e n) (j n) ((x n).wire (upper (z n))) ((y n).wire (upper (z n)))
  let r n := toll (e n) ((j n).widen (p n)) (x n) (y n)
  let q n := l n - r n
  have large (n : ℕ) : n < q n := lt_sub_iff_add_lt'.mpr (bad n)
  have qp n : 0 < q n := (Nat.cast_nonneg _).trans_lt (large n)
  let U := Ultrafilter.of (atTop (α := ℕ))
  let B : Batch ℕ :=
    ⟨⟨U, fun n => (q n)⁻¹, fun n => inv_nonneg.mpr (qp n).le⟩, fun n => (e n).arena⟩
  have grows : Tendsto (fun n : ℕ => (n:ℝ)) B.U atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  let : B.VanishingBatch := {
    flare := fun n => inferInstanceAs (e n).arena.FlagInterpolation
    fold := fun n => inferInstanceAs (e n).arena.Fold
    weight := (tendsto_atTop_mono (fun n => (large n).le) grows).inv_tendsto_atTop
  }
  let a : ComplexBandFamily B ScaleCap Bool := x
  let b : ComplexBandFamily B ScaleCap Bool := y
  have ag : a.Good := ⟨.of_forall fun n => (hx n).1,.of_forall fun n => (hx n).2⟩
  have bg : b.Good := ⟨.of_forall fun n => (hy n).1,.of_forall fun n => (hy n).2⟩
  let g n := realify ((upper (z n))⁻¹).transpose
  have mg : ∀ᶠ n in B.U, Margin (g n) (p n) := by
    refine .of_forall fun n => (OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence.prices.shear ?_).labels
    simpa [OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence.Gaussian,
      Gaussian, show Digit.val=2 by rfl] using (hz n)
  have ug := mg.mono (fun _ h => h.unit)
  have cost := FullBand.smith_D mg a.obj b.obj j
  unfold FullBand.onBand at cost
  rw [← ((ag.shows.act ug).restrict _).D_eq ((bg.shows.act ug).restrict _),
      ← (ag.shows.restrict _).D_eq (bg.shows.restrict _)] at cost
  have h : B.eval l ≤ B.eval r := by
    unfold l
    conv_lhs => rhs; ext n; rw [StateSpace.wire_eq_label,StateSpace.wire_eq_label]
    exact cost
  have low : B.eval q ≤ 0 := by
    unfold q
    rw [B.eval_sub]
    exact sub_nonpos.mpr h
  have pays : B.eval q = algebraMap ℝ _ 1 := by
    rw [B.eval_tendsto_iff]
    exact tendsto_const_nhds.congr (fun n => (inv_mul_cancel₀ (qp n).ne').symm)
  rw [pays,map_one] at low
  exact zero_lt_one.not_ge low

end OAI.AlgebraicGeometry.ZilberPink.Grid.PairedDisks
