module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI

/-!
# Energy and prime theorems

Intro to Paper 1, headlines on the interpolation kernel. Final assembly in `EnergyAndPrimeLaw` module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro

open Arith _root_.MeasureTheory
open scoped Real ContDiff

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- The measures for a system (`m.retainedᶜ` is Σ of the text;
`m.law` gives the laws of the h_p). -/
abbrev M (m : PrimeMotion P G) := modeMeasure m.retainedᶜ m.law

/-- Conclusions of `intro:energy`. The last term in `height` is a
nonnegative extended real (spectral energy of the signal
`F(x,g) = exp(x/2) * f(x,g)`), cast into the extended reals. -/
structure Energy (l : t.Label G) (m : PrimeMotion P G) : Prop where
  rank (f : Profile G) (w : ℝ) (hw : 0 ≤ w) :
    rk (l.kernel w f) / t.mult = max (w - f.mass) 0
  atomic (ρ) : Atomic m.retainedᶜ m.law ρ
  height (f : Profile G) (w : ℝ) (hw : f.mass < w) :
    -(t.T w).d (l.kernel w f) / t.mult =
      ↑((w - f.mass) * f.moment) +
        (spectralEnergy (M m) (fun z => (f.signal z : ℂ)) : EReal)


variable [T2Space G] [SecondCountableTopology G] [Ambient R]
    {l : t.Label G} {m : PrimeMotion P G}
    [HaveTapeRank] [HaveTapeTransfer] [ModesTheory.{0}]

theorem Energy.of_phase (h : l.Phase m) : Energy l m where
  rank f w hw := by
    rw [h.interpolates hw, mul_div_cancel_left₀ _ h.tape.mult_pos.ne']
  atomic := atomic_of_spectrum h.spectral_energy.spectrum
  height f w hw := by
    have hw' : 0 ≤ w := le_trans (integral_nonneg f.nonneg) hw.le
    have he : 0 ≤ (w - f.mass) * f.moment :=
      mul_nonneg (sub_nonneg.mpr hw.le) (integral_nonneg fun z =>
        mul_nonneg (Real.exp_pos _).le (f.nonneg z))
    have hb := h.tape.mult_pos
    have i := h.affine f w hw
    rw [energyHeight, h.spectral_energy.eq_spectralEnergy f.signal.isSignal f.signal.nonneg,
      l.source.height_of_nonneg hw', div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hb] at i
    have j := congrArg (fun x : ENNReal => (x : EReal)) i
    dsimp only at j
    rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal
        (EReal.neg_nonneg.mpr ((h.tape.neutral hw').nonpos _)),
      EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (inv_nonneg.mpr hb.le),
      EReal.coe_ennreal_ofReal, max_eq_left he] at j
    exact j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro
