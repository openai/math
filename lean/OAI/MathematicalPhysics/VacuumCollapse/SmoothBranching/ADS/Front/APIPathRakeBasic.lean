module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Basic requirements on moving packet analyzers

This is the "Hilbert-space skeleton" of the frames for ADS Xflat.
We use two scales, namely the dyadic frequency `p` and a time
radius parameter `R`. Our moving labels carry a sign. The
negative and positive copies are conjugates.

The analyzer should be exactly tight after a fixed scalar spatial
spectral localization. This is independent of time and need not
preserve support constraints, TT or causality.

Here we record just the identity and structure requirements.
Statements on the spatial profiles, ray dynamics and
approximate evolution will be separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM Ultra
open scoped ComplexConjugate Real

def rakeWidth (p R : ℝ) : ℝ := √(R / p)

/-- Scalar resolution cutoff. Support in [2⁻²¹, 2²¹]. -/
def rakeCut (x : ℝ) : ℝ :=
  Real.smoothTransition (2 ^ 21 * x - 1) * Real.smoothTransition (2 - x / 2 ^ 20)

/-- Squared spectral cutoff as a diagonal entry. -/
def rakeDiag (p : ℝ) (k : S3.Freq) : ℂ := ↑((rakeCut (slam k / p)) ^ 2)

theorem rakeCut_nonneg (x : ℝ) : 0 ≤ rakeCut x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem rakeCut_le_one (x : ℝ) : rakeCut x ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem rakeCut_one {x : ℝ} (h : x ∈ Set.Icc (1 / 2 ^ 20) (2 ^ 20)) : rakeCut x = 1 := by
  rw [rakeCut, Real.smoothTransition.one_of_one_le (by linarith only [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [h.2]), mul_one]

theorem rakeCut_support {x : ℝ} (h : rakeCut x ≠ 0) : x ∈ Set.Icc (1 / 2 ^ 21) (2 ^ 21) := by
  constructor
  · by_contra! hx
    exact h (by rw [rakeCut, Real.smoothTransition.zero_of_nonpos
      (by linarith only [hx]), zero_mul])
  · by_contra! hx
    have : 2 - x / 2 ^ 20 ≤ 0 := by linarith only [hx]
    exact h (by rw [rakeCut, Real.smoothTransition.zero_of_nonpos this, mul_zero])

theorem rakeCut_smooth (n : ℕ∞) : ContDiff ℝ n rakeCut :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _)))

/-- Tight reading of a scalar shell. -/
structure Rake.Tight (r : Rake) (p : ℝ) : Prop where
  contDiff (s j k) : ContDiff ℝ 1 fun t => (r.read t s).get j k
  gram (t s) : (r.read t s)† ⊚ r.read t s = MatOp.diag (rakeDiag p)
  support (t s j k) (h : (r.read t s).get j k ≠ 0) :
    slam k ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p)

/-- Tightness plus label structure. -/
structure Rake.Structured (r : Rake) (p R tc : ℝ) : Prop extends r.Tight p where
  conj_read (t s j k) :
    (r.read t (-s)).get j k = sbarSign k * conj ((r.read t s).get j (sbarIdx k))
  pos_neg (t s j) : r.pos t (-s) j = r.pos t s j
  freq_neg (t s j) : r.freq t (-s) j = -r.freq t s j
  freq_band (t : ℝ) (ht : |t - tc| ≤ 0.003 * R) (s j) :
    ‖r.freq t s j‖ ∈ Set.Icc (p / 2 ^ 44) (2 ^ 44 * p)
  pos_cont (s j) : Continuous (fun t => r.pos t s j)
  freq_cont (s j) : Continuous (fun t => r.freq t s j)

section

variable [Request] [Design] [Scene]

/-- We ask for packets only in the power-separated regime. In particular
the product `p * R` should grow at least like a standard positive power of
the inverse scale. -/
structure RakeScale (p R : Hy ℝ) : Prop where
  p_pos : Ev (0 < p)
  R_pos : Ev (0 < R)
  R_le : Ev (R ≤ 1)
  high : 1 ≺[faint] p * R
  p_poly : p ≲[coarse] 1

/-- Basic packet structure on all needed intervals. -/
class RakeBasic [RakeData] : Prop where
  structured {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    Ev ((rake p R tc).Structured p R tc)
  count {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    ↑(rake p R tc).n ≲[coarse] 1

end

/-! ## Using the rake on wave fields -/

namespace Rake

variable (r : Rake)

abbrev Label := Fin r.n × WaveIx
abbrev Fiber := EuclideanSpace ℂ r.Label

/-- Analyzing matrix on wave fields. -/
abbrev matrix (t : ℝ) : MatOp (S3.Freq × WaveIx) r.Label :=
  r.readFiber t Prod.fst

def synth (t : ℝ) : r.Fiber →ₗ[ℂ] SField WaveIx where
  toFun u := (r.matrix t)† u.ofLp
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

theorem synth_apply (t : ℝ) (u : r.Fiber) : r.synth t u = (r.matrix t)† u.ofLp := rfl

variable [Period]

/-- Packet coefficients. These should be cut off in time. -/
def coeff : Wave →ₗ[ℂ] ℝ → r.Fiber where
  toFun x t := WithLp.toLp 2 (r.matrix t (atTime x t))
  map_add' x y := funext fun t => by
    rw [map_add, Pi.add_apply, map_add]
    rfl
  map_smul' c x := funext fun t => by
    rw [map_smul, Pi.smul_apply, map_smul]
    rfl

theorem coeff_apply (x : Wave) (t : ℝ) :
    r.coeff x t = WithLp.toLp 2 (r.matrix t (atTime x t)) := rfl

/-- Reassemble from a packet path supported near the central time. -/
def rebuild (tc : ℝ) : (ℝ → r.Fiber) →ₗ[ℂ] Wave :=
  byTime.comp (show (ℝ → r.Fiber) →ₗ[ℂ] ℝ → SField WaveIx from {
    toFun a t :=
      let s := tc + fold (t - tc)
      r.synth s (a s)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' c a := funext fun t =>
      let s := tc + fold (t - tc)
      map_smul (r.synth s) c (a s)
  })

theorem rebuild_apply (tc : ℝ) (a : ℝ → r.Fiber) :
    r.rebuild tc a = byTime (fun t =>
      let s := tc + fold (t - tc)
      r.synth s (a s)) := rfl

end Rake

attribute [irreducible] Rake.synth Rake.coeff Rake.rebuild

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
