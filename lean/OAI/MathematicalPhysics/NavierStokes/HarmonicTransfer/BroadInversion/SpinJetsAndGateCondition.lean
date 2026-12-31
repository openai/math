module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.DirectionalJets


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]

/-- Ramp proxy for spin. In the wake we use the time retarded at unit speed. -/
def Q (b : Bank) (x : 𝓡 × 𝓡) : 𝓡 :=
  if b = .spin then A * Time.alphaStep (x.1 - x.2) else 0

/-- The S weight for the potential norm; cf. §A10.5. -/
def wt (b : Bank) (m : ℤ) (x : 𝓡 × 𝓡) : 𝓒 :=
  ((sig + cpowN (-0.21) * Q (if m = 0 then .core else b) x : 𝓡) : 𝓒)

namespace Ray

/-! ## Spin jet -/

/-- A small power; slack for ray data. -/
abbrev slack : ℝ := Real.exp 5e-9

/-- Fold condition number budget. -/
abbrev cond := slack ^ 200

/-- Detuning offset, radial offset, phase offset. -/
abbrev V := 𝓡 × 𝓡 × 𝓡

def eη : V := (1, 0, 0)
def ey : V := (0, 1, 0)
def eφ : V := (0, 0, 1)

theorem norm_eη : ‖eη‖ = 1 := by simp [eη]
theorem norm_ey : ‖ey‖ = 1 := by simp [ey]
theorem norm_eφ : ‖eφ‖ = 1 := by simp [eφ]

/-- Condition on a normalized model of the angular speed at one point.

Near phase stationarity, the phase-phase and radial derivatives are nondegenerate,
the detuning-phase derivative is small, and detuning inflections are simple.
-/
structure SpinJet (b : V → 𝓡) : Prop where
  reg : RegularAt b 0
  bound (ws : List V) (hw : ws.length ≤ 3) (hw' : ∀ w ∈ ws, ‖w‖ ≤ 1) :
    ‖cds univ ws b 0‖ ≤ 1
  stationary : ‖dirDerivWithin univ eφ b 0‖ ≤ slack⁻¹ → ‖b 0‖ = 1 ∧
    (slack ^ 21)⁻¹ ≤ ‖dirDerivWithin univ ey b 0‖ ∧ ‖cds univ [eφ, eφ] b 0‖ = 1 ∧
    ‖cds univ [eη, eφ] b 0‖ < 1 ∧
    max ‖cds univ [eη, eη] b 0‖ ‖cds univ [eη, eη, eη] b 0‖ = 1

/-- Detuning step of roughly 1/B. -/
def GoodStep (step : 𝓡) : Prop :=
  (‖B‖ * slack)⁻¹ ≤ ‖step‖ ∧ ‖step‖ ≤ slack / ‖B‖

/-! ## At the gate (exit section) -/

/-- Point on the section, coordinates `(((t,y),q),φ)`. -/
abbrev Exit := ((𝓡 × 𝓡) × 𝓡) × 𝓡
abbrev Exit.t (x : Exit) := x.1.1.1
abbrev Exit.y (x : Exit) := x.1.1.2
abbrev Exit.q (x : Exit) := x.1.2
abbrev Exit.φ (x : Exit) := x.2

/-- Directions of the variables at exit. Note speed step B⁻¹,
as afforded by symbol bounds. -/
def exitCap : Set Exit :=
  (({v | ‖v‖ ≤ ‖sig‖⁻¹} ×ˢ {v | ‖v‖ ≤ 1}) ×ˢ {v | ‖v‖ ≤ ‖B‖⁻¹}) ×ˢ {v | ‖v‖ ≤ 1}

/-- Using reciprocal speed as local detuning coordinate. -/
def Exit.chart (x : Exit) (step : 𝓡) (a : V) : Exit :=
  (((x.t, x.y + a.2.1), (x.q⁻¹ + step * a.1)⁻¹), x.φ + a.2.2)

/-- A spin scale R is a valuation size, floored at `sig`, controlled
by a proxy; it can be lower than that proxy (e.g. in the wings). -/
structure Swing (R proxy : ℝ) : Prop where
  lo : ‖sig‖ ≤ R
  hi : R ≤ slack * max ‖sig‖ proxy
  compare : proxy ≤ Real.exp 0.30 * R

/-- Local model of the exit spin at scale R. -/
structure Exit.Local (b : Bank) (s : Exit → 𝓡) (x : Exit) (R : ℝ) : Prop where
  swing : Swing R ‖Q b (x.t, 0)‖
  bound : JetBound exitCap s x R
  model : slack * ‖sig‖ < R → ∃ step a : 𝓡, GoodStep step ∧ ‖a‖ = R ∧
    SpinJet (fun v => s (x.chart step v) / a)

/-- Exit hypothesis, to be used at occupied points. -/
def Exits (b : Bank) (s : Exit → 𝓡) (x : Exit) : Prop :=
  ∃ R, Exit.Local b s x R

end Ray

/-! ## Retarded weight -/

variable (b : Bank) (m : ℤ) (x : 𝓡 × 𝓡)

@[simp] lemma Q_core : Q .core x = 0 := rfl

lemma Q_nonneg : 0 ≤ Q b x := by
  unfold Q
  split
  · exact mul_nonneg (cpowN_pos _).le (Time.alphaStep_nonneg _)
  · exact le_rfl

lemma norm_Q_le : ‖Q b x‖ ≤ ‖A‖ := by
  unfold Q
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Time.alphaStep_norm _)
  · rw [norm_zero]
    exact norm_nonneg _

private lemma le_rise : ‖sig‖⁻¹ < ‖Time.rise‖ := by
  rw [Time.norm_rise, norm_cpowN, ← Real.exp_neg, Real.exp_lt_exp]
  norm_num [Ex.sig, Ex.g]

lemma norm_Q_congr {x x' : 𝓡 × 𝓡} (h : ‖(x.1 - x.2) - (x'.1 - x'.2)‖ ≤ ‖sig‖⁻¹) :
    ‖Q b x‖ = ‖Q b x'‖ := by
  unfold Q
  split
  · rw [norm_mul, norm_mul, Time.alphaStep_norm_eq (h.trans_lt le_rise)]
  · rfl

lemma regular_Q : Regular (Q b) := by
  unfold Q Regular
  split
  · have := Time.regular_alphaStep
    fun_prop
  · fun_prop

lemma jet_Q : JetBound {v | ‖v‖ ≤ ‖sig‖⁻¹} (Q b) x ‖Q b x‖ := by
  unfold Q
  split
  · rw [norm_mul]
    refine (JetBound.const A).mul ((Time.jet_alphaStep _).comp ?_)
    refine PositiveOrderJetBound.of_clm
      (ContinuousLinearMap.fst 𝓡 𝓡 𝓡 - ContinuousLinearMap.snd 𝓡 𝓡 𝓡) ?_ ?_
    · exact (norm_zero (E := 𝓡)).trans_le (norm_nonneg _)
    intro v hv
    change ‖v.1 - v.2‖ ≤ ‖Time.rise‖
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
    rw [norm_neg, ← Prod.norm_def]
    exact le_trans hv le_rise.le
  · exact JetBound.const _

lemma wt_zero_mode : wt b 0 x = sig := by simp [wt]

lemma regular_wt : Regular (wt b m) := by
  exact ((RegularOn.const _).add ((RegularOn.const _).mul (regular_Q _))).ofReal

lemma norm_wt :
    ‖wt b m x‖ = max ‖sig‖ (Real.exp (-0.21) * ‖Q (if m = 0 then .core else b) x‖) := by
  rw [wt, norm_algebraMap', norm_add_of_nonneg (cpowN_pos _).le, norm_mul,
    norm_cpowN (-0.21)]
  exact mul_nonneg (cpowN_pos _).le (Q_nonneg ..)

lemma sig_le_wt : ‖sig‖ ≤ ‖wt b m x‖ := by
  rw [norm_wt]
  exact le_max_left ..

lemma wt_ne : wt b m x ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr (cpowN_pos _).ne').trans_le (sig_le_wt ..))

lemma norm_wt_le : ‖wt b m x‖ ≤ 1 := by
  have h : ‖sig‖ ≤ 1 := by
    rw [sig, norm_cpowN, Real.exp_le_one_iff]
    norm_num
  rw [norm_wt]
  refine max_le h ((mul_le_mul_of_nonneg_left (norm_Q_le ..) (Real.exp_pos _).le).trans ?_)
  rw [A, norm_cpowN, ← Real.exp_add, Real.exp_le_one_iff]
  norm_num

lemma jet_wt : JetBound {v | ‖v‖ ≤ ‖sig‖⁻¹} (wt b m) x ‖wt b m x‖ := by
  rw [norm_wt, ← norm_cpowN]
  exact ((JetBound.const sig).add ((JetBound.const _).mul (jet_Q _ x))).ofReal

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
