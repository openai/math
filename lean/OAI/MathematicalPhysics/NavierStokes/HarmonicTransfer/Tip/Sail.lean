module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Solver
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Rigging
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField

section
variable [Scale]

/-- Signed duration per step (negative for physical time reversed). -/
class Times where
  d : 𝓡
  norm_d : ‖d‖ = 1

/-- Imposed step programs (treks). Horizontal/vertical are hyperfinite arrays
for regular stretches; trim is a standard array of trek *families*. -/
class Routes where
  horizontal : Hyper ℕ → PrescribedStep
  trim : Tier → 𝓡 → Height → PrescribedStep
  vertical : Hyper ℕ → PrescribedStep

variable [Params]

/-- Amplitude in the i-th actual trim step. -/
def amplitude (i : ℕ) : 𝓡 := ds (-0.87 - 0.005 * i)

/-- Actuator functions of a single tier, viewed as a guide height. -/
def Ctrl.actuator (c : Ctrl) (i : Tier) : Height := fun b => c i b

/-- Actual trim trek given the controls (as opposed to a trial trim pulse
where the amplitude may be varied). -/
def Ctrl.trek [Routes] (c : Ctrl) (i : Tier) : PrescribedStep :=
  Routes.trim i (amplitude i) (c.actuator i)

/-- Valid regular-stretch programs; endpoint of pose is the nominal map. -/
structure Seg.Plays (g : Seg) (f : Hyper ℕ → PrescribedStep) : Prop where
  ni : PrescribedStep.NITracks (Set.Iio g.n) f
  suits : ∀ ⦃i⦄, i < g.n → PrescribedStep.Suits 1 (f i)
  endpoint : ∀ ⦃i⦄, i < g.n → (f i).p 1 = g.f i (i + 1)

/-- Valid programs incl. parameter laws for trim. -/
class RoutesOK [Layout] [Routes] : Prop where
  horizontal : Layout.geo.h.Plays Routes.horizontal
  trim (i : Tier) :
    PrescribedStep.TrimProgram Layout.geo.h.radius (freq i) (Routes.trim i)
  vertical : Layout.geo.v.Plays Routes.vertical

theorem amplitude_lt (i : ℕ) : ‖amplitude i‖ < de (-0.86) := by
  rw [amplitude, ds, norm_cpowN, de, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α := ℝ) i]) (Params.B_pos _ _)

variable [Layout] [Routes] [RoutesOK]

theorem Ctrl.Good.trek {c : Ctrl} (hc : c.Good) (i : Tier) :
    PrescribedStep.TrimSpec Layout.geo.h.radius (freq i) (Routes.trim i 0 0) (amplitude i)
      (c.actuator i) (c.trek i) :=
  (RoutesOK.trim i).play ⟨(amplitude_lt i).le, hc i⟩

theorem Ctrl.variation {c : 𝓡 → Ctrl} (hc : ∀ z, ‖z‖ < 1 → (c z).Good)
    (hd : Disc c) (i : Tier) :
    PrescribedStep.Variation (fun z => (c z).trek i) := by
  refine (RoutesOK.trim i).variation
    (fun z hz => ⟨(amplitude_lt i).le, hc z hz i⟩) (Disc.const _) ?_
  intro b x
  exact ((hd.apply i).apply b).map (BoundedContinuousFunction.evalCLM 𝓡 x)

end

/-! ## Programming and frequency inequalities -/

section
variable [p : Params]

theorem one_lt_freq (i : ℕ) : 1 < freq i := by
  exact Real.one_lt_exp_iff.mpr (div_pos (p.S_pos _) (by positivity))

theorem freq_mono : Monotone freq := by
  intro i j hij
  unfold freq
  gcongr
  · exact (p.S_pos _).le
  · norm_num

theorem pow_freq (i : Tier) : (freq i)^10000 = freq (i.val + 1) := by
  unfold freq
  rw [← Real.exp_nat_mul, show numTiers + 2 - i.val =
    numTiers + 2 - (i.val + 1) + 1 by omega, pow_succ]
  push_cast
  rw [← div_div, mul_div_cancel₀ _ (by norm_num : (10000 : ℝ) ≠ 0)]

theorem freq_le {i : ℕ} (hi : i ≤ numTiers) : freq i ≤ poseMax := by
  refine (freq_mono hi).trans ?_
  rw [freq, show numTiers + 2 - numTiers = 2 by omega]
  trop [lin% (show 0 < Ex.trim from p.S_pos _)]

theorem freq_succeeds (i : Tier) : PrescribedStep.trimRate (freq i) ^ 2 ≤ freq (i.val + 1) := by
  rw [← pow_freq]
  trop [one_lt_freq i]

theorem trimRate_le (i : Tier) : PrescribedStep.trimRate (freq i) ≤ poseMax := by
  trop [freq_le (i := i.val + 1) i.isLt, freq_succeeds i, one_lt_freq i]

end

/-- Scratch space in the rate budget for low guides. -/
class Ample [Scale] [Params] : Prop where
  budget : ‖farScale‖⁻¹ ^ 2 ≤ freq 0

open Filter in
private theorem ample_cond (D : ℝ) (hD : 0 < D) :
    ∀ᶠ p in separated, 2 * p.S 213 ≤ p.S 212 / D := by
  have h : Earlier 213 (fun p => 2 / (p.S 212 / D)) := by
    intro a b hab
    unfold Params.S Params.B Params.K
    dsimp only
    rw [hab 212 (by norm_num)]
  filter_upwards [h.eventually_lt_B] with p hp
  rw [show p.S 213 = (p.B 213)⁻¹ from rfl, ← div_eq_mul_inv]
  exact (div_le_iff₀ (p.B_pos _)).mpr ((div_le_iff₀' (div_pos (p.S_pos _) hD)).mp hp.le)

theorem ample : WStep () (: Ample) := by
  filter_upwards [ample_cond (10000 ^ (numTiers + 2 - 0)) (pow_pos (by norm_num) _)] with p h
  intro _
  constructor
  rw [farScale, norm_cpowN, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by push_cast; exact h)

/-!
## Output of tip stitching

At tuned controls, or allowing tiny perturbations even with controls
frozen, we have matched step solutions. The solver is described by
its endpoint values in labels of each step; here we record that they
agree exactly in physical space through the stretches and across each
change of regime. Individual trajectories and fields can be read out
separately.
-/

open Step

variable [Scale]

namespace Step.Route

/-- Start data in physical coordinates: push by entry frame (and initial pose). -/
def physicalStart (c : Route) : Data :=
  c.data.reset (Function.invFun (chart (c.trek.p 0) c.y))

/-- End data in physical coordinates: push by exit frame and pose. -/
def physicalEnd [Solver] (c : Route) : Data :=
  (endData c).reset (Function.invFun (chart (c.trek.p 1) (endY c)))

end Step.Route

/-- Collection of inputs to step solver (including choice of frames etc.). -/
structure Voyage where
  h : Hyper ℕ → Route
  t : Tier → Route
  v : Hyper ℕ → Route

/-- Lift a successful solve to all its steps. -/
class Sail where
  voyage : Input → Ctrl → Voyage

export Sail (voyage)

variable [Params] [Solver]

namespace Voyage

/-- A consolidated step. -/
structure Hop (r : ℝ) (f : PrescribedStep) (Δ σ : 𝓡) (start stop : Data)
    (c : Route) : Prop extends Route.Valid r maxRate c where
  imposed : c.trek = f
  duration : c.d = Δ
  prestress : c.stress = σ
  start_eq : c.physicalStart = start
  stop_eq : c.physicalEnd = stop

/-- One regular stretch. -/
structure Leg (g : Seg) (f : Hyper ℕ → PrescribedStep) (d σ : 𝓡) (start stop : Data)
    (c : Hyper ℕ → Route) : Prop where
  bulk : Route.Bulk (Set.Iio g.n) c
  hops : ∃ X : Hyper ℕ → Data, X 0 = start ∧ X g.n = stop ∧ ∀ i, i < g.n →
    Hop 1 (f i) d σ (X i) (X (i + 1)) (c i)

variable [Layout] [Routes] [Times]

/-- Step inputs obey validity constraints and physical data fit at all boundaries. -/
def Pass (u : Input) (c : Ctrl) (stop : Data) (b : Voyage) : Prop :=
  ∃ X : ℕ → Data,
    Leg Layout.geo.h Routes.horizontal Times.d u.stress u.state (X 0) b.h ∧
    (∀ i : Tier, Hop (PrescribedStep.trimRate (freq i)) (c.trek i) Times.d u.stress
      (X i) (X (i.val + 1)) (b.t i)) ∧
    Leg Layout.geo.v Routes.vertical Times.d u.stress (X numTiers) stop b.v

/-- Voyage varies stepwise by analytic discs (valid steps only). -/
structure Plot (b : 𝓡 → Voyage) : Prop where
  h : ∀ i, i < Layout.geo.h.n → Route.Plot (fun z => (b z).h i)
  t : ∀ i, Route.Plot (fun z => (b z).t i)
  v : ∀ i, i < Layout.geo.v.n → Route.Plot (fun z => (b z).v i)

end Voyage

/-- When rigging succeeds: actual step inputs match perfectly, with plot behavior. -/
class Sails [Layout] [Routes] [Times] [Rigging] [Sail] : Prop where
  pass {u c} : runs u c → (voyage u c).Pass u c (send u c)
  plot {u c} : Input.Plot u → Disc c → (∀ z, ‖z‖ < 1 → runs (u z) (c z)) →
    Voyage.Plot (fun z => voyage (u z) (c z))

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
