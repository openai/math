module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Block
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import OAI.Analysis.AsymptoticField.Growth
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic

/-! # Numeric facts at pocket scales

In addition to `StrokeCash`, a few inequalities involving N; `open scoped
StrokePay PocketPay` for them in `pay` contexts.
-/

open OAI.Analysis.AsymptoticField Tropical
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic

theorem Npow_mul_left_apply [Scale] (a b : ℝ) (i : ℕ) :
    scalePower (a * b) i = scalePower b i ^ a := by
  rw [scalePower, scalePower, mul_comm, Real.rpow_mul (Scale.pos i).le]

end VorticityPreparation.Asymptotic

namespace VorticityPreparation.LocalizedVorticity.Lens
open Analysis.AsymptoticField

/-- A pack of scalar facts under `RigScale`.
`facts` can be given directly to the `pay` tactic; we include
positivity cues for it. This concerns the depth, cost and cell
parameters; doesn't include spatial extents or the ability to
realize commands. -/
structure RigNumbers (p : Cell) (r : Rig) (G S : ℝ) : Prop where
  size : StrokeSize p
  good : r.Good p
  facts :
    2 ≤ G ∧
    1 ≤ p.N ∧ p.N ≤ G ∧
    G ^ (10 ^ 12 : ℝ) ≤ S ∧
    S ^ (10 ^ 18 : ℝ) ≤ r.pay.P ∧
    r.pay.P ^ (10 ^ 12 : ℝ) ≤ p.E ∧
    p.E ^ (10000 : ℝ) ≤ p.V ∧
    G⁻¹ ≤ p.V ^ ((2 : ℝ) / 3) * p.h / p.E ∧
    p.V ^ ((2 : ℝ) / 3) * p.h / p.E ≤ G ∧
    0 < p.h ∧ 1 ≤ p.V ∧ 1 ≤ p.E ∧ 1 ≤ r.pay.P ∧ 1 ≤ S

lemma RigScale.numbers [Scale] {p r g s b} (h : RigScale p r g s b) :
    Ev i, RigNumbers (p i) (r i) (scalePower g i) (scalePower s i) := by
  have hs : 0 < s := lt_of_lt_of_le (mul_pos (by positivity) h.pos) h.opt
  filter_upwards [h.size, h.good, h.main, h.gap, h.pay, h.cell,
    (scalePower_tendsto h.pos).eventually (Filter.eventually_ge_atTop 2)] with i
    hz hr hm hg hp hc h2
  rw [scalePower_neg] at hc
  refine ⟨hz, hr, h2, hm.1, hm.2, ?_, ?_, ?_, hz.V_min, hc.1, hc.2,
    hz.h_pos, hz.V_one, hz.E_one, hr.pay.one_le, one_le_scalePower hs.le i⟩
  · rw [← Asymptotic.Npow_mul_left_apply]
    exact scalePower_mono h.opt _
  · rw [← Asymptotic.Npow_mul_left_apply, hp]
    exact scalePower_mono h.final _
  · rw [hp, ← Asymptotic.Npow_mul_left_apply]
    exact hg

end VorticityPreparation.LocalizedVorticity.Lens

namespace VorticityPreparation.LocalizedVorticity.PocketScale
open Analysis.AsymptoticField Filter

variable [Scale] {p : RepresentativeSequence Cell} {r R a g s b} (h : PocketScale p r R a g s b)
include h

theorem tendsto_N : Tendsto (fun i => (p i).N) ultra atTop :=
  Grows.tendsto h.power_le_N

theorem logV {e : ℝ} (he : 0 < e) :
    Ev i, Real.log (p i).V ≤ (p i).N ^ e :=
  Grows.log h.power_le_N h.poly (h.size.mono fun _ hs => hs.V_one) he

theorem tendsto_V : Tendsto (fun i => (p i).V) ultra atTop := by
  refine tendsto_atTop_mono' _ ?_ h.tendsto_N
  filter_upwards [h.toRigScale.numbers] with i hi
  change (p i).N ≤ (p i).V
  pay [hi.facts]

end VorticityPreparation.LocalizedVorticity.PocketScale

namespace VorticityPreparation.LocalizedVorticity

open Analysis.AsymptoticField Filter

class PocketCash (p : Cell) : Prop extends StrokeCash p where
  N_surplus : Trop.Trigger p.N
    (1 ≤ p.N ∧ 2 ≤ p.N ^ (1e-12 : ℝ) ∧ p.N ≤ p.E ^ (1e-30 : ℝ))
  log_sandwich : Trop.Trigger (Real.log p.V)
    (1 ≤ Real.log p.V ∧ Real.log p.V ≤ p.N ^ (1e-10 : ℝ))

namespace PocketPay
attribute [scoped trop_rule] PocketCash.N_surplus PocketCash.log_sandwich
end PocketPay

theorem PocketScale.pocketCash [Scale] {p r R a g s b}
    (h : PocketScale p r R a g s b) :
    Ev i, PocketCash (p i) := by
  have e : (0 : ℝ) < 1e-12 := by norm_num
  filter_upwards [h.toStrokeScale.cash, h.toRigScale.numbers,
    Grows.huge h.power_le_N 2 e,
    (Real.tendsto_log_atTop.comp h.tendsto_V).eventually (eventually_ge_atTop 1),
    h.logV (by norm_num : (0 : ℝ) < 1e-10)]
    with i cash rig large V N
  exact ⟨⟨rig.facts.2.1, large, by pay [rig.facts]⟩, V, N⟩

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
