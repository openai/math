module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.ConstructionOnSequenceOfRegimes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Proof
import OAI.Analysis.AsymptoticField.Magnitude


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer
open Analysis.AsymptoticField Filter

/-! ### Construction

Use a scale and a grade ceiling tending to infinity.
The objective is successful transfer, eventually.
-/

class Target [Scale] [Params] [Spec] [Fractions] : Prop where
  matched : Ev i, (tempos i).Matched (max Spec.k i) (Fractions.frac i)

open Transfer Slot

/-! Call the Col transfer theorem, first to get nominal data, then when
ready with our commission. -/

open Program (Percent)

theorem percent_step : WStep (Fractions) (Percent : FracRep) := by
  filter_upwards
  intros
  have one : Represents (fun _ => 1) (1 : 𝓡) := Represents.one
  obtain ⟨hf, bound⟩ := one.capture_norm 𝓡 (x := Fractions.frac) (holds_of_all fun i => by
    rw [Real.norm_of_nonneg (Fractions.range i).1]
    exact (Fractions.range i).2)
  rw [norm_one] at bound
  let percent : Percent := ⟨_, bound⟩
  exact ⟨percent, ⟨hf⟩⟩

class Promise [Scale] [Params] [Capacity] [Nominal] : Prop where
  solves : Compliant

theorem prelude_step [Transfer.Goal] :
    WStep (Percent) (Capacity Capacity.PortLaw Nominal Proper DipLaw : Promise) := by
  filter_upwards [Goal.achieve] with p h
  intros
  obtain ⟨c, deg, m, pr, dip_ok, _, promise⟩ := (@h _ _).statement
  exact ⟨c, deg, m, pr, dip_ok, ⟨promise⟩⟩

theorem solution_step :
    WStep (Promise Ready Stress)
      (Event Foundation Fields Echo Gentle NearField Returns : Work) := by
  filter_upwards with p
  intros
  obtain ⟨e, b, f, echo, g, near, returns, work⟩ :=
    Promise.solves (inferInstance : Ready)
  exact ⟨e, b, f, echo, g, near, returns, work⟩

/-! After fixing nominal data on the reals, fix a rule and stress. If
possible, ask for trouble. -/

private theorem select [Params] [Spec] [Capacity] (u : Regime) (m : Prelude) :
    ∃ r τ, u.Eligible m r ∧ |τ| ≤ (u.P 270)⁻¹ ∧
      (u.Solvable m r τ → u.Perfect m) := by
  by_cases h : u.Perfect m
  · refine ⟨0, 0, u.eligible_zero m, ?_, fun _ => h⟩
    rw [abs_zero]
    exact inv_nonneg.mpr (u.P_pos _).le
  unfold Regime.Perfect at h
  push Not at h
  obtain ⟨r, legal, τ, tiny, bad⟩ := h
  exact ⟨r, τ, legal, tiny, fun h => (bad h).elim⟩

class ChallengeLaw [Scale] [Params] [Spec] [Capacity]
    [PreludeSeq] [RuleSeq] [TauSeq] : Prop where
  enough (i) : (tempos i).Solvable (plans i) (rules i) (taus i) →
    (tempos i).Perfect (plans i)

theorem challenge_step :
    WStep (Spec PreludeSeq)
      (RuleSeq EligibleLaw TauSeq Stress TauRep : ChallengeLaw) := by
  filter_upwards with p
  intros
  choose r t legal tiny enough using fun i => select (tempos i) (plans i)
  obtain ⟨hτ, bound⟩ := (represents_cpowN (-p.B 270)).capture_norm 𝓡
    (x := t) (holds_of_all fun i => by
    rw [scalePower, Real.rpow_neg (le_trans zero_le_two (Scale.two i))]
    exact tiny i)
  rw [norm_cpowN] at bound
  let stress : Stress := ⟨_, bound⟩
  let rs : RuleSeq := ⟨r⟩
  let ts : TauSeq := ⟨t⟩
  exact ⟨rs, ⟨holds_of_all legal⟩, ts, stress, ⟨hτ⟩, ⟨enough⟩⟩

/-! At the solution, all the real requirements have been established.
Hence contrary to the aim of a challenging rule, transfer is successful. -/

theorem finish_step :
    WStep (Capacity.PortLaw ChallengeLaw Tuning InBounds Layer.Law PortLaw
      LightLaw DiagnosesLaw ProgramLaw) (: Target) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Tuning.tuned, Layer.Law.result, PortLaw.matches_ports,
      LightLaw.good, DiagnosesLaw.diagnoses, ProgramLaw.matches_rule, InBounds.right]
    with i tuned body ports_ok air diag program grade
  exact ⟨inferInstance, inferInstance, plans i, tuned, grade.1, grade.2, ChallengeLaw.enough i
    ⟨ports i, vels i, rkeys i, body, ports_ok, air, diag, program⟩⟩

/-! ### Extraction -/

class Goal : Prop where
  achieve : WStep (Spec Fractions) (: Target)

theorem twoWay [Goal] : PhysicalTransfer.TwoWay := by
  filter_upwards [Goal.achieve] with p h
  intro
  obtain ⟨j, success⟩ := Regime.extract
    (fun i u _ => ∀ f : unitInterval, u.Matched (max Spec.k i) f)
    (fun {_} => holds_all.mpr fun f =>
      let fs : Fractions := ⟨fun i => f i, fun i => (f i).property⟩
      h.matched)
  refine ⟨max Spec.k j, ?_⟩
  filter_upwards [success] with n ⟨u, e, win⟩
  exact ⟨u, e, fun f hf => win 0 ⟨f, hf⟩⟩

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
