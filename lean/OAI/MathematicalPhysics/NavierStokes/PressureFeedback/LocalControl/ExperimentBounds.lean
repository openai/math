module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Factory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.Bench
import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicChord
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# From pressure readouts to experiment bounds

Fix a target signal. Choose a seed before choosing the disturbance.
Two estimates on the actual solution suffice to track the target.
The vorticity must remain small off the layer, and its induced field
must be close to the impulse model on the measurement regions.
See `Rig.experimentBounds_of_readout` for the hypotheses and
`Rig.Factory.experimentBounds` for their application to a factory.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open OAI.Analysis.AsymptoticField.SeparatedParameters

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set

namespace PressureFeedback

/-!
## Tracking responses in one chamber

* Use of the pressure and persistence laws of the factory to obtain
  launch directions and actual response derivatives.
* Reading estimates; parsing the spikes and the low-pass error in
  child time.

This checks the experiment criterion at full port degree. Here the
prices are assumed (a few explicit inequalities); also the requested
signals should fit the pressure law as targets.
-/

namespace Experiment.Crossing

open LocalControl Analysis.AsymptoticField

variable [Params] {u : Index} {R : Rig u} {β : ℝ → Port} {g : ℝ → Ports₂}

/-! ### Actual response -/

section Actual
open ChamberPackets Chamber

-- We only need first variations in this application.
lemma duplicate {q d} (reg : ChamberPersistence.Registered R.s R.c R.f q d) :
    ChamberPersistence.Registered R.s R.c R.f { q with second := q.first } { d with w := d.v } := by
  obtain ⟨⟨a, b, c, e⟩, i, _, f, h, _⟩ := reg
  exact ⟨⟨a, b, c, e⟩, i, i, f, h, h⟩

-- Path in D with duplicate entry datum.
lemma path (R : Rig u) (g) (r) :
    ChamberPersistence.path (R.loads g) r =
      Load.mk (fun _ => R.B.ν) 1 (R.B.incoming (r • g)) := by
  apply Load.ext <;> simp [ChamberPersistence.path, Paths.arc, Rig.loads]
  funext t
  change R.H t + r • R.duct t (g t) = R.H t + R.duct t (r • g t)
  rw [map_smul]

def chord (R : Rig u) (g : ℝ → Ports₂) (v : VF) (r : ℝ) :=
  R.B.run (R.B.omega + r • v + (r ^ 2 / 2) • v) (r • g)

lemma path_motion (R : Rig u) (g v) :
    ChamberPersistence.pathMotion R.s (R.loads g) ⟨R.omega, v, v⟩ = chord R g v := by
  funext r
  simp only [ChamberPersistence.pathMotion, path, Load.run,
    Load.ν_mk, Load.σ_mk, Load.H_mk, chamberSpeed_one]
  simp only [ChamberPersistence.data, Paths.arc, sub_zero, smul_smul, chord, div_eq_mul_inv]
  rfl

lemma extract (b : R.s.b = R.B.E) {v n}
    (act : ChamberPersistence.Actual R.s (R.loads g) ⟨R.omega, v, v⟩ n) :
    R.B.Reference ∧ EqOn R.B.baseline n.w R.B.times ∧
      CxPer 2 R.B.L n.w₁ R.B.times ∧
      EqOn (R.B.response v g) n.w₁ R.B.times := by
  have span : R.B.times = R.s.I := by unfold VX.Schedule.I; rw [b]; rfl
  have reg := act.regular
  simp only [path, Load.ν_mk, Load.σ_mk, Load.H_mk, mildSpeedRegular_one] at reg
  rw [span]
  have m := act.motion
  rw [path_motion] at m
  refine ⟨?_, ?_, act.cx.2.1.of_le (nat_le_infty 2), fun t ht => funext fun x => ?_⟩
  · have r := reg.self_of_nhds
    have inc : R.B.incoming 0 = R.B.H := by funext t; simp [Bench.incoming]
    simp [ChamberPersistence.data, inc, b] at r
    exact ⟨r.cx.of_le (nat_le_infty 2), r.eqn⟩
  · have eq : chord R g v 0 = R.B.baseline := by simp [chord, Bench.baseline]
    exact eq ▸ m.base.symm
  · change deriv (fun r => chord R g v r t x) 0 = _
    obtain ⟨_, _, _, op, hz, fields, e, -⟩ := m.nearby
    rw [e ht]
    exact ((fields.eval op x ht).der 0 hz).deriv

end Actual

end Experiment.Crossing

namespace LocalControl

open ChamberPackets Chamber Experiment Analysis.AsymptoticField

@[expose] public section

variable [Params] {u : Index} {R : Rig u}

/-- Tolerance on the vorticity outside the active layer. -/
abbrev Index.leakageBudget (u : Index) := (u.bank.small 990)⁻¹

/-- The induced field of the response tracks a model that realizes the target.
Both the baseline and the response have negligible vorticity outside the layer. -/
structure Rig.ResponseEstimate (R : Rig u) (β : ℝ → Port) (g : ℝ → Ports₂)
    (w : VX.Field) : Prop where
  reference : R.B.Reference
  baseline_leak : R.B.Leak R.B.baseline u.leakageBudget
  regular : CxPer 2 R.B.L w R.B.times
  leak : R.B.Leak w u.leakageBudget
  model : ∃ v, R.Score β g v ∧ R.Close (ChamberPersistence.selfField R.B.L w) v

/-- To perform experiments it suffices to have the bench setup and two estimates.
The first controls the disturbance. The second supplies a seed for each target
signal. This seed works against every admissible disturbance. -/
structure Rig.ExperimentBounds (R : Rig u) : Prop where
  setup : R.B.Setup u.old
  quiet {g} : R.Inputs g → R.QuietLP g
  response {β} : Target u β →
    ∃ v, R.B.Seed v ∧ (β = 0 → v = 0) ∧
      ∀ g, R.Inputs g → R.ResponseEstimate β g (R.B.response v g)

open Experiment.Crossing ChamberPersistence in
/-- A sufficient readout estimate for a rig. For registered data paired with an
impulse, suppose the actual response has the leakage bounds and its induced field
tracks the impulse model. Reserving a slot for a given target then gives a seed
before the disturbance is chosen. -/
theorem Rig.experimentBounds_of_readout
    (setup : R.B.Setup u.old) (start : R.s.a ≤ u.start) (last : R.s.b = R.B.E)
    (slots : R.Slots) (pressure : R.Pressure) (knob : 1 ≤ u.P 856)
    (readout : ∀ {g q d π}, R.Inputs g → Registered R.s R.c R.f q d →
      Pairs R.c q 1 π →
        ∃ n, Actual R.s (R.loads g) d n ∧ R.B.Leak n.w u.leakageBudget ∧
          R.B.Leak n.w₁ u.leakageBudget ∧
          R.Close (selfField R.s.L n.w₁) (R.self π (R.wind g))) :
    R.ExperimentBounds := by
  refine ⟨setup, pressure.quiet, ?_⟩
  intro β target
  -- Reserve the slot from the target alone.
  obtain ⟨z, small, zero, tryVisit⟩ := pressure.actuate target
  obtain ⟨_, _, _, useSlot⟩ := slots.available
  obtain ⟨k, ok, _, _, _, base, seed, null⟩ := useSlot z (small.trans knob)
  refine ⟨_, seed, fun e => null (zero e), ?_⟩
  -- Read first variations from persistence and compare.
  obtain ⟨π, ⟨q, reg, pair, _⟩, _, score⟩ := tryVisit _ _ ok
  have reg' := duplicate reg
  rw [base] at reg'
  intro g input
  obtain ⟨n, actual, l, l₁, close⟩ := readout input reg' pair
  obtain ⟨ref, run, cx, eq⟩ := extract last actual
  let h := setup.toSize
  refine ⟨ref, l.congr h run, cx.congr eq, l₁.congr h eq, _, score _ input, ⟨?_, ?_⟩⟩
  · intro t ht c
    rw [Rig.inward, ChamberPersistence.selfField, eq (h.observe ht)]
    exact close.toward t ht c
  · intro t ht
    have mem : t ∈ R.B.times := ⟨start.trans ht.1, ht.2⟩
    rw [Rig.outward, ChamberPersistence.selfField, eq mem]
    exact close.away t ht

/-- The estimates used in the experiments follow from persistence at the loads
`R.loads g`. Here `g` ranges over the admitted port coefficients of the rig. -/
theorem Rig.Factory.experimentBounds (h : R.Factory) : R.ExperimentBounds := by
  have := h.rates
  have knob : 1 ≤ u.bank.a 856 := by spend []
  refine Rig.experimentBounds_of_readout h.climate.setup h.room.span.1 h.room.span.2.2.1
    h.slots h.pressure knob ?_
  intro g q d π hg reg pairs
  obtain ⟨loads, wind⟩ := h.climate.permitted hg
  obtain ⟨n, reel, actual, cap, read⟩ := h.persistent.solve loads reg
  obtain ⟨⟨l, l₁⟩, close⟩ := h.audible _ _ _ loads reg _ reel cap read
  specialize close 1 π (R.wind g) pairs (by rwa [one_smul])
  rw [one_smul] at close
  exact ⟨n, actual, l, l₁, close⟩

end

end LocalControl
end PressureFeedback
end
end OAI.MathematicalPhysics.NavierStokes
