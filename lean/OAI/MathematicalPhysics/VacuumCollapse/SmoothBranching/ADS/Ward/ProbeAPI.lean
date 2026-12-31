module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.MetricAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Input

/-!
# Quartic normalization and Green probe

Tools for calibrating the quartic by a high/low test. ADS qquartic.
The constant `μ` relates oscillator L² and bulk flux. Both relations in
`ProbeFlux` use complex bilinear spacetime pairing, with the last leg
explicitly conjugated. One can compare the two integrals semiclassically;
it is important that the normalization constant is the same.

`tally_low` uses the trilinear obstruction with two of the legs equal to a
**real** wave. The factor here is eight: trilinear obstruction for two
positives and one negative gives four; the two real inputs double this.

`probe_time` pairs against the linearized source of any metric having a
specified time monodromy, as long as it vanishes at the boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open RSec Ext MeasureTheory
open scoped Matrix Topology

/-- Positive-frequency wave in a loose gauge, specified by its curvature. -/
structure Note (y : GravOsc) (h : TDisk) : Prop extends OpenLeg h where
  state : Grav.State y
  weyl (x) (hz : 0 < defZ x) :
    EE.Spot.linWeyl baseB h x = defZ x • WCart.disk x
      (WCart.both Complex.I (graviton y (ESU.stereo.symm x))
        (TT.flip (graviton y) (ESU.stereo.symm x)))

def dt (h : TDisk) : TDisk :=
  fun x => Matrix.of fun i j => Cal.D 0 (fun y => h y i j) x

structure ProbeFlux [SecNorm] (μ : ℂ) : Prop where
  tally_low {x y y'} {a b c p q} :
    let h := a + dag a
    Note x a → Note y b → Note y' c →
    PairLeg h h p → PairLeg h b q →
    IntegrableOn (vote (dag c) (obstruction h h b p q q)) Dia.slab ∧
    tally h h b (dag c) p q q = 8 * μ * actualB y x y' x

  probe_time {y y'} {b c} {u : TDisk} {d : ℂ} :
    Note y b → Note y' c →
    (∀ x ∈ tube, Cal.niceM u x) →
    (∀ x ∈ tube, ∀ᶠ z in 𝓝 x, (u z).IsSymm) →
    Set.EqOn (shiftT (2 * Real.pi) u) (u + d • dt b) tube →
    (∀ x, defZ x = 0 → u x = 0) →
    IntegrableOn (vote (dag c) (L u)) Dia.slab ∧
    (∫ x in Dia.slab, vote (dag c) (L u) x) = d * μ * ip2 y' (Grav.energy y)

class ProbeTheory [SecNorm] : Prop where
  open_dag {a} : OpenLeg a → OpenLeg (dag a)
  open_add {a b} : OpenLeg a → OpenLeg b → OpenLeg (a + b)

  note_add {x y} {a b} : Note x a → Note y b → Note (x + y) (a + b)
  note_smul (d : ℂ) {x a} : Note x a → Note (d • x) (d • a)

  pair : ∃ k, ∃ C : ℝ, 0 < C ∧ ∀ {a b}, OpenLeg a → OpenLeg b →
    ∃ p, PairLeg a b p ∧ TNorm 4 p ≤ C * TNorm k a * TNorm k b ∧
      (dag a = a → dag b = b → dag p = p)

  input {x} {a p} :
    let h := a + dag a
    Note x a → PairLeg h h p → dag p = p →
    Delay.Input x (ReT h) ((2 : ℝ)⁻¹ • ReT p)

  flux : ∃ μ : ℂ, μ ≠ 0 ∧ ProbeFlux μ

/-- The real diagonal coefficients also provide canonical inputs
for computing optical delay. -/
class DelayTheory [SecMetric] : Prop where
  input {x} : Grav.State x → Delay.Input x (rl1 x) ((2 : ℝ)⁻¹ • rl2 x)

  wave {x} : Grav.State x → ∀ y ∈ tube,
    EE.Spot.linWeyl bg (rl1 x) y =
      defZ y • WCart.disk y (Delay.color x (ESU.stereo.symm y))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
