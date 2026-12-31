module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchEngine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.CalendarScales

/-!
# Observables at the creased horizon

Clauses on Jacobi and first-light readings (Ia3). Here the Y readings
of first light have the **ordinary** law on every receiver:
for all these choices the normalized readings agree up to vanishing
errors, and the script controls limits and even rates as in the smooth
cylinder problem.

These properties use only the predictable side to measure (for an
observer: up to first exit), not any choice of continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

open Filter Set Topology Readings

variable {N : Mfd 4}

/-- Listeners at the end: a generator of future null infinity
up to the last cut (Bondi clock), or any freely falling observer
arriving at a physical horizon point (e.g. proper time clock). -/
def Listens (g : Lor N) (M H B : Set N) (F : Sky N) (L : Listener N) : Prop :=
  (∃ θ, L = F.listen B θ) ∨
    ∃ γ a, Observer g M γ a ∧ (γ 0).base ∈ H ∧ L = ride γ a

/-- Observables for the creased horizon. In the first-light laws only
the calendar in the auxiliary dials matters. The trace law covers both
emitters, all first rays, and arbitrary choices of emitter affine units.
`H` is the (physical) horizon as in the causal conclusions; other
arguments as for `Obs.Conclusion`. -/
structure ConclusionC (f : Firmware) (s : Script)
    (g : Lor N) (M H : Set N) (h : Lor N) (B : Set N) (F : Sky N)
    (a : ℝ) (γ : Bool → ℝ → Tangent N) : Prop where
  jacobi : Jacobi f s g M a (γ false)
  covers : Covers h g M B
  reads (L) : Listens g M H B F L →
    (∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), L.Read h M B (γ i (-t))) ∧
    (L.trace h M B γ).Ends
  arrival : ∃ w : Dials, f.Timed w.cal ∧ BaselineLaw f s w ∧
    ∀ L, Listens g M H B F L → ∀ u : UnitsChange, ∀ i y,
      (u.trace (L.trace h M B γ)).ReadsY i y → TypicalLaw f s w y

open World
open scoped ContDiff

/-- Observable guarantee in workspace assembly. -/
class WinsC [Chambers] [Worlds] [Skies] [EmitterStart] [EngineConfig] : Prop where
  ok : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    ∀ B, w.Pre B →
      let M := B ∩ w.P
      ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
        (∀ i, w.Chip EmitterStart.profile M true i (a i) (γ i)) ∧
        TrackerPair w EmitterStart.profile M γ ∧
        ∀ H S Hstar, CausalFacts ∞ false w.g M w.σ w.P H S Hstar w.h B w.D F a γ →
          ConclusionC EngineConfig.fw EngineConfig.script w.g M H w.h B F (a false) γ

namespace Readings.TypicalLaw

/-! ## Immediate comparisons for the readings (Ia3.2) -/

open Asymptotics
local notation "soon" => 𝓝[>] (0 : ℝ)

variable {f : Firmware} {s : Script} {w : Dials} {y z : ℝ → ℝ}
  (b : BaselineLaw f s w) (h : TypicalLaw f s w y)

include b h

lemma equivalent : y ~[soon] baseline f s w :=
  h.estimate.trans_isLittleO (coarse_typical.trans_isBigO b.size.2)

lemma grows : Tendsto y soon atTop :=
  (equivalent b h).symm.tendsto_atTop (grows_of_O b.size.2 typical_top b.pos)

lemma size : y =Θ[soon] typical :=
  (equivalent b h).isTheta.trans b.size

lemma power : Tendsto (fun r => y r / speed r) soon (𝓝 0) :=
  ((size b h).1.trans_isLittleO typical_speed).tendsto_div_nhds_zero

lemma agree (hz : TypicalLaw f s w z) :
    y ~[soon] z ∧ Tendsto (fun r => fine y r - fine z r) soon (𝓝 0) := by
  have e := (equivalent b h).trans (equivalent b hz).symm
  exact ⟨e, ((show (y-z) =o[soon] z from e).trans_isBigO
    (size b hz).1).tendsto_div_nhds_zero.congr (fun _ => sub_div ..)⟩

end Readings.TypicalLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
