module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.AP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed

/-!
# Basic interface for the AP speed

This includes the calculus through zero duration used in the ideal rocket
train.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP

class EngineAPI : Prop where
  /-- Formula at a representative of the angle. -/
  engine_eq (e : ℝ) {L : Pt → ℝ} {s : Pt → State}
    (hL : IsInv L) (hs : IsEquiv s)
    {u : Q} (hu : u ≠ 0) {n : V 3} (hn : AP.n u = hat n) (v r : ℝ) (p : V 3) :
      let z := ((v,r⁻¹),u)
      engine e L s (v,n,r,p) = speed e (L z) (s z) r u p

  /-- Smoothness from smooth fields. -/
  engine_cd (e : ℝ) {L : Pt → ℝ} {s : Pt → State}
    {k : ℕ∞ω} (hk : k ≤ ∞) {v r : ℝ} (hr : r ≠ 0)
    {n : V 3} (hn : n ≠ 0) (p : V 3)
    (h : ∀ u : Q, u ≠ 0 →
      let z := ((v,r⁻¹),u)
      (s z).Good r⁻¹ (L z) ∧ ContDiffAt ℝ k L z ∧ ContDiffAt ℝ k s z) :
      ContDiffAt ℝ k (engine e L s).val (v,n,r,p)

  /-- No-slope formula, in terms also describing outflow at depth graphs. -/
  engine_zero (e : ℝ) {L : Pt → ℝ} {s : Pt → State}
    (hL : IsInv L) (hs : IsEquiv s) {u : Q} (hu : u ≠ 0) (v r : ℝ) :
      let p := ((v,r⁻¹),u)
      engine e L s (v,n u,r,0) = -r^2 * (s p).speed r⁻¹ (L p)

  /-- Stability and smoothness at zero duration, for slabs with smooth fields. -/
  short {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p₀ : P} {L : Pt → ℝ} {s : P → Pt → State} {F : P → Front}
    (hcd : ∀ p z, z.u ≠ 0 →
      (s p z).Good z.w (L z) ∧ ContDiffAt ℝ ∞ L z ∧
      ContDiffAt ℝ ∞ (Function.uncurry s) (p,z))
    (hf : ∀ᶠ p in 𝓝 p₀, Front.Smooth ∞ F p ∧ (F p).Regular)
    (hc : F p₀ = .round 2) :
      let H p := engine 1 L (s p)
      let G (z : P × ℝ) := (H z.1).advance 0 (F z.1) z.2
      (∀ᶠ z in 𝓝 (p₀,0),
        Front.Smooth ∞ G z ∧ (H z.1).Ride 0 (F z.1) z.2 (fun _ => 0.6)) ∧
      ∀ n, rad n = 1 →
        HasDerivAt (fun t => (G (p₀,t) n).2.1) (H p₀ (0,n,2,0)) 0

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
