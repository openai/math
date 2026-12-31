module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.Calculus.JetBounds.Holder

/-! # Tame parabolic estimates

For a large-scale parameter R. Given sup control and forcing through order k−1,
we get C^{k,.9} control away from the initial time and C^k control from C^k data.

Key features:
* no assumption on the period L relative to R (but need velocity sup as input);
* a factor R^{O(k)} for each fixed order k;
* `D` may be arbitrarily larger than R and we pay it linearly.

Use `TameTheory.tr` with `IncompressibleFlow.Vorticity.IsTransport.lieTwo`, `.lieOne`, or `.adv` (see `Equations`).
The velocity high-norm hypothesis allows feedback; in particular it fits the
active equation via `TameTheory.static`. For passengers, a uniform bound by D
suffices (so one can combine with the active estimate on a terminal interval,
paying R^{O(k)} again).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff FastVector

namespace Vorticity.Chamber

open scoped FastVorticity
open RCLike (re)

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TameGain (k : ℕ) (R D a b : ℝ)
    (v : ℝ → R3 → V 3 𝕜) (u : ℝ → R3 → E) : Prop where
  after : ∀ t ∈ Icc a b, (R^2)⁻¹ ≤ t - a →
    HolderJetOn k (9/10) 1 (u t) univ (R^(10000*(k+1)) * D) ∧
    bcNorm k (v t) ≤ R^(10000*(k+1)) * D
  through : bcNorm k (u a) ≤ D → ∀ t ∈ Icc a b,
    bcNorm k (u t) ≤ R^(10000*(k+1)) * D ∧ bcNorm k (v t) ≤ R^(10000*(k+1)) * D

structure TameStatic (𝕜 : Type) [RCLike 𝕜] (k : ℕ) (R : ℝ) : Prop where
  induced {D L : ℝ} {v H u : R3 → V 3 𝕜}
    (hD : 1 ≤ D) (hL : 0 < L) (h : v = H + biotSavart L u)
    (hH : SpatiallyPeriodic k L H) (hu : SpatiallyPeriodic k L u)
    (hb : bcNorm k H ≤ D) (hv : ∀ x, ‖v x‖ ≤ R^4) :
    bcNorm k v ≤ R^20 * (D + bcNorm k u)
  sup {L : ℝ} {H u : R3 → V 3 𝕜}
    (hL : 0 < L) (hLR : L ≤ R)
    (hH : ∀ x, ‖H x‖ ≤ R) (hu : ∀ x, ‖u x‖ ≤ R) :
    ∀ x, ‖H x + biotSavart L u x‖ ≤ R^4

structure TameTr [NormedSpace 𝕜 E] (B : (R3 → V 3 𝕜) → (R3 → E) → R3 → E)
    (k : ℕ) (R : ℝ) : Prop where
  gain {D L a b : ℝ} {ν : ℝ → 𝕜} {v : ℝ → R3 → V 3 𝕜} {F u : ℝ → R3 → E}
    (hD : 1 ≤ D) (hL : 0 < L)
    (hn : Visc ν (Icc a b)) (hnl : ∀ t ∈ Icc a b, R⁻¹ ≤ re (ν t))
    (hv : CxRPer k L v (Icc a b))
    (hF : CxRPer (k-1 : ℕ) L F (Icc a b))
    (hu : CxPer k L u (Icc a b))
    (hu2 : CxPer 2 L u (Icc a b))
    (he : TransportEquation B ν v F u (Icc a b))
    (sv : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ R^4)
    (su : ∀ t ∈ Icc a b, ∀ x, ‖u t x‖ ≤ R^4)
    (bF : ∀ t ∈ Icc a b, bcNorm (k-1) (F t) ≤ D)
    (feed : ∀ t ∈ Icc a b, bcNorm k (v t) ≤ R^20 * (D + bcNorm k (u t))) :
    TameGain k R D a b v u

class TameTheory : Prop where
  static (𝕜 : Type) [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ R in atTop, TameStatic 𝕜 k R
  tr {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {B : (R3 → V 3 𝕜) → (R3 → E) → R3 → E}
    (hB : IsTransport B) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ R in atTop, TameTr B k R

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
