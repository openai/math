module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Quake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Invite

/-!
# Aiming the kernel

Subproblem for `InviteTheory`, in the continuum of carriers indexed
by lattice points (without slot packing or writing the waveform on
clocks yet). We ask for:
* a slowly varying polarization tensor `fabric` (used for the quadratic
  form `h` in the kernel calculation),
* scalar amplitudes `glow` for these carriers,
* a neutral polynomial,

to achieve the desired discrepancy via the formal kernel expression.
Here each carrier contributes twice its squared amplitude times

    K(p, k) + noise K(p, u),

where `k` is its wave covector. (See `Tone.Quake`.) The denomination
of the speed in this expression remains `u` for the tiled part, i.e.,
the normalized tile-phase gradient. Wave covectors of tones are
timelike and meet a lattice condition; we integrate over lattice labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open Tuning (Scale)
open scoped Matrix

section
variable [Zoom] {ρ : Type}

structure RayPlan (ρ : Type) where
  fabric : Base ρ → KMat 4 4
  glow : K4 → Base ρ → K
  neutral : Base ρ → KMat 4 4

/-- Normalized covector for a carrier. -/
def Backdrop.carrier (B : Backdrop ρ) (c : Scale) (s : Base ρ) (k : K4) : K4 :=
  (B.scene c s.1).carrier s.2 k

namespace RayPlan

def light (P : RayPlan ρ) (D : Demand ρ) (s : Base ρ) (p v : K4) : K :=
  kernel (D.g s)⁻¹ (P.fabric s) p v

def mix (P : RayPlan ρ) (D : Demand ρ) (c : Scale) (s : Base ρ) (p k : K4) : K :=
  2 * P.glow k s ^ 2 *
    (P.light D s p (D.carrier c s k) + D.noise s * P.light D s p (D.u s))

def beam (P : RayPlan ρ) (D : Demand ρ) (c : Scale) (s : Base ρ) (p : K4) : K :=
  ∫ᶻ k, P.mix D c s p k ∂gridZ

variable [Request] [Design] [Forecast]

abbrev feeRay (y : Year) (j : Year.Rank) : ℝ := y.aim j 110000

structure Good (y : Year) (j : Year.Rank) (ℓ : ℝ) (D : Demand ρ)
    (c : Scale) (P : RayPlan ρ) : Prop where
  fabric : Budget D.w (-feeRay y j) D.halo P.fabric
  symmetric : ∀ s ∈ D.halo, (P.fabric s).IsSymm
  trace : ∀ s ∈ D.halo, (D.g s * P.fabric s).trace = 0
  rotates (s t m r) : D.Rotated s t m r → D.η s ≠ 0 →
    P.fabric t = m * P.fabric s * mᵀ
  lifts : Lifts (Function.uncurry P.glow)
  width (k) : UniformZ D.w (P.glow k)
  price (k s) : Price (D.d / 2 - feeRay y j) (P.glow k s)
  fades (k s) : D.η s = 0 → P.glow k s = 0
  invariant (s t m r) : D.Rotated s t m r → ∀ k, P.glow k t = P.glow k s
  small (k s) : P.glow k s ≠ 0 → Price (-feeRay y j) k
  lit (k s) : P.glow k s ≠ 0 → (D.scene c s.1).Lit ℓ s.2 k
  clear (k s X) : X ∈ sphere → (∃ s' ∈ disc D.w s, P.glow k s' ≠ 0) →
    Low (feeRay y j) (form (D.g s)⁻¹ (D.ray s X) (D.carrier c s k))
  symm_neutral (s) : (P.neutral s).IsSymm
  width_neutral : UniformZ D.w P.neutral
  price_neutral (s) : Price (D.d - cost y j) (P.neutral s)
  support_neutral (s) : D.η s = 0 → P.neutral s = 0
  rotated_neutral (s t m r) : D.Rotated s t m r →
    P.neutral t = m * P.neutral s * mᵀ
  aim (s X p) : X ∈ sphere → p = D.ray s X → Low (fee y j) (D.speed s p) →
    IntegrableZ (P.mix D c s p) gridZ ∧
    Price (D.d + gain y j) (quad (P.neutral s) p + P.beam D c s p - D.goal (s, X))

end RayPlan

end

/-- Solvability of the kernel aiming problem. -/
class AimTheory : Prop where
  solve : ∀ [Zoom] [Request] [Design] [Forecast]
    {y : Year} {j : Year.Rank} {ρ : Type} [Finite ρ] {ℓ : ℝ} {D : Demand ρ} {c : Scale},
    Eligible y j ℓ D → Scale.Good y j c → ∃ P, RayPlan.Good y j ℓ D c P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
