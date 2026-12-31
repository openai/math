module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Short wave at the wall

ADS. Work entirely in short-scale units. Here the slab is
flat compact half-space: with defining function ζ (depth along −n)
and time τ. The fields depend *only* on ζ and τ, with n as parameter.
This is the normal-incidence problem. Its radiation law uses only
the two physical polarizations.

Following our convention for actual bulk residuals we work with
contravariant densities, and hence with the associated compact
divergence `divB`. Its smallness requirement allows the loss of one
depth factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open scoped Matrix

variable [Request] [Design] [Block]

namespace Slab

abbrev Ten := KMat 4 4
abbrev Field := K → K → KS2 → Ten

/-- Depth with halo. -/
def half : Set K := {ζ | 0 ≤ ζ ∨ High 0 ζ}

/-- Short profile. Includes parity under inversion through the center
(with the negative signs cancelling in `keta`). -/
structure Sheet (p : ℝ) (T : BandSpec) (F : Field) : Prop where
  lifts : LiftsOn (fun a => F a.1 a.2.1 a.2.2) (Set.univ ×ˢ half ×ˢ Set.univ)
  symm (τ ζ n) (h : ζ ∈ half) : (F τ ζ n).IsSymm
  even (τ ζ n) (h : ζ ∈ half) : F τ ζ (-n) = keta 4 * F τ ζ n * keta 4
  band (ζ n) (h : ζ ∈ half) : T.string (fun τ => F τ ζ n)
  depth (τ ζ n) (h : ζ ∈ half) : Hol (fun u => F τ u n) (kBall 0 ζ)
  angle (τ ζ n) (h : ζ ∈ half) : Hol (F τ ζ) (kBall p n)
  support (τ ζ n) (h : ζ ∈ half) (hne : F τ ζ n ≠ 0) : Price (-T.β) ζ

def depth (n : KS2) (x : KV 4) : K :=
  -(n.val ⬝ᵥ ksp x)

def restrict (n : KS2) (f : Field) : KV 4 → Ten :=
  fun x => f (x 0) (depth n x) n

def point (τ ζ : K) (n : KS2) : KV 4 :=
  ktx τ ((-ζ) • n.val)

/-- Compact equation divided by ζ⁴ (only needed in the interior). -/
def density (h : Field) : Field := fun τ ζ n =>
  (ζ ^ 4)⁻¹ • WAction.dS (depth n) 1 (fun _ => keta 4)
    (restrict n h) (point τ ζ n)

def defect (F : Field) (τ ζ : K) (n : KS2) : KV 4 :=
  WAction.divB (depth n) (fun _ => keta 4) (restrict n F) (point τ ζ n)

/-- Forcing with required prices. -/
structure Need (p : ℝ) (T : BandSpec) (v : ℝ) (F : Field) : Prop extends Sheet p T F where
  price (τ ζ n) (h : ζ ∈ half) : Price v ((1 + ζ) ^ 2 • F τ ζ n)
  small (τ ζ n) (h : ζ ∈ half) : Price (v + s 444) ((1 + ζ) • defect F τ ζ n)

/-- The response. It solves to small error out to depth 2D, over which
we will splice to the long wave using the leading radiation law. -/
structure Answer (p : ℝ) (T' : BandSpec) (v : ℝ) (D : K)
    (F : Field) (B J : Tail) (h : Field) : Prop extends Sheet p T' h where
  price (τ ζ n) (hζ : ζ ∈ half) : Price (v - s 447) (h τ ζ n)
  radial (τ ζ n) (hζ : High 0 ζ) : h τ ζ n *ᵥ ktx 0 n.val = 0
  van (τ n i) (hi : i < 3) : coeffZ (fun ζ => h τ ζ n) i = 0
  trace (τ n) : (keta 4 * coeffZ (fun ζ => h τ ζ n) 3).trace = 0
  error (τ ζ n) (hζ : ζ ∈ Set.Ioc 0 (2*D)) :
    Price (v + s 443) ((1 + ζ) ^ 2 • (density h τ ζ n - F τ ζ n))
  tail (τ ζ n) (hζ : ζ ∈ Set.Icc D (2*D)) :
    Price (v + s 443)
      (ζ⁻¹ • h τ ζ n - shore (B (τ + ζ) n + B (τ - ζ) n + J (τ - ζ) n))

end Slab

open Slab

/-- Wall-scale model solver. For given force we get an outgoing amplitude J.
We can then prescribe any incoming B, obtaining a response whose outgoing
amplitude is B+J.

The tentative profile budget T' for the response has the same temporal band
and short scale; we ask only for extra support room beyond the switching
depth, to allow a cutoff shortly afterwards.
-/
class WallTheory : Prop where
  solve {p : ℝ} {T : BandSpec} {v : ℝ} {F : Slab.Field} :
    p ∈ Set.Icc 0.9 1.1 → T.OK → T.lower → Need p T v F →
    ∃ J, Ringing p T (v - s 438) J ∧
      ∀ B, Ringing p T (v - s 441) B →
      ∀ (d β' : ℝ), T.β < d → d < β' → β' ≤ s 446 →
      ∃ h, Answer p { T with β := β' } v (mon (-d)) F B J h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
