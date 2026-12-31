module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClimateDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSky
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# World-coordinate ray-force inputs (internal)

Pointwise bounds in unscaled coordinates on the actual metric
that feed the zero-order and first-order ray-force estimates.
No condition on rays needed here.

* `charge` is the metric minus scene and carrier, consisting
  essentially of the edge field plus smooth small terms.
* `burst` marks points of strong force, only near the waist
  of a lens. Localized very closely to its fan guide.
* Carrier contraction against null velocities gains a factor
  of phase speed plus regularizer `grain`. Derivatives of the
  carrier are cheaper tangentially, still with this gain.

Near exterior horizon points:
* Encounters are transverse to generators; charge Hessian and
  other terms cost the `bill`.
* Along curves in the generator cone, the time between encounters
  is dominated by sum of `width`s (at every close pair).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Scan
open scoped Price

open Ep Cyl Filter Topology
open ER (tensor)
open Kit (Lens)

scoped notation "𝒟" => fderiv ℝ

/-- Carrier, phase covector, waist and crossing markers. -/
structure Atmosphere where
  h : GField
  k : X 4 → X 4
  burst : X 4 → Prop
  guide : Lens → ℝ → X 4
  width : X 4 → ℝ

variable [Epoch]

@[price_unfold] def grain [Cur] : ℝ := H.val ^ (-0.55 : ℝ)

def Crossing (R : Region) (x : ℋ (X 4)) : Prop :=
  R = .exterior ∧ Cv (gap (station.H .outer) x) 0

abbrev _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.sun [Cur] (R : Region) : GField := tensor R.actual

namespace Atmosphere

def charge [Cur] (A : Atmosphere) (R : Region) : GField := R.sun - R.scene.g - A.h

/-- Integrable with power gain near generator segments. -/
@[price_unfold] def bill [Cur] (A : Atmosphere) (x : X 4) : ℝ :=
  diffB ^ (-0.05 : ℝ) / A.width x

variable (A : ℋ Atmosphere) (x : ℋ (X 4)) (R : Region)

structure Gain (v : ℋ (X 4)) : Prop where
  value : K.g.Dom ((A.h x).bil v v) (H.val ^ (-1.19 : ℝ) * (|A.k x ⬝ᵥ v| + grain))
  deriv (z : ℋ (X 4)) :
    K.g.Dom ((𝒟 A.h x z).bil v v)
      (H.val ^ (0.5 : ℝ) * (|A.k x ⬝ᵥ v| + grain) * ‖z‖)
  tang (z : ℋ (X 4)) (hz : Ev (A.k x ⬝ᵥ z = 0)) :
    K.g.Dom ((𝒟 A.h x z).bil v v)
      (H.val ^ (-0.38 : ℝ) * (|A.k x ⬝ᵥ v| + grain) * ‖z‖)

/-- First-order carrier estimates, with gain. -/
structure Wave : Prop where
  smooth : UCAt ⊤ A.h x
  value : H.Bd (-1.19) (A.h x)
  deriv : H.Bd 0.5 (𝒟 A.h x)
  tang (z : ℋ (X 4)) (hz : Ev (A.k x ⬝ᵥ z = 0)) :
    K.g.Dom (𝒟 A.h x z) (H.val ^ (-0.38 : ℝ) * ‖z‖)
  kbd : K.Bd 0 (A.k x)
  kder (on : ¬ Ev (A.h =ᶠ[𝓝 x] 0)) :
    UCAt ⊤ A.k x ∧ H.Bd 0.01 (𝒟 A.k x)
  gain (v : ℋ (X 4)) (hv : K.Bd 0 v) (hn : Ev ((R.sun x).bil v v = 0)) :
    Gain A x v

structure Burst (l : ℋ Lens) : Prop where
  inner : R = .interior
  ok : Ev l.Ok
  near : K.g.Dom (x - l.pt) shutter
  guided : ∃ u : ℋ ℝ, Ev (|u| ≤ 8 * shutter) ∧
    K.g.Dom (x - A.guide l u) (diffB ^ (-0.08 : ℝ))
  along : K.Bd 0 (𝒟 (A.charge R) x l.bend.vel)

/-- Crossing budget. Seen points use width < 1. -/
structure Cost : Prop where
  width : Ev (H.val⁻¹ ≤ A.width x ∧ A.width x ≤ 1)
  clear (off : Ev (A.width x = 1)) : Ev (A.h =ᶠ[𝓝 x] 0)
  cloudy (seen : Ev (A.width x ≠ 1)) :
    K.Lo 0 (A.bill x) ∧ ordinary.Dom (1 : ℋ ℝ) (A.k x ⬝ᵥ exteriorGen x) ∧
    ordinary.Dom (A.k x) 1
  charge_sym : K.g.Sym 2 (A.charge R) x (fun _ => 1) (A.bill x)
  dk (on : ¬ Ev (A.h =ᶠ[𝓝 x] 0)) :
    K.g.Dom (𝒟 A.k x) (A.bill x)
  dh : K.g.Dom (𝒟 A.h x) (A.bill x)
  ddh (y z : ℋ (X 4)) (hy : Ev (A.k x ⬝ᵥ y = 0)) (hz : Ev (A.k x ⬝ᵥ z = 0)) :
    K.g.Dom (𝒟 (𝒟 A.h) x y z) (A.bill x * ‖y‖ * ‖z‖)

structure Good : Prop extends Wave A x R where
  zone : Ev (x ∈ R.scene.zone)
  sun : Ev (TemporalAt ⊤ R.sun x)
  compact : ∃ a, Cv (R.sun x) a ∧ Temporal a
  near : H.Bd (-0.03) (R.sun x - R.scene.g x)
  dq : K.g.Dom (𝒟 (A.charge R) x) shutter⁻¹
  quiet (off : ¬ Ev (A.burst x)) :
    K.g.Dom (𝒟 (A.charge R) x) (diffB ^ (-0.06 : ℝ))
  loud (on : Ev (A.burst x)) : ∃ l : ℋ Lens, Burst A x R l
  cross (c : Crossing R x) : Cost A x R

structure Sound (A : ℋ Atmosphere) (R : Region) : Prop where
  good (x : ℋ (X 4)) (hx : Ev (x ∈ R.chamber)) : Good A x R
  echo (ext : R = .exterior) : Ev (Periodic R.sun Δ ∧ Periodic A.h Δ ∧ Periodic A.k Δ)
  guide (int : R = .interior) (l : ℋ Lens) (ok : Ev l.Ok)
      (u : ℋ ℝ) (hu : Ev (|u| ≤ 8 * shutter)) :
    Ev (DifferentiableAt ℝ (A.guide l) u) ∧
    ordinary.Dom (deriv (A.guide l) u) 1 ∧ InFan l (deriv (A.guide l) u)
  pair {x y : ℋ (X 4)} (hx : Ev (x ∈ R.chamber)) (hy : Ev (y ∈ R.chamber))
      (cx : Crossing R x) (cy : Crossing R y) (near : ¬ K.Lo 0 (y - x))
      (sec : GeneratorSecant x y) :
    K.g.Dom (y 0 - x 0) (A.width x + A.width y)

end Atmosphere

def World : Prop := ∀ R, ∃ A : ℋ Atmosphere, Atmosphere.Sound A R

end Scan

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
