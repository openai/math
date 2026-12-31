module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Swim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs

/-!
# Sphere damping criteria

* `Calm.of_sheet` and `Calm.split`: estimate on spherical backgrounds.
* `Swim.freq`: if the seed metrics have given frequency rates, the metric
  following the cycle has the **average** rate (SB Xe).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section
namespace Damping
open Geometry Bichar Ultra Set Sphere

class CycleAPI : Prop where
  of_sheet {ν P κ : ℝ} {g : Met} {K : Set (V 3)} {h : Sheet}
    (hK : IsCompact K)
    (hg : ∀ z : V 4, sp z ∈ K → Regular g z)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hs : ∀ s x t, rad x = 1 → h.step g s x t = x)
    (hm : ∀ s x t, rad x = 1 → h.m g s x t = Real.exp (κ * (t-s)))
    (hk : |κ| < ν)
    (ho : h.Only g {z | sp z ∈ K}) :
    Calm ν g K

  split {ν R r σ : ℝ} {g : Met}
    (hi : Calm ν g {x | rad x ≤ r})
    (ho : Calm ν g {x | rad x ∈ Icc r R})
    (hr : 0 < r)
    (ht : ∀ z : V 4, rad (sp z) = r →
      (Cone.ofSlice (g z)).temporal (σ • tx 0 (sp z))) :
    Calm ν g {x | rad x ≤ R}

  freq {n : ℕ} {P Q : Hy ℝ} {g : Hy Met} {c : Hy Corr}
    {seed : ℝ → Met} {U : Set (V 4)} {K : Set (V 3)} {f : ℝ → ℝ}
    (h : Swim n P g c seed U Q)
    (hK : IsCompact K) (hU : {z | sp z ∈ K} ⊆ U)
    (hc : Continuous f) (hp : Function.Periodic f 1)
    (hs : ∀ u, Freq (f u) (seed u) K) :
    Ev (Freq (∫ x in (0 : ℝ)..1, f x) g K)

namespace Calm
export CycleAPI (of_sheet split)
end Calm

end Damping
end

namespace Sphere.Swim
export Damping.CycleAPI (freq)
end Sphere.Swim

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
