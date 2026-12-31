module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup

/-!
# Moving the rim ([V] N2, E5)

The rim chart enlarges the exterior cylinder past radius one, preserving
the old transition on the original overlap. The new rim, viewed in interior
coordinates, can be taken arbitrarily close to the inner horizon H. Note that
the exterior clock, not just radius, needs modification here.

We place the rim at exterior radius R and allow buffers of width 2d on both
sides; the enlarged overlap will go all the way out to the buffer edge,
still shy of H (positive gap). We work with closed domains.

Here: data and properties. Existence in RimAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER

/-- Rim chart data. -/
structure Rim where
  /-- Enlarged exterior cylinder radius. -/
  R : ℝ
  /-- Buffer. -/
  d : ℝ
  /-- Exterior radius coordinate, extended to the whole interior.
  Away from the enlarged overlap it's just a smooth function, > R + 2d. -/
  ρ : X 4 → ℝ
  /-- Transition interior → exterior. -/
  out : X 4 → X 4
  /-- Transition exterior → interior. -/
  back : X 4 → X 4

namespace Rim

variable (r : Rim)

/-- Inner enlarged-overlap set including buffers. -/
def near := {x ∈ tube 1 | r.ρ x ≤ r.R + 2*r.d}

/-- Outer enlarged-overlap set including buffers. -/
def backSet := {x ∈ tube (r.R + 2*r.d) | 0.5 ≤ rad x}

/-- Collar: the annulus at the rim (exterior coordinates). -/
def collar := {x | rad x ∈ Icc (r.R-r.d) (r.R+r.d)}

/-- Interior up to and including collar. -/
def core := {x ∈ tube 1 | r.R - r.d ≤ r.ρ x}

/-- Interior enclosed by the rim. -/
def enclosed := {x ∈ tube 1 | r.R ≤ r.ρ x}

/-- Chart properties independent of metric. -/
structure Chart (L : ℝ) : Prop where
  width : 0 < r.d
  lo : 1 < r.R - 2*r.d
  hi : r.R + 2*r.d < 1.26
  reg : COn ⊤ r.ρ (tube 1)
  periodic : Cyl.Periodic r.ρ L
  reg_out : COn ⊤ r.out r.near
  reg_back : COn ⊤ r.back r.backSet
  echo_out (x) : r.out (echo .inner L x) = echo .outer L (r.out x)
  echo_back (x) : r.back (echo .outer L x) = echo .inner L (r.back x)
  maps_out : MapsTo r.out r.near r.backSet
  maps_back : MapsTo r.back r.backSet r.near
  radius : ∀ x ∈ r.near, rad (r.out x) = r.ρ x
  back_out : ∀ x ∈ r.near, r.back ∘ r.out =ᶠ[𝓝 x] id
  out_back : ∀ x ∈ r.backSet, r.out ∘ r.back =ᶠ[𝓝 x] id
  over : ∀ x ∈ tube 1, x ∈ Cyl.over ↔ r.ρ x ≤ 1
  out_eq : ∀ x ∈ Cyl.over, r.out =ᶠ[𝓝 x] cross .inner
  back_eq : ∀ x ∈ Cyl.over, r.back =ᶠ[𝓝 x] cross .outer

/-- Clock choice preserves orientation; levels spacelike. -/
structure Good (L : ℝ) (g : GField) (h : Horizon) : Prop extends r.Chart L where
  time : ∀ x ∈ r.near, IsTime (g x) dtCov (jac r.out x 0)
  radial : ∀ x ∈ r.near, IsTime (g x) dtCov (-grad4 r.ρ x)
  room : ∀ x ∈ r.near, 0 < gap h x

/-- Closeness (δ > 0). Through collar we're either on the inside of H
or δ-close, since gap is signed. -/
def Close (h : Horizon) (δ : ℝ) :=
  ∀ x ∈ r.core, gap h x < δ

/-- Splice two fields to cover the enlarged exterior chart. -/
def splice {E : Type} (f g : X 4 → E) (x : X 4) : E :=
  if rad x ≤ 0.75 then f x else g x

/-- Enlarged exterior base metric. -/
def metric (m : CoreModel) : TenF :=
  splice (m.g .outer) (pullTen r.back (m.g .inner))

/-- Enlarged exterior settings. Channels same (supported strictly in cap). -/
def par (b : Background) : Settings :=
  let i := b.par .inner
  let e := b.par .outer
  { e with
    ell := splice e.ell (i.ell ∘ r.back)
    conn := splice e.conn (pullConn r.back i.conn)
    T := splice e.T (pullVec r.back i.T)
    b := splice e.b (pullCov r.back i.b) }

abbrev law (b : Background) : Law :=
  (r.par b).repeated 0 b.L

end Rim

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
