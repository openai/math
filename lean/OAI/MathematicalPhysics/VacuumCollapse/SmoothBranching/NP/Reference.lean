module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Prep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Clock

/-!
# Setting for the characteristic preparation

There are natural reference fields on scri with the radiation of the
quiet center. Near the vertex we compare also to a closely matched flat
field; this is needed in the passage from decaying to Schwartz news.

For formal solutions we need good estimates in a collar at all scales.
Here we specify what the preparation uses (in addition to the general
geometry of `Rig`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open Cartan News G Clock Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## The reference marking -/

structure Reference where
  f : News
  z : V 4 → V 4
  w : V 4 → ℝ
  v : V 4 → V 4
  T : SkyFrame
  /-- Flat comparison field near the vertex. -/
  star : WField
  /-- Collar width. -/
  κ : ℝ
  /-- Retraction from clock collar to marked cylinder. -/
  point : V 4 → V 4

namespace Reference

variable (k : Reference)

def Astar (r : Rig) : Conn := cx r.b k.star

/-- Bounds for scaled frame components at a collar sample. -/
structure Scaled (d : Hy ℝ) (c : Hy (V 4)) : Prop where
  w : d * k.w (k.point c) ≐ 1
  time : d * (1 + |k.point c 0|) ≐ 1
  early : Near atBot (c 0) → Ev (0 ≤ k.point c 0)
  jets_time : AllJetAt .base 1 (fun x => d * k.point x 0) c
  jets_sp : AllJetAt .base 1 (fun x => sp (k.point x)) c
  jets_w : AllJetAt .base 1 (fun x => d * k.w (k.point x)) c
  jets_ξ : AllJetAt .base 1 (fun x => boost d *ᵥ k.T.ξ (k.point x)) c
  jets_L : AllJetAt .base 1 (fun x => boostI d (k.T.L (k.point x))) c
  jets_E (i) : AllJetAt .base 1 (fun x => boost d *ᵥ k.T.E i (k.point x)) c
  jets_N : AllJetAt .base 1 (fun x => d • (boost d *ᵥ k.T.N (k.point x))) c

structure Valid (r : Rig) : Prop where
  smooth : News.Smooth k.f
  control : ∀ m, ∃ C, Control m 4 k.f C
  parametrizes : Parametrizes k.z
  L_eq : ∀ p ∈ cyl, k.T.L p = r.I0 (k.z p)

  /-- The reference solution realizes the prescription. -/
  reference {σ c b} : Angular σ → Primitive σ k.f →
    (∀ p ∈ cyl, AspectsAt σ c b p) → CoeffDecay σ c b →
    ∀ p ∈ cyl,
      ConfigAt k.T r.A0 k.z k.w k.v σ p ∧ MixedAt k.T r.A0 k.z k.v σ c b p

  /-- Flat comparison with same frame. -/
  flat : ∀ᶠ x in 𝓝 (0 : V 4),
    ContDiffAt ℝ ∞ k.star x ∧
    Regular (k.Astar r) ∞ x ∧ F (k.Astar r) x = 0 ∧
    (x ∈ scri → e (k.Astar r x) = e (r.A0 x)) ∧
    (∀ p ∈ cyl, k.z p = x → ConfigAt k.T (k.Astar r) k.z k.w k.v 0 p)

  /-- On vertex scales the comparison field matches through third order. -/
  order (d : Hy ℝ) (x : Hy (V 4)) : Ev (0 < d) → d ≺ 1 → ‖x‖ ≲ 1 →
    AllJetAt .base (d ^ 4) (fun y => scaleW d (k.star (d • y) - r.w0 (d • y))) x

  tip (l : List (Fin 4)) (i : Slot) :
    l.length + (grade i).val < 4 → pds l (k.star - r.w0) 0 i = 0

  band : Band r k.κ
  point_mem : MapsTo k.point (tube k.κ) cyl
  point_cd : ∀ c ∈ tube k.κ, ContDiffAt ℝ ∞ k.point c
  point_map : ∀ c ∈ tube k.κ, k.z (k.point c) = cz (toCyl c)
  point_left : ∀ p ∈ cyl, k.point (zc (k.z p)) = p

  scaled (d : Hy ℝ) (c : Hy (V 4)) : Ev (c ∈ tube k.κ) →
    Ev (0 < d) → d ≐ mesh (c 0) → k.Scaled d c

end Reference

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
