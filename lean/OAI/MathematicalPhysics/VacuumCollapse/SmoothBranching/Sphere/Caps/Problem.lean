module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse

/-!
# Double-null potentials and the Scri problem

Compare CLK S8–9 and SB Io1.2. We use triangular Cartesian caps with double
null coordinates
`u = τ − r`, `v = τ + r`, where `r` is Cartesian radius. Time τ runs
*away* from the Cauchy disk (towards Scri), on either cap.

Here are the scalar objects and the interior extension problem. Each cap
has an interior region built in a single adiabatic strip; across one chosen
ray in the vacuum region we join an explicit Schwarzschild exterior. This
avoids the spatial corner. The interior problem includes smooth conformal
extension through Scri, including through the tip for the past cap, and
matching the bottom germ and a trace on the chosen ray. The trace suffices
for gluing by vacuum uniqueness. See `ScriAPI` and `DN.Vacuum`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

/-! ## Double-null potentials -/

/-- One value of a potential. Physical metric
`ρ⁻² (−2h du dv + γ)`, with γ unit round. Physical brightness `φ(w)² / π`
at angular momentum one and covector component `p_v = w > 0`; zero on
radial covectors. -/
@[ext] structure Pixel where
  h : ℝ
  ρ : ℝ
  φ : ℝ → ℝ

/-- Potential in double-null coordinates. -/
abbrev DN := ℝ × ℝ → Pixel

def DN.h (F : DN) (z : ℝ × ℝ) := (F z).h

def DN.ρ (F : DN) (z : ℝ × ℝ) := (F z).ρ

def DN.φ (F : DN) (z : ℝ × ℝ) := (F z).φ

def du (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ f z (1, 0)

def dv (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ f z (0, 1)

/-- A regular signed-reciprocal-radius chart; ν = 0. Mass is the Hawking
mass, continued even through Scri. Only require the singular equations off
Scri. -/
structure SmoothPulse (p : Pulse) (n : ℕ) (mass : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : Prop where
  base : p.BaseRegular n t
  law : p.Law 0 t
  cd_mass : ContDiffAt ℝ n mass t
  signed : p.R t ≠ 0 → p.Regular n t ∧ p.Solves 0 t ∧
    p.A t = 1 - 2 * mass t * p.R t

/-- Hawking mass expression for ν = 0, away from R = 0. -/
def schwarzMass (p : Pulse) (t : ℝ × ℝ) : ℝ := (1 - p.A t) / (2 * p.R t)

/-- Presentation of the DN fields by a product chart.
The chart orientation is *opposite* the direction towards Scri. -/
structure Lens where
  p : Pulse
  mass : ℝ × ℝ → ℝ
  s : ℝ → ℝ
  y : ℝ × ℝ → ℝ

namespace Lens

variable (W : Lens)

def coords (z : ℝ × ℝ) := (W.s z.2, W.y z)

def dn : DN :=
  fun z => ⟨deriv W.s z.2 * du W.y z, W.p.R (W.coords z),
    fun w => W.p.f (W.coords z) (-2 * w / deriv W.s z.2)⟩

structure Good (n : ℕ) (z : ℝ × ℝ) : Prop where
  cd_s : ContDiffAt ℝ n W.s z.2
  cd_y : ContDiffAt ℝ n W.y z
  neg : deriv W.s z.2 < 0
  du_neg : du W.y z < 0
  flow : dv W.y z = W.p.q (W.coords z) * deriv W.s z.2
  smooth : SmoothPulse W.p n W.mass (W.coords z)

/-- Representation through a neighborhood. -/
def Presents (n : ℕ) (F : DN) (z : ℝ × ℝ) : Prop :=
  F =ᶠ[𝓝 z] W.dn ∧ ∀ᶠ t in 𝓝 z, W.Good n t

end Lens

namespace DN

variable (F : DN)

/-- Differential of the Killing-retarded-time label in vacuum. -/
def jac (z : ℝ × ℝ) := -F.h z / dv F.ρ z

/-- Vacuum equations for use with `dv ρ < 0`. Mass `m`.
These equations, including at Scri, are nonsingular. -/
structure Vacuum (n : ℕ) (m : ℝ) (z : ℝ × ℝ) : Prop where
  cd_h : ContDiffAt ℝ n F.h z
  cd_ρ : ContDiffAt ℝ n F.ρ z
  pos : 0 < F.h z
  dv_neg : dv F.ρ z < 0
  dark : F.φ z = 0
  du_eq : du F.ρ z = F.jac z * (1 - 2 * m * F.ρ z) * F.ρ z^2 / 2
  dv_jac : dv F.jac z = 0

/-- Local scalar criterion for the Einstein, gas and conformal extension
conditions. In vacuum we can use the DN equations directly. -/
def Regular (n : ℕ) (z : ℝ × ℝ) : Prop :=
  dv F.ρ z < 0 ∧
  ((∃ W : Lens, W.Presents n F z) ∨ ∃ m, ∀ᶠ t in 𝓝 z, F.Vacuum n m t)

/-- Flat model in labels with compactifying reparametrization `b`. Minkowski
null labels are `-1/b`. -/
def flat (b : ℝ → ℝ) : DN := fun (u, v) =>
  ⟨2 * deriv b u * deriv b v / (b u - b v)^2, 2 * b u * b v / (b u - b v), 0⟩

/-- Conditions off-axis up through Scri at `v = T`. -/
structure Good (n : ℕ) (T : ℝ) (z : ℝ × ℝ) : Prop where
  regular : F.Regular n z
  pos : z.2 < T → 0 < F.ρ z
  scri : ∀ᶠ u in 𝓝 z.1, z.2 = T → F.ρ (u, T) = 0

/-- Condition near a point of the axis, including the tip. -/
def Axis (n : ℕ) (T v : ℝ) : Prop :=
  ∃ b, ContDiffAt ℝ n b v ∧ deriv b v < 0 ∧ (v < T → 0 < b v) ∧ (v = T → b v = 0) ∧
    ∀ᶠ z in 𝓝 (v, v), z.1 < z.2 → F z = flat b z

end DN

/-! ## Interior extension -/

/-- An adiabatic patch, ν = 1, with spacelike upper edge, and either a
Minkowskian end at negative y or a lower truncation. -/
structure Strip where
  p : Pulse
  left : ℝ
  edge : ℝ → ℝ

namespace Strip

variable (W : Strip)

/-- `a = 0` full (including past), `a > 0` truncated future. -/
def covers (a : ℝ) (t : ℝ × ℝ) : Prop :=
  t.2 ≤ W.edge t.1 ∧ (0 < a → W.left ≤ t.2)

/-- Early conditions on the bounded part of each y slice. Expansion on
a middle strip attracts K-rays backwards. Gas confined to that strip.
Upper edge stays above, in vacuum. -/
structure Early (S low high c M : ℝ) : Prop where
  left_lt : W.left < low
  gap : low < high
  buffer : ∃ b, high < b ∧ ∀ s ≤ S, b ≤ W.edge s
  rate : 0 < c
  big : 0 < M
  expansion {s y} : s ≤ S → y ∈ Icc low high → W.p.k (s,y) ≤ -c
  low_sign {s y} : s ≤ S → y ∈ Icc W.left low → W.p.q (s,y) ≤ -c
  high_sign {s y} : s ≤ S → y ∈ Icc high (W.edge s) → c ≤ W.p.q (s,y)
  gas {s y u} : s ≤ S → y ∈ Icc W.left (W.edge s) → W.p.gas ((s,y),u) ≠ 0 → y ∈ Icc low high
  bounds {s y} : s ≤ S → y ∈ Icc W.left (W.edge s) →
    |W.p.q (s,y)| ≤ M ∧ |W.p.k (s,y)| ≤ M ∧ |Pulse.dy W.p.k (s,y)| ≤ M ∧
    W.p.R (s,y) ∈ Icc M⁻¹ M ∧ W.p.l (s,y) ∈ Icc M⁻¹ M ∧
    W.p.P (s,y) ∈ Icc M⁻¹ M ∧ W.p.Support M (s,y)
  endpoint : ∀ᶠ t in 𝓝 (S,W.edge S), ∀ u, W.p.gas (t,u) = 0

structure Good (n : ℕ) (a S : ℝ) : Prop where
  cd_edge : ContDiff ℝ n W.edge
  bounded : ∃ B, ∀ s, W.edge s < B
  width (s) : W.left < W.edge s
  left_sign (s) : W.p.q (s, W.left) < 0
  edge_sign (s) : deriv W.edge s < W.p.q (s, W.edge s)
  left_past : a = 0 → W.left = -4
  core : a = 0 → ∀ s y, y ≤ W.left → W.p.Same Pulse.flat (s,y) (s,y)
  solves {t} : W.covers a t → ∀ᶠ z in 𝓝 t,
    W.p.Regular n z ∧ W.p.Solves 1 z ∧ W.p.Positive z
  early : ∃ low high c M, W.Early S low high c M

end Strip

/-- Self-similarly normalized null coordinates of a cut, parametrized by the
cap radius on the bottom. -/
structure Cut where
  s : ℝ → ℝ
  y : ℝ → ℝ

namespace Cut

variable (J : Cut)

def coords (t : ℝ) := (J.s t, J.y t)

/-- Half the radial metric coefficient in the product metric. -/
def d (p : Pulse) (t : ℝ) :=
  deriv J.s t * (deriv J.s t * p.q (J.coords t) - deriv J.y t)

/-- Retarded Minkowski time in the core. -/
def ret (v : ℝ) := -Real.exp (-J.s v)

/-- Formula for y in the core near `u=v=0`. -/
def coreY (u v : ℝ) := 2 * J.ret v / (J.ret u - J.ret v)

def lens (p : Pulse) (Y : ℝ × ℝ → ℝ) : Lens :=
  ⟨p.physical, schwarzMass p.physical, J.s, Y⟩

/-- An inner portion of a bottom. -/
structure Good (W : Strip) (n : ℕ) (a L : ℝ) : Prop where
  nonneg : 0 ≤ a
  gap : a < L
  cd_s {t} : t ∈ Icc a L → ContDiffAt ℝ n J.s t
  cd_y {t} : t ∈ Icc a L → 0 < t → ContDiffAt ℝ n J.y t
  neg {t} : t ∈ Icc a L → deriv J.s t < 0
  pos {t} : t ∈ Icc a L → 0 < t → 0 < J.d W.p t
  covers {t} : t ∈ Icc a L → 0 < t → W.covers a (J.coords t)
  center : a = 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), J.y t = J.coreY (-t) t
  edge : J.y L = W.edge (J.s L)

/-- A parametrization of the divider by reciprocal area radius `X(v)`.
Germ compatibility at L in terms of mass on the cut there. In the vacuum
region at the endpoint this ensures agreement with the parameter `J.s`
already coming from the cut. -/
structure Trace (p : Pulse) (n : ℕ) (L T : ℝ) (X : ℝ → ℝ) : Prop where
  gap : L < T
  cd {v} : v ∈ Icc L T → ContDiffAt ℝ n X v
  neg {v} : v ∈ Icc L T → deriv X v < 0
  at_L : X L = p.physical.R (J.coords L)
  at_T : X T = 0
  compat : ∀ᶠ v in 𝓝 L,
    deriv X v = deriv J.s v *
      ((1 - 2 * schwarzMass p.physical (J.coords v) * X v) * X v ^ 2 /
        (2 * p.physical.l (J.coords v) * p.physical.R (J.coords v)))

/-- Interior bottom chart germ. -/
def Bottom (p : Pulse) (n : ℕ) (a L : ℝ) (F : DN) : Prop :=
  ∃ Y : ℝ × ℝ → ℝ,
    (∀ t ∈ Icc a L, 0 < t →
      (J.lens p Y).Presents n F (-t,t) ∧ (∀ᶠ r in 𝓝 t, Y (-r,r) = J.y r)) ∧
    (a = 0 → ∀ᶠ z in 𝓝 (0, 0), z.1 < z.2 →
      Y z = J.coreY z.1 z.2 ∧ (J.lens p Y).Presents n F z)

end Cut

/-- Triangular domain without the axis. -/
structure Triangle (a T : ℝ) (z : ℝ × ℝ) : Prop where
  lt : z.1 < z.2
  lower : -z.2 ≤ z.1
  upper : z.2 ≤ T
  future : 0 < a → z.1 ≤ -a

/-- The interior-side solution on and through its boundary. -/
structure DN.Interior (F : DN) (p : Pulse) (J : Cut) (n : ℕ) (a L T : ℝ) (X : ℝ → ℝ) : Prop where
  good {z} : Triangle a T z → -L ≤ z.1 → F.Good n T z
  axis : a = 0 → ∀ v ∈ Icc 0 T, F.Axis n T v
  bottom : J.Bottom p n a L F
  dark {v} : v ∈ Icc L T → ∀ᶠ z in 𝓝 (-L,v), F.φ z = 0
  trace {v} : v ∈ Icc L T → ∀ᶠ w in 𝓝 v, F.ρ (-L,w) = X w

/-- Interior extension problem. Cf. CLK S8, particularly S8c. -/
class ScriAPI : Prop where
  fill {W : Strip} {J : Cut} {n : ℕ} {a L T : ℝ} {X : ℝ → ℝ} :
    10 ≤ n →
    W.Good (n+40) a (J.s L) →
    J.Good W (n+40) a L →
    J.Trace W.p (n+40) L T X →
    ∃ F : DN, F.Interior W.p J n a L T X

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
