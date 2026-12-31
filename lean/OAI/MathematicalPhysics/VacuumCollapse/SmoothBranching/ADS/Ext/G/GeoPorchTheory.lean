module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Patch

/-!
# Low-order controls through an exterior stage

AdS exact construction: geometry interface at one zoom scale.

`PorchTheory`, with:
* `Ground.report`: given combined controls including a healthy fleet.
  The ray statements are *exact*, and we also have Jacobi bounds
  with an absolute constant (same for all zoom scales and all inputs).
  The dual clause allows synthesizing any trace-free metric variation
  using tilted null squares.
* Two pointwise tests, also without a fleet:
  `Porch.Breeze.firm`, `Porch.Breeze.safe`, useful e.g. in
  throughput of denominators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Set
open scoped Matrix

namespace Porch

variable [Zoom]

/-- Light background assumptions. -/
structure Breeze (b : Ticks K) : Prop where
  ticks : b.Good
  tiny : b.Tiny
  slack : b.slack ≤ (1/10)^1000

/-- Several pointwise tests require only this proximity. -/
def NearSch (b : Ticks K) (x : KV 4) (m : Sq 4 K) : Prop :=
  m.IsSymm ∧ AbsM (b.slack ^ 5) (m - b.sch x)

def NearDQ (b : Ticks K) (x : KV 4) (i : Bool) (u : KV 4) : Prop :=
  AbsV (b.slack ^ 5) (u - (dt - (legSign i / b.lapse x) • dr x))

/-! ## Algebraic reports -/

/-- Firm metric, with Price consequences. -/
structure Firm (x : KV 4) (m : Sq 4 K) : Prop where
  symm : m.IsSymm
  bound : AbsM 10 m
  inv_bound : AbsM 10 m⁻¹
  det_bound : -m.det ∈ Icc 0.01 10
  price : Price 0 m
  inv : Price 0 m⁻¹
  det : ExactPrice 0 m.det
  slice (v : KV 4) : v 0 = 0 → 0.1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (m *ᵥ v)
  tt_neg : m 0 0 ≤ -0.1
  inv_tt_neg : m⁻¹ 0 0 ≤ -0.1
  inv_tt : ExactPrice 0 (m⁻¹ 0 0)
  rr_pos : 0.1 ≤ dr x ⬝ᵥ (m⁻¹ *ᵥ dr x)
  rr : ExactPrice 0 (dr x ⬝ᵥ (m⁻¹ *ᵥ dr x))

/-! Optical denominators (matching `Seed.optMetric`, `Seed.optCos`, `Seed.discr`). -/

def polarForm (z : TS K) (m : Sq 4 K) : Sq 4 K :=
  (polarJac z.loc)ᵀ * m * polarJac z.loc

def cosTarget (z d : TS K) : K := K.cos ((z.2.1 + d.2.2) 2)

def discr (z : TS K) (m : Sq 4 K) (d : TS K) : K :=
  let u := (polarForm z m)⁻¹
  let p := ktx 0 (z.2.2 + d.2.1)
  (u *ᵥ p) 0 ^ 2 - u 0 0 * (p ⬝ᵥ (u *ᵥ p))

/-- Kinematics of the phase-space vector used to transport. -/
def Flight (z : TS K) (m : Sq 4 K) (d V : TS K) : Prop :=
  V.1 = 1 ∧ ∀ i, V.2.1 i = difZ (OpticK.root (polarForm z m)) (z.2.2 + d.2.1) (Pi.single i 1)

/-- Optical report, given metric at seat (`m`, compactified) and gradient
of A (`d`). The last estimate makes the optical transport divisor
sharp on fast waves. -/
structure Safe (b : Ticks K) (z : TS K) (m : Sq 4 K) (d : TS K) : Prop where
  radius : srad (b.seat z) ∈ Icc (2.9 * b.m) (3.1 * b.m)
  det : ExactPrice 0 (polarForm z m).det
  upper : ExactPrice 0 ((polarForm z m)⁻¹ 0 0)
  cos : ExactPrice 0 (cosTarget z d)
  discr_price : ExactPrice 0 (discr z m d)
  discr_pos : 0 < discr z m d
  seat {V} : Flight z m d V → Price 0 (b.m⁻¹ • difZ b.seat z V)
  kick {V u i} : Flight z m d V → NearDQ b (b.seat z) i u →
    |u ⬝ᵥ (b.m⁻¹ • difZ b.seat z V) - 1| ≤ b.slack ^ 4

/-! ## Ray reports -/

variable (b : Booth K) (g : KV 4 → Sq 4 K) (p p' : Pencil K) (i : Bool)

/-- At a pulse (in event coordinates). -/
structure Ray (x : KV 4) : Prop where
  near : NearDQ b.toTicks x i (p.dq i x)
  dq : AbsV 10 (p.dq i x)
  k : AbsV 10 (p.ray g i x)
  speed_bound : |p.speed g i x + legSign i| ≤ b.slack ^ 4
  speed : ExactPrice 0 (p.speed g i x)
  T : ExactPrice 0 (p.dq i x ⬝ᵥ b.T x)
  null : p.dq i x ⬝ᵥ p.ray g i x = 0
  y : difZ (p.y i) x (p.ray g i x) = 0
  Q : difZ (p.Q i) x (p.ray g i x) = p.speed g i x • dr (p.Q i x)

/-- At both pulses. -/
structure Cross (x : KV 4) : Prop where
  jump : ExactPrice 0 (dr x ⬝ᵥ (p.dq true x - p'.dq false x))
  inner : ExactPrice 0 (p.dq true x ⬝ᵥ p'.ray g false x)

/-- Jacobi estimate in ruling coordinates.

Aperture-uniform estimates with radial derivatives at annulus
scale. `P = p.P i`; the radial vector under P is a multiple of
the ray. The angular vectors are orthogonal to this null vector.
-/
structure Jacobi (C : ℕ) (ξ : KV 4) : Prop where
  flow : difZ (p.P i) ξ (dr ξ) =
    (p.speed g i (p.P i ξ))⁻¹ • p.ray g i (p.P i ξ)
  radial : AbsV 10 (difZ (p.P i) ξ (dr ξ))
  angular_bound (v : KV 3) : v ⬝ᵥ sdir ξ = 0 → AbsV 1 v → AbsV 10 (p.angular i ξ v)
  orthogonal (v : KV 3) : v ⬝ᵥ sdir ξ = 0 →
    p.dq i (p.P i ξ) ⬝ᵥ p.angular i ξ v = 0
  area (v : KV 3) : v ⬝ᵥ sdir ξ = 0 →
    p.angular i ξ v ⬝ᵥ (g (p.P i ξ) *ᵥ p.angular i ξ v) ∈
      Icc (0.1 * (v ⬝ᵥ v)) (2 * (v ⬝ᵥ v))
  angular' (v : KV 3) : v ⬝ᵥ sdir ξ = 0 → AbsV 1 v →
    AbsV C (difZ (fun η => p.angular i η v) ξ (srad ξ • dr ξ))
  radial' : AbsV C (difZ (fun η => difZ (p.P i) η (dr η)) ξ (srad ξ • dr ξ))
  speed' : |difZ (fun η => p.speed g i (p.P i η)) ξ (srad ξ • dr ξ)| ≤ C

/-! ## Profile regularity -/

/-- Polarities of the two chart maps. -/
structure Chart (e : K) : Prop where
  P_rad : ∀ x ∈ b.Dom e, srad (p.P i x) = srad x
  Q_rad : ∀ x ∈ b.Dom e, srad (p.Q i x) = srad x
  PQ : ∀ x ∈ b.Dom e, p.P i (p.Q i x) = x
  QP : ∀ x ∈ b.Dom e, p.Q i (p.P i x) = x
  jacL : ∀ x ∈ b.Dom e, Cal.Jac (p.P i) (p.Q i x) * Cal.Jac (p.Q i) x = 1
  jacR : ∀ x ∈ b.Dom e, Cal.Jac (p.Q i) (p.P i x) * Cal.Jac (p.P i) x = 1
  mapsP : MapsTo (p.P i) (b.Dom e) (b.Dom e)
  mapsQ : MapsTo (p.Q i) (b.Dom e) (b.Dom e)
  discP {r} (x : KV 4) : σG/2 ≤ r → MapsTo (p.P i) (disc r x) (disc r (p.P i x))
  discQ {r} (x : KV 4) : σG/2 ≤ r → MapsTo (p.Q i) (disc r x) (disc r (p.Q i x))

/-- Field regularity of both charts and low geometric inputs. -/
structure Texture (M : Mesh (KV 4)) : Prop where
  P : M.pad.Map M.pad (p.P i)
  Q : M.pad.Map M.pad (p.Q i)
  dP : Fringe M.pad 0 (Cal.Jac (p.P i))
  dQ : Fringe M.pad 0 (Cal.Jac (p.Q i))
  dq : Fringe M.pad 0 (p.dq i)
  y : Fringe M.pad 0 (p.y i)
  dy (v : KV 4) : Price 0 v → Fringe M.pad 0 (fun x => difZ (p.y i) x v)
  k : Fringe M.pad 0 (p.ray g i)
  speed : Fringe M.pad 0 (p.speed g i)

/-- Regularity independent of choice of pencil. -/
structure Soft (M : Mesh (KV 4)) : Prop where
  metric : Fringe M.pad 0 g
  inv : Fringe M.pad 0 (fun x => (g x)⁻¹)
  dg (v : KV 4) : Price 0 v → Fringe M.pad 0 (fun x => difZ g x v)
  T : Fringe M.pad 0 b.T

def Round (U : Set (KV 4)) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → srad x = srad y → y ∈ U

def physical (x : KV 4) : Sq 4 K := ((omega x)^2)⁻¹ • g x

variable (f : Fleet K)

structure Skin (M : Mesh (KV 4)) : Prop extends Soft b g M where
  texture (t : Tilt) (i : Bool) : Texture g (f.pen t) i M

structure Brine (r : ℝ) (e : K) : Prop extends Skin b g f (Mesh.wall r (b.Sea e)) where
  physical_fee : Fringe (Mesh.wall r (b.Sea e)).pad (-2*wallFee) (physical g)
  physical_inv : Fringe (Mesh.wall r (b.Sea e)).pad 0 (fun x => (physical g x)⁻¹)

/-! ## Synthesizing variations -/

/-- A time-window for control. -/
def mouth : Set (KV 4) :=
  {x | ∃ j, IntK j ∧ |(x 0 - j*b.period) / b.m - f.speaker| ≤ 1000 ∧ srad x ≤ 5*b.m}

/-- A whole first-chord window. -/
def zone : Set (KV 4) :=
  {x | b.Near 0 0.1 (f.base.q true x)}

def paint (c : Tilt → KV 4 → Sq 4 K) (x : KV 4) (t : Tilt) (h : Sq 4 K) : K :=
  ∑ i, ∑ j, c t x i j * h i j

/-- Coefficients for synthesizing an arbitrary symmetric trace-free
variation from tilted null squares. They work even through the
whole zone, with only a fixed price toll.

Use at sources supported in `mouth`.
-/
structure Dual (e : K) (c : Tilt → KV 4 → Sq 4 K) : Prop where
  regular (t : Tilt) : Fringe (Mesh.disc (σG/2) (b.Dom e ∩ zone b f)).pad (-10) (c t)
  periodic (t : Tilt) : ∀ x ∈ b.Dom e ∩ zone b f, ∀ j, IntK j →
    c t (x + (j*b.period) • dt) = c t x
  decomposition : ∀ x ∈ b.Dom e ∩ zone b f, ∀ h : Sq 4 K, h.IsSymm →
    ((g x)⁻¹ * h).trace = 0 →
    h = ∑ t, paint c x t h • KerrK.square ((f.pen t).dq true x)

/-! ## Combined report -/

structure Daylight (e : K) (C : ℕ) : Prop where
  breeze : Breeze b.toTicks
  near {x} : x ∈ b.Dom e → NearSch b.toTicks x (g x)
  metric {x} : x ∈ b.Dom e → Firm x (g x)
  christ {x} : x ∈ b.Dom e → ∀ i j k, |srad x * EE.Spot.christ g x i j k| ≤ C

  chart (t : Tilt) (i : Bool) : Chart b (f.pen t) i e
  ray {x t i} : x ∈ b.Dom e → b.Close e ((f.pen t).q i x) → Ray b g (f.pen t) i x
  cross {x t t'} : x ∈ b.Dom e → b.Close e ((f.pen t).q true x) →
    b.Close e ((f.pen t').q false x) → Cross g (f.pen t) (f.pen t') x
  chords {x j j' t t'} : x ∈ b.Dom e → srad x ≤ 6 * b.m → IntK j → IntK j' →
    b.Near j 2 ((f.pen t).q true x) → b.Near j' 2 ((f.pen t').q false x) →
    ∃ k, IntK k ∧ j - j' = 1 + k * b.beats
  jacobi (t : Tilt) (i : Bool) {ξ} : ξ ∈ b.Dom e → b.Close e (ξ 0) →
    Jacobi g (f.pen t) i C ξ

  speaks {x} : x ∈ b.Dom e → x ∈ mouth b f → x ∈ zone b f ∧
    ∀ t, b.Near 0 0.02 ((f.pen t).q true x)
  dual : ∃ c, Dual b g f e c

  disc {U r} : σG/2 ≤ r → Round U → U ⊆ b.Dom e → Skin b g f (Mesh.disc r U)
  cord {U r} (l : ℝ) : σG/2 ≤ r → Round U → U ⊆ b.Dom e → Skin b g f (Mesh.cord r l U)
  ice {r d} : σG/2 ≤ r → d ∈ Icc e 1 → Skin b g f (Mesh.wall r (b.Ice d))
  sea {r d} : r ∈ Icc (σG/2) wallFee → d ∈ Icc e 1 → Brine b g f r d

  reel {A : TS K → K} {d} : Prism b A (-1/8) (b.slack ^ 6) → d ∈ Icc e 1 →
    ∀ z ∈ b.Reel d, b.seat z ∈ b.Dom e ∧ Safe b.toTicks z (g (b.seat z)) (gradTS A z)

end Porch

open Porch

/-- Low order controls. -/
class PorchTheory where
  constant : ℕ
  report : ∀ [Zoom] {b : Booth K} {g f e}, Ground b g f e → Daylight b g f e constant
  firm : ∀ [Zoom] {b : Ticks K} {e x m}, Breeze b → e ∈ Icc (-1) 1 → x ∈ b.Dom e →
    NearSch b x m → Firm x m
  safe : ∀ [Zoom] {b : Booth K} {e A z m}, Breeze b.toTicks → e ∈ Icc (-1) 1 →
    Prism b A e (b.slack ^ 5) → z ∈ b.Band e → NearSch b.toTicks (b.seat z) m →
    Safe b.toTicks z m (gradTS A z)

namespace Ground
export PorchTheory (report)
end Ground

namespace Porch.Breeze
export PorchTheory (firm safe)
end Porch.Breeze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
