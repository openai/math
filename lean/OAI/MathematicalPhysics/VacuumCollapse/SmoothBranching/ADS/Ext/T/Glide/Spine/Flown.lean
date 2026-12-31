module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane

/-!
# Moving charts and planes of the gliders

Interface at the junction end of the geometry. The chart at pitch p
has coordinates `y=(Y,U,n,s)`: unscaled moving frame in `J.Plane`.
This is before the Penrose dilation. In this chart we consider

* metric, normalized in glider units: `gMoving`;
* glider velocity: `vMoving` (we pull back the **field**, hence
  also sample gliders neighboring the one of pitch p);
* their leading jets under that dilation, entering the plane model.

The metric is in Gaussian gauge here, n the normal variable, `n=0`
the family of fiber translates of the base glider. The pitch varies
to first order as `−n/ξ`.

For regularity we use `b.Regular w` as well as the predicate `b.Flown w`
defined here. For the plane data in the junction calculation we use a
pitch in the quiet band; the construction will have vacuum there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]
variable (b : Spine K)

def plane (p : K) : J.Plane :=
  ⟨b.A p, b.B p, b.C p, b.ρ p, b.ξ p⟩

def flight (p : K) : J.Drift :=
  ⟨b.ct p, b.cz p, b.cu p, b.τ p, b.dz p⟩

def frame (p α : K) : J.Frame :=
  ⟨b.plane p, b.flight p, α⟩

/-- From moving to chart coordinates `(t,z,p',s')`. -/
def moveChart (p : K) (y : KV 4) : KV 4 := b.gauss p (b.moving p y)

/-- Velocity expressed in moving chart coordinates. -/
def vMoving (p : K) (y : KV 4) : KV 4 :=
  (jac (b.moveChart p) y)⁻¹ *ᵥ b.vel (b.moveChart p y)

/-- Metric along a moving chart, with the components relevant
to the Penrose dilation. -/
structure Axis (p : K) (y : KV 4) : Prop where
  yy : b.gMoving p y 0 0 = b.A p (y 3) ^ 2
  ys : b.gMoving p y 0 3 = 0
  us : b.gMoving p y 1 3 = 1
  ss : b.gMoving p y 3 3 = 0
  dn_ys : difZ (fun x => b.gMoving p x 0 3) y (Pi.single 2 1) = b.B p (y 3)
  dn_ss : difZ (fun x => b.gMoving p x 3 3) y (Pi.single 2 1) = 0
  d2_ss : difZ (fun x => difZ (fun z => b.gMoving p z 3 3) x (Pi.single 2 1))
    y (Pi.single 2 1) = 2 * b.C p (y 3)

/-- Corresponding velocity jet. In particular the Y component to first
order is `(n / ξ) W'`, and the U component to second order is
`−(n / ξ)² (ξ'ξ + W)' / 2`. -/
structure Along (p : K) (y : KV 4) : Prop where
  vel : b.vMoving p y = Pi.single 3 1
  dn_y : difZ (fun x => b.vMoving p x 0) y (Pi.single 2 1) =
    difZ (b.plane p).W (y 3) 1 / b.ξ p (y 3)
  dn_n : difZ (fun x => b.vMoving p x 2) y (Pi.single 2 1) =
    difZ (b.ξ p) (y 3) 1 / b.ξ p (y 3)
  dn_u : difZ (fun x => b.vMoving p x 1) y (Pi.single 2 1) = 0
  d2_u : difZ (fun x => difZ (fun z => b.vMoving p z 1) x (Pi.single 2 1)) y (Pi.single 2 1) =
    -difZ (fun s => difZ (b.ξ p) s 1 * b.ξ p s + (b.plane p).W s) (y 3) 1 / b.ξ p (y 3)^2

/-- Limited through two derivatives in the chart coordinates. -/
structure MildTwo (f : KV 4 → K) (y : KV 4) : Prop where
  val : Limited (f y)
  first (i) : Limited (difZ f y (Pi.single i 1))
  second (i j) : Limited (difZ (fun x => difZ f x (Pi.single j 1)) y (Pi.single i 1))

/-- Conditions on the moving metric in a strip about `n=0`. -/
structure Mild (p : K) (y : KV 4) : Prop where
  two (i j) : MildTwo (fun z => b.gMoving p z i j) y
  inverse (i j) : Limited ((b.gMoving p y)⁻¹ i j)
  spatial : 1 / 4 < (b.gMoving p y)⁻¹ 3 3
  det : (b.gMoving p y).det < 0

/-- Moving chart and plane information. No second derivative bounds on
the change to Cartesian are needed for the plane model. -/
structure Flown (w : ℝ) : Prop where
  planes {p} : b.Quiet p → (b.plane p).Valid w
  flights {p} : b.Near p → (b.flight p).Valid w
  phi {p} : b.Quiet p → (b.plane p).Φ = b.Φ p
  omega {p} : b.Quiet p → (b.plane p).Ω = b.Ω p
  metric : Rate w b.gdom (Function.uncurry b.gMoving)
  velocity : Rate w b.gdom (Function.uncurry b.vMoving)
  mild {p y} : (p,y) ∈ b.gdom → b.Mild p y
  axis {p} {y : KV 4} : b.Near p → y 2 = 0 → b.Axis p y
  along {p} {y : KV 4} : b.Quiet p → y 2 = 0 → b.Along p y
  -- A few other useful consequences
  symm {p y} : (p,y) ∈ b.gdom → (b.gMoving p y).IsSymm
  row {p y} : (p,y) ∈ b.gdom → b.gMoving p y 2 = Pi.single 2 1
  toric {p y} : (p,y) ∈ b.gdom → ∀ a c, b.gMoving p (slide a c y) = b.gMoving p y
  periodic {p y d} : (p,y) ∈ b.gdom → Turn d →
    b.gMoving p (y + Pi.single 3 d) = b.gMoving p y

variable {b} {w v : ℝ}

theorem Flown.frame (h : b.Flown w) (r : b.Regular w)
    {p α : K} (hp : b.Quiet p) (ha : 0 < α) : (b.frame p α).Valid w :=
  ⟨h.planes hp, h.flights (r.quiet_near hp), ha⟩

private theorem plane_weaken {p : J.Plane} (h : p.Valid w) (e : w ≤ v) : p.Valid v := by
  have m {f} (a : J.Plane.Reg f w) : J.Plane.Reg f v :=
    { a with hol := fun s _ ha hd => a.hol s ha (hd.mono_right (disc_anti e)) }
  exact { h with
    nonneg := h.nonneg.trans e
    A_reg := m h.A_reg
    B_reg := m h.B_reg
    C_reg := m h.C_reg
    ρ_reg := m h.ρ_reg
    ξ_reg := m h.ξ_reg }

private theorem drift_weaken {d : J.Drift} (h : d.Valid w) (e : w ≤ v) : d.Valid v :=
  { h with
    ct_price := h.ct_price.mono (neg_le_neg e)
    cz_price := h.cz_price.mono (neg_le_neg e)
    cu_price := h.cu_price.mono (neg_le_neg e)
    τ_price := h.τ_price.mono (neg_le_neg e)
    dz_price := h.dz_price.mono (neg_le_neg e)
    ct_inv_price := h.ct_inv_price.mono (neg_le_neg e)
    cu_inv_price := h.cu_inv_price.mono (neg_le_neg e)
    τ_inv_price := h.τ_inv_price.mono (neg_le_neg e) }

theorem Flown.mono (h : b.Flown w) (e : w ≤ v) : b.Flown v :=
  { h with
    planes hp := plane_weaken (h.planes hp) e
    flights hp := drift_weaken (h.flights hp) e
    metric := h.metric.mono e
    velocity := h.velocity.mono e }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine
