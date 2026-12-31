module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Quay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho

/-!
# From PP equations to moving planes

Interface for a geometric part of the glider construction.

* Input the stationary metric (not yet imposing vacuum), family of
  orbits with Gaussian extension (equations in PP coordinates),
  and chart data.
* Get the regularity and glider properties of a spine. If there's
  vacuum on the quiet band and we have a shadowing plane model,
  get also the moving-chart and plane guarantees.
* For marked annuli we include the passage from a meridian bending
  test to the convexity for rays.
* For tuning, package some local consequences in a convenient
  coordinate system (`Shell`).

Everything here within a zoom. See `Spine.Regular`, `Spine.Flown`,
`Ann.Regular` for what we want, `Roll` and `Quay.Housing` for input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart
open scoped Matrix

def Roll.zp [Zoom] (r : Roll K) (p s : K) : KV 2 :=
  difZ (r.z · 0 s) p 1

def Roll.zs [Zoom] (r : Roll K) (p s : K) : KV 2 :=
  difZ (r.z p 0) s 1

def detPair [Zoom] (v w : KV 2) : K :=
  v 0 * w 1 - v 1 * w 0

def Roll.poseDet [Zoom] (r : Roll K) (p s : K) : K :=
  detPair (r.zp p s) (r.zs p s)

/-- Test of loop bending. We will require it's near a times
the pose determinant. -/
def Roll.bend [Zoom] (r : Roll K) (p s : K) : K :=
  detPair (difZ (r.zs p) s 1) (r.zs p s)

namespace Wing

open Quay

section
variable [Zoom]
variable {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def LowThree (U : Set A) (f : A → B) : Prop :=
  ∀ x ∈ U, ∀ j : ℕ, j ≤ 3 →
    ∀ v : Fin j → A, Limited (size v) → Limited (size (iterZ j f x v))

end

namespace Plain

/-- Ambient belt metric is approximately conformally constant to
first derivative, and is close to Minkowski. -/
structure Gentle [Zoom] (U : Set (KV 2)) (e : Sheet K) (a : K) : Prop where
  close {z} : z ∈ U → size (e z - keta 4) ≤ 1 / 10^8
  first {z} : z ∈ U → ∀ i, ∃ f : K,
    size (difZ e z (Pi.single i 1) - f • e z) ≤ a / 10^12

end Plain

variable [Request] [Design] [Block] [Ridge] [Loop]

section
variable [Zoom] (u : Pin) (a : Belt) (b : Spine K) (r : Roll K)

def patch (U : Set (KV 2)) : Set (KV 4) :=
  {x | ∃ z ∈ U, ∃ t y, a.send t y z = x}

/-- Metric on the chosen region U. -/
structure Retreat (U : Set (KV 2)) (w : ℝ) : Prop where
  box : U ⊆ a.box
  margin {z} : z ∈ U → disc 0 z ⊆ U
  symmetries : Symmetries b.gCart (patch a U)
  rate : Rate w (patch a U) b.gCart
  gentle : Plain.Gentle U (a.met b.gCart) b.a
  pp : Rate w U (b.boost.pp a b.gCart)
  pp_low : LowThree U (b.boost.pp a b.gCart)
  det {z} : z ∈ U → (b.boost.pp a b.gCart z).det < -(1/2)

/-- Coupling a spine to the orbit data. -/
structure Couple : Prop where
  k {p} (s) : u.Room p 0 →
    b.k p s = stack2 (b.boost.axes *ᵥ top2 (r.vel p s)) (vec2 0 1)
  drift {p} : u.Room p 0 → vec2 (b.τ p) (b.dz p) = b.boost.axes *ᵥ r.mean p
  ℓ {p} : u.Room p 0 → b.ℓ p = r.ℓ p
  plane {p} : u.Room p 0 → b.plane p = r.plane p
  phi {p} : u.Room p 0 → b.Φ p = r.Φ p
  omega {p} : u.Room p 0 → b.Ω p = r.Ω p

/-- Assorted low-order bounds to round out the hypotheses. -/
structure Steady : Prop where
  low (f) : LowThree u.strip (r.val f)
  ell {p} : u.Range p → 1/2 < r.ℓ p ∧ r.ℓ p < 2
  vel {p} (s) : u.Range p → b.ut / 2 < b.k p s 0 ∧ b.uz / 2 < b.k p s 1
  drift {p} : u.Range p → b.ut / 2 < b.τ p ∧ b.uz / 2 < b.dz p
  pos {p} (s) : u.Range p → 0 < r.A p s ∧ 0 < r.ξ p s ∧ 0 < r.ρ p s

/-- Input conditions (plus some smallness of the scale as
specified in `Theory`). -/
structure Ready (U : Set (KV 2)) (w : ℝ) : Prop where
  retreat : Retreat a b U w
  rig : Rig u a b w
  follows : Follows u a b r w
  couple : Couple u b r
  steady : Steady u b r
  housing : Housing u a b r w
  path {p n} (s) : u.Room p n → r.z p n s ∈ U
  orbit {p} : u.Room p 0 → r.Orbit b.orient (b.boost.pp a b.gCart) p
  normal {p n} : u.Room p n → r.Normal (b.boost.pp a b.gCart) p n
  profile {p} : u.Room p 0 → r.Profile b.orient (b.boost.pp a b.gCart) p

/-- Marking and bend test for concluding annulus regularity. -/
structure Bends (c : Ann K) (w : ℝ) : Prop where
  pdag : |c.pdag - c.p₀| ≤ c.quiet / 8
  door : Pos w c.door
  quiet : c.quiet < c.door
  offR : 10 * c.door < c.offR ∧ c.offR < 1 / 100
  offL : 10 * c.door < c.offL ∧ c.offL < 1 / 100
  test {p s} : c.Near p → c.Pocket s →
    |r.bend p s - c.a * r.poseDet p s| ≤ c.a / 10^6

/-! ## Plane condition separated from shadowing a standard model -/

structure Law (P : J.Plane) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  A_reg : J.Plane.Reg P.A w
  B_reg : J.Plane.Reg P.B w
  C_reg : J.Plane.Reg P.C w
  ρ_reg : J.Plane.Reg P.ρ w
  ξ_reg : J.Plane.Reg P.ξ w
  A_pos (s : K) : 0 < P.A s
  ρ_pos (s : K) : 0 < P.ρ s
  ξ_pos (s : K) : 0 < P.ξ s
  vacuum (s : K) :
    P.C s = -(difZ (fun t => difZ P.A t 1) s 1) / P.A s + P.B s ^ 2 / (2 * P.A s ^ 2)
  width (s : K) :
    difZ (fun t => difZ P.ρ t 1) s 1 + P.k s * P.ρ s = 1 / P.ρ s ^ 3
  center (s : K) :
    difZ (fun t => difZ P.ξ t 1) s 1 + P.k s * P.ξ s = P.f s

/-! ## Shell

Coordinates as in the spine, but with the fiber variables
normalized as in the unboosted unit coordinates of the belt.
-/

namespace Shell

def dz (p s : K) : KMat 2 2 :=
  (Matrix.of (vec2 (r.zp p s) (r.zs p s)))ᵀ

def metric (q : KV 4) : KMat 4 4 :=
  let J := diag2 1 (dz r (q 2) (q 3))
  Jᵀ * a.met b.gCart (r.z (q 2) 0 (q 3)) * J

def k (q : KV 4) : KV 4 :=
  stack2 (b.boost.fiber a *ᵥ top2 (r.vel (q 2) (q 3))) (vec2 0 1)

def y (p : K) : KV 4 :=
  b.boost.basis a *ᵥ r.Y b.orient p

open Ell.Orbit

def curvature (g : MetricK) (q v w : KV 4) : K :=
  ∑ i, ∑ j, EE.Spot.christ g q 2 i j * v i * w j

structure Card (q : KV 4) : Prop where
  placed : Placed (metric a b r) q
  vacuum : EE.Spot.ricci (metric a b r) q = 0
  circular : Circular (metric a b r) q
  kk : pair (metric a b r q) (k a b r q) (k a b r q) = 0
  ky : pair (metric a b r q) (k a b r q) (y a b r (q 2)) = 0
  yy : pair (metric a b r q) (y a b r (q 2)) (y a b r (q 2)) = r.A (q 2) (q 3) ^ 2
  bend_k : curvature (metric a b r) q (k a b r q) (k a b r q) = 0
  bend_y :
    2 * lapse (metric a b r q) *
        curvature (metric a b r) q (k a b r q) (y a b r (q 2)) =
      r.B (q 2) (q 3)

structure Holds : Prop where
  card {q} : q ∈ b.band → Card a b r q
  regular : ∃ w, Glide.Adapted w b.band (metric a b r)
  periodic {q} : q ∈ b.band →
    metric a b r (q + Pi.single 3 (2*K.pi)) = metric a b r q

end Shell

/-! ## Conclusions -/

def cost (w : ℝ) : ℝ := 10^17 * w

structure Results (w : ℝ) : Prop where
  regular : b.Regular (cost w)
  boosted : b.Boosted (cost w)
  pockets {c : Ann K} :
    c.toSpine = b → Bends r c w →
    c.Regular (cost w) ∧ c.Wider a.mag
  plane {lam} : b.Vacuum lam →
    ∀ p, b.Quiet p → Law (b.plane p) (cost w)
  flown {lam} : b.Vacuum lam →
    (∀ p, b.Quiet p → (b.plane p).Valid (cost w)) →
    b.Flown (cost w)
  shell :
    (∀ X ∈ b.tube, EE.Spot.ricci b.gCart X = 0 ∧ Ell.Orbit.Z b.gCart X = 0) →
    Shell.Holds a b r
  momentum {q} : q ∈ b.band →
    (a.frame (q 0) (q 1) (r.z (q 2) 0 (q 3)) * b.boost.basis a)ᵀ *ᵥ
        (b.gCart (b.chart q) *ᵥ (jac b.chart q *ᵥ b.vel q)) =
      b.len • r.mom (q 2) (q 3)

end

class Theory where
  δ : ℝ
  pos : 0 < δ
  solve [Zoom] {u a b r U w} :
    Ready u a b r U w → a.mag.pow 1 < K.real δ →
    Results a b r w

end Wing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
