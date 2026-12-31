module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.API

/-!
# Chord calculation for the delay

Fix an apex on the wall. Follow the two-parameter family of rays from this
point to time distance π, working with a smooth development through the
upper side. At zero perturbation all rays again meet at a point.

Take the family of endpoint displacements `u` in the first order at
which we compute. We need its component along the ray, to get the delay.
This file specifies:

* geometric conditions `Profile` on this family,
* a trace differential equation for `u` as a function of direction,
  from vacuum. In second order, with a source from linearized shear.

This is the Riccati (Raychaudhuri) part of the optical calculation, as yet
before computing the data or solving the directional Green problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord

set_option autoImplicit false

@[expose] public section
noncomputable section

open WGeo Set Filter
open scoped Matrix Matrix.Norms.Elementwise Real Topology ContDiff

/-- Height derivative along direction `w`. -/
def mu (q : S3) (w : V 3) : ℝ := reQ (Ray.frame q.1 w)

/-- Profile of an endpoint displacement as a function of direction on the
closed upper hemisphere. We express displacement in the spatial frame
at the *initial* point, in particular reversing the sign convention
relative to using the terminal frame. -/
structure Profile (q : S3) (u : V 3 → V 3) : Prop where
  cd : ∀ w : V 3, w ⬝ᵥ w = 1 → ContDiffAt ℝ 1 u w
  boundary : ∀ w : V 3, w ⬝ᵥ w = 1 → mu q w = 0 → u w = 0
  contact : ∀ w : V 3, w ⬝ᵥ w = 1 → 0 < mu q w →
    ∀ e : V 3, w ⬝ᵥ e = 0 → w ⬝ᵥ fderiv ℝ u w e = 0

/-- Orthonormal screen. -/
structure Pair (w : V 3) (e : Fin 2 → V 3) : Prop where
  perp : ∀ i, w ⬝ᵥ e i = 0
  dot : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0

/-- Trace operator on direction space. -/
def traceOp (q : S3) (u : V 3 → V 3) (w : V 3) (e : Fin 2 → V 3) : ℝ :=
  2 * mu q (u w) - mu q w * ∑ i, e i ⬝ᵥ fderiv ℝ u w (e i)

/-- Empty chord position, `w` unit. -/
def path (q : S3) (w : V 3) (s : ℝ) : S3 :=
  S3.polar s (sph.toSph w) * q

def axes (q : S3) (w : V 3) (s : ℝ) (v : V 3) : V 3 :=
  Ray.coframe (path q w s).1 (Ray.frame q.1 v)

def evaluate (W : WCart.R4 ℝ) (u v y z : V 4) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, u a * v b * y c * z d * W a b c d

/-- Compact linearized Weyl on this moving screen. -/
def tidal (a : GravOsc) (t : ℝ) (q : S3) (w : V 3) (e : Fin 2 → V 3)
    (s : ℝ) : Mat 2 2 :=
  let W := color a (t+s, path q w s)
  let K := vecT 1 w
  let E i := vecT 0 (axes q w s (e i))
  (mu q w * Real.sin s) • Matrix.of (fun i j => evaluate W (E i) K (E j) K)

/-- Trace source value `b` by integrated shear. -/
def Source (a : GravOsc) (t : ℝ) (q : S3) (w : V 3) (e : Fin 2 → V 3) (b : ℝ) : Prop :=
  ∃ (B : ℝ → Mat 2 2) (D : ℝ → ℝ),
    Tendsto B (𝓝[>] 0) (𝓝 0) ∧ Tendsto D (𝓝[>] 0) (𝓝 0) ∧ Tendsto D (𝓝[<] π) (𝓝 (-b)) ∧
    (∀ s ∈ Ioo 0 π, HasDerivAt B
      ((-mu q w * Real.sin s ^ 2) • tidal a t q w e s) s) ∧
    ∀ s ∈ Ioo 0 π, HasDerivAt D (-(B s * B s).trace / (mu q w * Real.sin s ^ 2)) s

/-- Chord with prescribed delay contribution `d` (unit momentum). -/
def Delivers (g h : Rep) (t : ℝ) (p : Ray.Point) (d : ℝ) : Prop :=
  ∃ y, Ray.Chord (doubled g) (doubled h) t p y ∧
    p.2 ⬝ᵥ Ray.coframe p.1.1 y = d

structure Second (a : GravOsc) (g h : Rep) (t : ℝ) (q : S3)
    (u : V 3 → V 3) : Prop extends Profile q u where
  source : ∀ w : V 3, w ⬝ᵥ w = 1 → 0 < mu q w →
    ∀ e, Pair w e → Source a t q w e (traceOp q u w e)
  chord : ∀ w : V 3, w ⬝ᵥ w = 1 → 0 ≤ mu q w →
    Delivers g h t (q, w) (w ⬝ᵥ u w) ∧
    Delivers g h t (rMirror (q, w)) (w ⬝ᵥ u w)

structure First (q : S3) (u : V 3 → V 3) : Prop extends Profile q u where
  homogeneous : ∀ w : V 3, w ⬝ᵥ w = 1 → 0 < mu q w →
    ∀ e, Pair w e → traceOp q u w e = 0

/-- Chord calculation. -/
class Theory : Prop where
  coeff {g : Rep} (h : Normal g) : Ray.Coeff (doubled g)
  profiles {a : GravOsc} {g h : Rep} (hI : Input a g h) (t : ℝ) {q : S3} (hq : S3.z q = 0) :
    ∃ u, First q u ∧
      ((∀ w : V 3, w ⬝ᵥ w = 1 → 0 ≤ mu q w → u w = 0) →
        ∃ v, Second a g h t q v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord
