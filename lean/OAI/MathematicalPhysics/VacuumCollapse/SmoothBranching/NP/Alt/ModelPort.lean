module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.IntegralAPI

/-!
# Spatial-end model: interfaces to news evolution

* `Latitude` controls frame changes at scri in the spatial end.
* `Tint` specifies aspect limits contributing to a slot palette.
* `Seal` is the solution, keeping its marking.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open Cartan News Ultra

/-! ## Scri asymptotics -/

/-- The y-chart metric and scale. -/
def yMetric (r : Rig) (A : Conn) (y : V 4) : Mat 4 4 :=
  pull (metric (A (r.YZ y))) (jacmat r.YZ y)

def yScale (r : Rig) (I : V 4 → V 6) (y : V 4) : ℝ :=
  I (r.YZ y) 0

structure Division (r : Rig) (A : Conn) (I : V 4 → V 6) (D : V 4 → T4 4) : Prop where
  maxwell : ∀ y ∈ sector r.wall r.cap, MaxwellAt (yMetric r A) D y
  divides : ∀ y ∈ sector r.wall r.cap, Coord.weyl (yMetric r A) y = yScale r I y • D y

/-- Transformed scri slots at a point. -/
structure Match (r : Rig) (k : Reference) (d : ℝ) (y p L N : V 4)
    (E : Fin 3 → V 4) : Prop where
  point : k.z p = r.YZ y
  weight : k.w p = d⁻¹
  time : pd 0 k.z p = d^2 • ((jacmat r.YZ y) *ᵥ L)
  angle (i) : da i k.z p = d • ((jacmat r.YZ y) *ᵥ E i)
  transverse : k.v p = (jacmat r.YZ y) *ᵥ N

/-- Control of slot transforms; in particular exact radiality of the
u-direction in y coordinates. -/
structure Latitude (r : Rig) (k : Reference) (o : Rose) : Prop where
  rig : r.Good
  ref : k.Valid r
  rose : o.Valid
  approx (d : Hy ℝ) (n : Hy (V 3)) : Ev (0 < d) → d ≺ 1 → Ev (n ∈ sky) →
    ∃ (u a : Hy ℝ) (N : Hy (V 4)) (E : Hy (Fin 3 → V 4)),
      Ev (Match r k d (d • o.U n) (tx u n) (a • o.U n) N E) ∧
      (d * u + 1 ≲ d ^ (0.62 : ℝ)) ∧
      (a - 1 ≲ d ^ (0.62 : ℝ)) ∧
      (‖N - o.N n‖ ≲ d ^ (0.62 : ℝ)) ∧
      (‖E - o.e n‖ ≲ d ^ (0.62 : ℝ))

open G in
def stamped (f : News) (d : ℝ) (p : V 4) : Ink :=
  (-(d⁻¹^2 • radA (dataS f) p), -(d⁻¹ • radB (dataS f) p),
   -dataC f p, -mag (dataS f) p, -(d • dataB f p))

structure Tint (f : News) (c : Charge) : Prop where
  decay : G.HasDecay f
  valid : c.Valid
  matches_ink (d u : Hy ℝ) (n : Hy (V 3)) : Ev (0 < d) → d ≺ 1 → Ev (n ∈ sky) →
    (d * u + 1 ≲ d ^ (0.62 : ℝ)) →
    ‖stamped f d (tx u n) - c.palette n‖ ≲ d ^ (0.615 : ℝ)

/-! ## Estimates and traces retained after evolution -/

open G in
structure Seal (r : Rig) (k : Reference) (f : News) (A : Conn) (I : V 4 → V 6) :
    Prop extends CapFields r A I where
  ref : k.Valid r
  decay : HasDecay f
  config : ∀ p ∈ cyl, ConfigAt k.T A k.z k.w k.v (dataS f) p
  mixed : ∀ p ∈ cyl, MixedAt k.T A k.z k.v (dataS f) (dataC f) (dataB f) p

/-- The proximity used to extract a realization result at finite order. -/
structure Almost (f₀ : News) (f : Hy News) : Prop where
  schwartz : Ev (Schwartz f)
  close : ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺ 1 ∧
    ∀ k : ℕ, Ev (Control k 3.9 (f - f₀) δ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
