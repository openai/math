module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRChain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Wave blocks on a fixed spatial domain [V, E2]

Classical and transport hypotheses. The outflow condition is formulated using
a local barrier function. For a ball, take radius (or minus radius in the inflow case).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

structure CylDomain (D : Set (X 3)) : Prop where
  compact : IsCompact D
  lip : LipDomain D
  cube : D ⊆ interior (Torus.cube 3)

/-- Barrier criterion to deduce `Outflow` for extensions. -/
def Boundary.Barrier (bc : Boundary) (p : X 4 → WP) (D : Set (X 3)) (t u : ℝ) : Prop :=
  ∀ x ∈ cyl (frontier D) t u,
    ∃ f : X 4 → ℝ, DifferentiableAt ℝ f x ∧
      (∀ᶠ y in 𝓝[cyl (if bc = .out then D else Dᶜ) t u] x, f y ≤ f x) ∧
      ∀ v, Timelike (p x).metric dtCov v → 0 < fderiv ℝ f x v

variable {ι : Type} [Fintype ι]

/-- Our basic block hypotheses. No seam conditions required; the two ends
are just slices like any others (with ambient regularity across them). -/
structure LinearBlock.CylValid (b : LinearBlock ι) (k : ℕ∞)
    (bc : Boundary) (D : Set (X 3)) (t u : ℝ) : Prop extends b.Valid k (cyl D t u) where
  domain : CylDomain D
  lt : t < u
  barrier : bc.Barrier b.eqn.prin D t u
  internal : bc = .supp → b.Internal (cyl D t u)

/-- The classical wave operator including feedback. -/
def LinearBlock.resid (b : LinearBlock ι) (h : X 4 → ι → ℝ) : X 4 → ι → ℝ :=
  pd 0 (pd 0 h) - b.acc h

/-- Ray segment remains in the closed cylinder. -/
def RayStays (p : X 4 → WP) (D : Set (X 3))
    (t u : ℝ) (e : Bool) (z : Ray.Phase 3) : Prop :=
  z.2 ≠ 0 ∧
    Ode.Flows (fun r => Ray.hamil (ham p e r)) t u z ∧
    ∀ a ∈ Icc t u, (traj p e t a z).1 ∈ D

variable [DecidableEq ι]

/-- Decay of weighted transport on the periodic background, tested on rays staying
many periods in the closed domain. We use this at regularity k ≥ 100. -/
def LinearBlock.CylDecay (b : LinearBlock ι) (k : ℕ∞) (D : Set (X 3)) (t u s : ℝ) : Prop :=
  ∃ L : LinearEq ι, COn k L {x | x.tail ∈ D} ∧
    Function.Periodic L (X.cons (u - t) 0) ∧ EqOn b.eqn L (cyl D t u) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ e z, RayStays L.prin D t (t + n * (u - t)) e z →
      ‖weightedTransport L e s t (t + n * (u - t)) z‖ ≤ ε

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
