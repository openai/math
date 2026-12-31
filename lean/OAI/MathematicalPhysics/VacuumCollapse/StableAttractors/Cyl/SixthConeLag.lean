module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics

/-!
# Lagrangian planes of ray variations

Full spatial phase tangent (unnormalized momentum on a time slice).
The planes include the radial scaling direction, and thus have position
rank at most two; "nonfocal" means rank two.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Ray

abbrev Plane := Submodule ℝ (Phase 3)

/-- A Lagrangian in the contact kernel, including the radial line. -/
structure IsLag (z : Phase 3) (L : Plane) : Prop where
  radial : (0, z.2) ∈ L
  contact : ∀ w ∈ L, taut z w = 0
  isotropic : ∀ v ∈ L, ∀ w ∈ L, omega v w = 0
  rank : Module.finrank ℝ L = 3

/-- Only radial vertical vectors. -/
def Nonfocal (z : Phase 3) (L : Plane) : Prop :=
  ∀ w ∈ L, w.1 = 0 → ∃ c : ℝ, w.2 = c • z.2

/-- Position projection has rank at least k. -/
def Projects (k : ℕ) (L : Plane) : Prop :=
  ∃ w : Fin k → Phase 3, (∀ i, w i ∈ L) ∧ LinearIndependent ℝ (fun i => (w i).1)

/-- Plane transported by a ray segment. -/
def prop (g : GField) (a b : ℝ) (z : Phase 3) (L : Plane) : Plane :=
  L.map (fderiv ℝ (flow g 0 a b) z).toLinearMap

/-- Plane transported by a through segment. -/
def relay (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) (L : Plane) : Plane :=
  L.map (fderiv ℝ (through g s u t) z).toLinearMap

/-- Vertical Lagrangian (sky variations with momentum scaling). -/
def vertPlane : Plane :=
  LinearMap.ker (LinearMap.fst ℝ (X 3) (X 3))

/-- Contact kernel. -/
def contactPlane (z : Phase 3) : Plane :=
  (LinearMap.ker ((dotProductBilin ℝ ℝ z.2).comp (LinearMap.fst ℝ (X 3) (X 3)))).copy
    {w | taut z w = 0} rfl

/-- Lagrangian of fast contact variations. -/
def fastPlane (s : Side) (g : GField) (h : Horizon) (t : ℝ) (z : Phase 3) : Plane :=
  fast s g h t z ⊓ contactPlane z

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
