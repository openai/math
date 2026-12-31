module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Basic

/-!
# Late cylindrical chart

A deck records the coordinates used to identify the final cylinder in the
auxiliary spacetime. The late region in the scene is exactly its half-open part
(*minus* inner wall); the wall itself may still lie in the ambient manifold. The
wall is a pure outflow boundary for the closed cylinder, so removing it does not
affect cylindrical causality between retained points.

We keep two labelings of Scri: the round Bondi frame used in statements, and labels
transported from the cut at cylinder time zero, used in the optical analysis.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter Topology SmoothBranching.Cau.Plus Kerr Optics

/-- The scene, unresected, as a conformal collar. -/
def Scene.full (S : Scene) : Collar S.N where
  g := S.g
  h := S.h
  Ω := S.Ω
  P := S.A ∩ S.W
  D := S.A

/-- Chart, unit-mass metric, edge depth graph, scale, and Bondi data. -/
structure Deck (S : Scene) where
  c : OpenPartialHomeomorph S.N (V 4)
  m : V 4 → Mat 4 4
  f : V 3 → ℝ
  R : ℝ
  e : ℝ × sph 2 → S.N
  scale : S.N → ℝ
  /-- From Bondi angles to cylinder labels at time zero. -/
  lab : sph 2 ≃ₜ sph 2
  /-- Bondi time to cylinder time, on each generator. -/
  tau : sph 2 → ℝ ≃o ℝ

namespace Deck
variable {S : Scene} (D : Deck S)

abbrev cyl := stage D.m
abbrev cap := D.cyl.cap D.f

/-- Half-open cylinder in coordinates (bottom and Scri included, wall excluded). -/
def half := {z ∈ D.cyl.dom | x z < wallX}

abbrev phys := (unitPhysical D.m).scale (D.R ^ 2)

/-- Cylindrical outgoing coordinate. -/
abbrev pt := Scri.toFace D.m 0

/-- Bondi frame before any deletions. -/
def bondi : Bondi S.N := ⟨D.e, fun _ => ⊤, D.scale⟩

/-- Placement of the cylinder, seam G and cap in the scene. -/
structure Late : Prop where
  target : D.cyl.dom ⊆ D.c.target
  chart : IsChart S.N 41 D.c
  R_pos : 0 < D.R
  metric (z) : z ∈ D.cyl.dom →
    (S.h.inChart D.c).cone =ᶠ[𝓝 z] D.cyl.lor.cone
  omega (z) : z ∈ D.cyl.dom →
    S.Ω ∘ D.c.symm =ᶠ[𝓝 z] fun p => x p / D.R
  ambient : D.cyl.dom ⊆ D.cyl.ambient
  edge : D.cyl.Edge 1 D.f
  late_eq : S.L = D.c.symm '' D.half
  seam_eq : S.G = D.c.symm '' {z ∈ D.half | z 0 = 0}
  cap_eq : S.cap = D.c.symm '' (D.cap ∩ D.half)

/-- Bondi marking. We record agreement with optical labels only for
nonnegative times. The early marking is also produced cylindrically
but uses an auxiliary metric function extending to negative times. -/
structure Marked : Prop where
  frame : D.bondi.Frame S.full
  late_iff (p) : D.e p ∈ S.L ↔ 0 ≤ p.1
  zero (n) : D.tau n 0 = 0
  coord (p : ℝ × sph 2) : 0 ≤ p.1 →
    D.c (D.e p) = D.pt (D.tau p.2 p.1) (D.lab p.2).val
  /-- Final-rest timing and angles. -/
  rest_rate (ε : ℝ) : 0 < ε → ∀ᶠ t in atTop, ∀ n,
    |(D.tau n).symm t / t - D.R| ≤ ε
  rest_angle (ε : ℝ) : 0 < ε → ∀ᶠ t in atTop, ∀ n,
    ‖ang (D.c (D.e ((D.tau n).symm t, n))) - n.val‖ ≤ ε

/-- Deck package with scene shape. -/
structure Ok : Prop extends S.Shape, D.Late, D.Marked where
  early : S.scri ∩ S.E ⊆ S.E0
  faceTarget : {z | x z = 0} ⊆ D.c.target
  face_eq : S.scri = D.c.symm '' {z | x z = 0}
  faceOmega (z : V 4) : x z = 0 →
    S.Ω ∘ D.c.symm =ᶠ[𝓝 z] fun p => x p / D.R
  faceCo (z : V 4) : x z = 0 →
    ∃ M, 0 < M ∧ Even M ∧ Scri.Co 2 M (S.h.inChart D.c).mat z

end Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
