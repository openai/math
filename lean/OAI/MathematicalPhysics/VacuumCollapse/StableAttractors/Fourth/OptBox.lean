module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Optical boxes

Basic setup for EOpt.4/5 and EAxial. A `Box` is the data of a local optical
chart and null frame. `Box.Valid` says all fields are smooth in the open
patch and imposes the exact algebraic and differential conditions.
This interface suffices, for example, for defining the coefficient
grammar of axial reduction. Later we add quantitative estimates for
special boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

/-- An open patch in optical coordinates `x=(U,t,Y₁,Y₂)`. Maps to cylinder
coordinates by `y`. The *cylinder* metric g and regular auxiliary inputs a are
in cylinder coordinates, as is the inverse chart `inv`. The fields
`σ`, `depth`, `fr` are in optical coordinates.
Box metric is cylinder metric divided by depth. Physical metric is cylinder
metric times σ² up to constant scaling. Frame `fr`, ordered D,L,E₁,E₂,
lists vectors (in optical coords) normalized w.r.t. the box metric. -/
structure Box where
  dom : Set (X 4)
  y : X 4 → X 4
  inv : X 4 → X 4
  g : TenF
  a : X 4 → Aux ℝ
  σ : X 4 → ℝ
  depth : X 4 → ℝ
  fr : Fin 4 → X 4 → X 4
  deriving Inhabited

namespace Box

variable (B : Box)

/-- Generator, normalized D t = 1. -/
abbrev D := B.fr 0

/-- Other null. -/
abbrev L := B.fr 1

/-- Screen vectors. -/
abbrev E (i : Fin 2) := B.fr (i.natAdd 2)

/-- Cylinder-coordinate image. -/
def patch : Set (X 4) := B.y '' B.dom

/-- Coordinate Jacobian. -/
def J := jac B.y

/-- Rows: vectors in optical coordinates. -/
def frame (x : X 4) : Mat 4 := fun i => B.fr i x

/-- Box metric in optical coords. -/
def metric (x : X 4) : Mat 4 :=
  (B.depth x)⁻¹ • (tensor B.g (B.y x)).pull (B.J x)

/-- Target frame metric. -/
def η : Mat 4 :=
  fun i j => if i = 0 then (if j = 1 then -1 else 0)
    else if i = 1 then (if j = 0 then -1 else 0)
    else if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cylinder component derivative of a function expressed in optical coordinates. -/
def reg (i : Fin 4) (f : X 4 → V) (x : X 4) : V :=
  ∑ j, (B.J x).inv j i • pd j f x

/-- Frame derivative. -/
def der (i : Fin 4) (f : X 4 → V) (x : X 4) : V :=
  ∑ j, B.fr i x j • pd j f x

/-- Qualitative assumptions. In particular `U` is optical:
the frame identities make `D` future null and
`grad_box U = −(L U) D` with `L U > 0`. -/
structure Valid : Prop where
  open_dom : IsOpen B.dom
  smooth_y : COn ⊤ B.y B.dom
  smooth_σ : COn ⊤ B.σ B.dom
  smooth_depth : COn ⊤ B.depth B.dom
  smooth_fr : ∀ i, COn ⊤ (B.fr i) B.dom
  σ_pos : ∀ x ∈ B.dom, 0 < B.σ x
  depth_pos : ∀ x ∈ B.dom, 0 < B.depth x
  inv_y : Set.LeftInvOn B.inv B.y B.dom
  det_J : ∀ x ∈ B.dom, (B.J x).det ≠ 0

  open_patch : IsOpen B.patch
  smooth_inv : COn ⊤ B.inv B.patch
  smooth_g : COn ⊤ B.g B.patch
  smooth_a : COn ⊤ B.a B.patch
  det_g : ∀ p ∈ B.patch, (tensor B.g p).det ≠ 0
  temporal : ∀ p ∈ B.patch, (tensor B.g p).inv 0 0 < 0
  scale : ∀ i x, x ∈ B.dom →
    B.reg i B.σ x = B.σ x * B.a (B.y x) (.z i)

  norm_fr : ∀ i j x, x ∈ B.dom → (B.metric x).bil (B.fr i x) (B.fr j x) = η i j
  det_fr : ∀ x ∈ B.dom, (B.frame x).det ≠ 0
  D_U : ∀ x ∈ B.dom, B.D x 0 = 0
  D_t : ∀ x ∈ B.dom, B.D x 1 = 1
  E_U : ∀ i x, x ∈ B.dom → B.E i x 0 = 0
  E_t : ∀ i x, x ∈ B.dom → B.E i x 1 = 0
  L_U : ∀ x ∈ B.dom, 0 < B.L x 0
  future : ∀ x ∈ B.dom, 0 < (B.J x).mv (B.D x) 0

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
