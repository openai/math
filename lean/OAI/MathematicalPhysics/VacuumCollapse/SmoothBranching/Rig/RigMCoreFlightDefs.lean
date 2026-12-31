module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Basic geometric tests for the optical placement construction

See Mj2, Ml2, Xc4. Rays are tested in Cartesian puncture coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

open Bichar Set
open scoped Matrix Matrix.Norms.Elementwise

inductive Half where
  | past
  | future
deriving Inhabited, DecidableEq

def Half.sign : Half → ℝ
  | .past => -1
  | .future => 1

def Half.op : Half → Half
  | .past => .future
  | .future => .past

@[simp] theorem Half.sign_past : Half.past.sign = -1 := rfl
@[simp] theorem Half.sign_future : Half.future.sign = 1 := rfl
@[simp] theorem Half.sign_op (h : Half) : h.op.sign = - h.sign := by cases h <;> simp [op]

/-- Reference direction in vertex frames. -/
def axis : V 3 := Pi.single 0 1

/-- A point, frame (columns time first), and length scale. -/
@[ext]
structure Vertex where
  x : V 4
  E : Mat 4 4
  L : ℝ
deriving Inhabited

namespace Vertex

variable (v : Vertex)

def z (w : V 4) : V 4 := v.x + v.L • (v.E *ᵥ w)

def scale (r : ℝ) : Vertex := ⟨r • v.x, v.E, r * v.L⟩

/-- Covector in physical coordinates, not divided by length.
For unit spatial `ω` this is null, raising to a past vector;
the opposite vector points along `ω` in the frame. -/
def k (ω : V 3) : V 4 := (v.E⁻¹)ᵀ *ᵥ tx 1 (-ω)

structure Good (g : Met) (v : Vertex) : Prop where
  mem : v.x ∈ Cyl.X
  pos : 0 < v.L
  pull : pull (g v.x) v.E = eta 4
  future : 0 < v.E 0 0

def equiv : Vertex ≃ (V 4 × Mat 4 4 × ℝ) where
  toFun v := (v.x, v.E, v.L)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace Vertex := TopologicalSpace.induced equiv inferInstance

def homeo : Vertex ≃ₜ (V 4 × Mat 4 4 × ℝ) :=
  equiv.toHomeomorphOfIsInducing ⟨rfl⟩

@[fun_prop] theorem continuous_x : Continuous Vertex.x := homeo.continuous.fst
@[fun_prop] theorem continuous_E : Continuous Vertex.E := homeo.continuous.snd.fst
@[fun_prop] theorem continuous_L : Continuous Vertex.L := homeo.continuous.snd.snd
@[fun_prop] theorem continuous_mk : Continuous (fun p : V 4 × Mat 4 4 × ℝ =>
    Vertex.mk p.1 p.2.1 p.2.2) := homeo.symm.continuous

end Vertex

/-! ## Rays -/

namespace Flight

/-- Growth measured in log-scale age. -/
def age (x : V 4) (q : ℝ) : ℝ :=
  Real.log (1 + |q - x 0| / rad x)

/-- Rate for flight costs at a given control index `S`. -/
def rate (S : ℕ) : ℝ := (S : ℝ) ^ (-(1/100 : ℝ))

def cost (B ν : ℝ) (x : V 4) (q : ℝ) : ℝ :=
  B * Real.exp (ν * age x q)

/-- Position at coordinate time `q`. -/
def pos (g : Met) (x : V 4) (p : V 3) (q : ℝ) : V 4 :=
  tx q (ray g (x 0) (sp x, p) q).1

def phaseNorm (x : V 4) (w : Phase) : ℝ :=
  ‖w.1‖ / rad x + ‖w.2‖ * rad x

/-- Radius and differential growth tests. Test with `rad p * rad x = 1`. -/
structure Bounds (B ν : ℝ) (g : Met) (x : V 4) (p : V 3) (q : ℝ) : Prop where
  lower : rad x + |q - x 0| ≤ B * rad (pos g x p q)
  upper : rad (pos g x p q) ≤ B * (rad x + |q - x 0|)
  flow : ∀ w, phaseNorm (pos g x p q) (phaseD (ray g) (x 0) (sp x, p) q w) ≤
    cost B ν x q * phaseNorm x w

/-- Sky-to-position derivative quantitative nondegeneracy. -/
def Lens (B ν : ℝ) (g : Met) (x : V 4) (p : V 3) (q : ℝ) : Prop :=
  ∀ w, p ⬝ᵥ w = 0 → rad x * ‖w‖ * min 1 (age x q) ≤
    cost B ν x q * (‖(phaseD (ray g) (x 0) (sp x, p) q (0,w)).1‖ / rad (pos g x p q))

/-- Closed working region through cap boundary. -/
def work (c : ℝ) : Set (V 4) := {y ∈ Cyl.X | y 0 / rad y ≤ c}

/-- A past or future flight from `x` to the slice at time `q`. -/
def Segment (c : ℝ) (g : Met) (h : Half) (x : V 4) (p : V 3) (q : ℝ) : Prop :=
  0 ≤ h.sign * (q - x 0) ∧ Through g (work c) (x 0) (sp x, p) q

/-- Two specified launches, same half, satisfy local emitter uniqueness.
"Local" concerns the relation between launch **positions**;
the flights themselves can be long. -/
def Unique (c B : ℝ) (g : Met) (h : Half)
    (x : V 4) (p : V 3) (x' : V 4) (p' : V 3) : Prop :=
  ‖x' - x‖ ≤ rad x / B → (x = x' ∨ (Lor.ofSlice g).Chron Cyl.X x x') →
    ∀ q, Segment c g h x p q → Segment c g h x' p' q →
      q ≠ x 0 → q ≠ x' 0 → pos g x p q = pos g x' p' q → x = x' ∧ p = p'

/-- A flight start near a frame launch in sky region `A`. -/
structure Launch (B : ℝ) (v : Vertex) (A : Set (V 3)) (x : V 4) (p : V 3) : Prop where
  unit : rad p * rad x = 1
  near : ‖x - v.x‖ ≤ rad v.x / B
  angle : ∃ ω ∈ A, rad ω = 1 ∧ ‖dir p - dir (sp (v.k ω))‖ ≤ B⁻¹

end Flight

/-- Neighborhood of the central line in I. -/
def cavity (r : ℝ) : Set (V 4) :=
  {x | x 0 < 0 ∧ rad (sp x) < r * |x 0|}

/-- All ray passages within a short time window. -/
def Short (ε r : ℝ) (g : Met) : Prop :=
  ∀ x ∈ cavity r, ∀ p q, Through g Cyl.X (x 0) (sp x, p) q →
    Flight.pos g x p q ∈ cavity r → |q - x 0| ≤ ε * rad x

/-- Timelike field used to set wavelength in the strong array. -/
structure Clock (n p : ℕ) (g : Met) (Y : V 4 → V 4) : Prop where
  cd : ∀ x ∈ Cyl.X, ContDiffAt ℝ n Y x
  time : ∀ x ∈ Cyl.X, (Cone.ofSlice (g x)).time (Y x)
  echo : ∀ x ∈ Cyl.X, Y (Cyl.dy p x) = Cyl.dy p (Y x)
  center : ∀ (t : ℝ), t < 0 →
    let x := tx t 0
    (Cone.ofSlice (g x)).time (tx 1 0) ∧ ∀ v, bil (g x) v v = 0 →
      bil (fderiv ℝ g x (Y x)) v v + 2 * bil (g x) v (fderiv ℝ Y x v) = 0

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
