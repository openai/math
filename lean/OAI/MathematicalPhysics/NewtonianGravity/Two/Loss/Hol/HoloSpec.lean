module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator

abbrev Plane := ℝ × ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The special affine group inside the ambient matrix algebra. -/
structure Special (g : Mat) : Prop where
  det : g.det = 1
  row : ∀ i, g 2 i = (1 : Mat) 2 i

/-- Its Lie algebra. -/
def lieSpace : Submodule ℝ Mat where
  carrier := {d | d.trace = 0 ∧ ∀ i, d 2 i = 0}
  zero_mem' := ⟨Matrix.trace_zero _ _, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [Matrix.trace_add, ha, hb, zero_add],
      fun i => by rw [Matrix.add_apply, ha', hb', zero_add]⟩
  smul_mem' := by
    rintro r d ⟨h, h'⟩
    exact ⟨by rw [Matrix.trace_smul, h, smul_zero],
      fun i => by rw [Matrix.smul_apply, h', smul_zero]⟩

/-! ## Plane affine transformations -/

/-- Simulation of the affine action as an ordinary linear action
on (spin, center). -/
abbrev Tri := ℝ × Plane

/-- Spin is the last coordinate in the 3×3 matrix convention. -/
def column : Tri ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.2.1, x.2.2, x.1]
  invFun x := (x 2, x 0, x 1)
  left_inv _ := rfl
  right_inv x := funext fun i => by fin_cases i <;> rfl
  map_add' _ _ := funext fun i => by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i => by fin_cases i <;> rfl

/-- Matrix action in that column convention. -/
def act : Mat ≃L[ℝ] (Tri →L[ℝ] Tri) :=
  (Matrix.toLin'.trans (column.symm.conj.trans
    LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

open ContinuousLinearMap

/-- Bookend a varying linear operator between fixed matrices. -/
def bookend {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : C →L[ℝ] D) (R : A →L[ℝ] B) :
    (B →L[ℝ] C) →L[ℝ] (A →L[ℝ] D) :=
  compL ℝ _ _ _ L ∘L (compL ℝ _ _ _).flip R

/-- Tangent action of an affine transformation (top-left block). -/
def lin : Mat →L[ℝ] (Plane →L[ℝ] Plane) :=
  bookend (snd ..) (inr ..) ∘L act.toContinuousLinearMap

/-- Image of the origin under an affine transformation. -/
def shift : Mat →L[ℝ] Plane :=
  snd .. ∘L apply ℝ Tri (1, 0) ∘L act.toContinuousLinearMap

/-! ## Derivative in odd variables -/

/-- Section or port: (center, longitudinal coordinates). -/
abbrev Sect := Plane × Plane

/-- Add spin. -/
abbrev JSect := ℝ × Sect

/-- Inclusion of the collinear locus, with spin and center zero. -/
def onCol : Plane →L[ℝ] JSect :=
  inr .. ∘L inr ..

def projOdd : JSect →L[ℝ] Tri :=
  (fst ..).prod (fst .. ∘L snd ..)

def inclOdd : Tri →L[ℝ] JSect :=
  (fst ..).prod (inl .. ∘L snd ..)

def oddBlock : (JSect →L[ℝ] JSect) →L[ℝ] Mat :=
  act.symm.toContinuousLinearMap ∘L bookend projOdd inclOdd

/-- The block of the derivative at collinearity corresponding to odd
variables (center and spin). -/
def oddD (F : JSect → JSect) (p : Plane) : Mat :=
  oddBlock (fderiv ℝ F (onCol p))

def keepSpin (f : JSect → Sect) : JSect → JSect := fun x => (x.1, f x)

def odd (f : JSect → Sect) (p : Plane) : Mat :=
  oddD (keepSpin f) p

/-! ## Connection -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def dx (f : Plane → F) (z : Plane) : F := (fderiv ℝ f z) (1, 0)
def dy (f : Plane → F) (z : Plane) : F := (fderiv ℝ f z) (0, 1)

end

/-- Input logarithmic derivative. -/
def vel (m : Plane → Mat) (z : Plane) : Mat := (m z)⁻¹ * dx m z

/-! ## Parabolic port -/

/-- Representative of germ data as function of the pair of bindings. Two phases, and affine
transport on odd transverse coordinates (including spin). Only object
of interest when valid locally; we use actual functions rather than germs. -/
abbrev Passage := Plane → Plane × Mat

structure Dock where
  /-- `valid E z`: E is the germ data around z of a regular passage. -/
  valid : Passage → Plane → Prop
  /-- Phase advance of the binary on the excursion. -/
  shear : ℝ → ℝ
  /-- Phase period. -/
  period : ℝ

/-- Composition data through intermediate excursion of binding y. -/
def glue (f g : Passage) (y : Plane → ℝ) : Passage := fun z =>
  let a := f (z.1, y z)
  let b := g (y z, z.2)
  ((a.1.1, b.1.2), b.2 * a.2)

/-- Phase matching for composition. -/
def matchAngle (P : Dock) (f g : Passage) (z : Plane) (y : ℝ) : ℝ :=
  P.shear y + (f (z.1, y)).1.2 - (g (y, z.2)).1.1

structure IsDock (P : Dock) : Prop where
  smooth : ∀ {f z}, P.valid f z → ContDiffAt ℝ ∞ f z
  persists : ∀ {f z}, P.valid f z → ∀ᶠ z' in 𝓝 z, P.valid f z'
  cross : ∀ {f z}, P.valid f z → dx (fun a => (f a).1.2) z ≠ 0
  special : ∀ {f z}, P.valid f z → Special (f z).2
  period_pos : 0 < P.period
  shear_law : ∃ f : ℝ → ℝ,
    (∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f y) ∧ f 0 ≠ 0 ∧
    ∀ y > 0, P.shear y = f y / Real.sqrt y ^ 3
  compose : ∀ {f g : Passage} {z : Plane} {y : Plane → ℝ},
    0 < y z → P.valid f (z.1, y z) → P.valid g (y z, z.2) →
    (∀ᶠ a in 𝓝 z, ContDiffAt ℝ ∞ y a) →
    ∀ n : ℤ, (∀ᶠ a in 𝓝 z, matchAngle P f g a (y a) = n * P.period) →
      P.valid (glue f g y) z

/-- Affine transports on regular parabolic passages (i.e., valid at zero bindings). -/
def Dock.values (P : Dock) : Set Mat :=
  {m | ∃ f, P.valid f 0 ∧ m = (f 0).2}

/-- No proper closed subgroup contains the set. -/
def GenDense (s : Set Mat) : Prop :=
  ∀ H : Set Mat, IsClosed H → s ⊆ H → H ⊆ {g | Special g} → 1 ∈ H →
    (∀ g ∈ H, g⁻¹ ∈ H) → (∀ g ∈ H, ∀ h ∈ H, g * h ∈ H) → {g | Special g} ⊆ H

/-- Version of Proposition G:port needed in later blocks. -/
structure Rich (P : Dock) : Prop where
  generates : GenDense P.values
  mul : ∀ a ∈ closure P.values, ∀ b ∈ closure P.values, a * b ∈ closure P.values
  unbounded : ∀ r : ℝ, ∃ g ∈ P.values, r < ‖lin g‖
  /-- Input logarithmic derivatives there can escape any given proper
  affine hyperplane of the Lie algebra. -/
  moves : ∀ L : Mat →ₗ[ℝ] ℝ, (∃ d ∈ lieSpace, L d ≠ 0) →
    ∀ c : ℝ, ∃ f, P.valid f 0 ∧ L (vel (fun a => (f a).2) 0) ≠ c

/-! ## Hyperbolic chart and curvature tests -/

structure Atlas where
  dom : Set (ℝ × Plane)
  vert : ℝ → Plane → Plane
  tran : ℝ → Plane → Mat

/-- Component in a fixed energy slice. -/
def Atlas.patch (A : Atlas) (h : ℝ) (p : Plane) : Set Plane :=
  connectedComponentIn {q | (h, q) ∈ A.dom} p

/-- Change of frame (by conjugation) for a length dilation. -/
def stretch (ρ : ℝ) : Mat :=
  Matrix.diagonal ![(Real.sqrt ρ)⁻¹, 1, 1]

structure IsAtlas (A : Atlas) : Prop where
  isOpen : IsOpen A.dom
  vert : AnalyticOnNhd ℝ (Function.uncurry A.vert) A.dom
  tran : AnalyticOnNhd ℝ (Function.uncurry A.tran) A.dom
  special : ∀ {h p}, (h, p) ∈ A.dom → Special (A.tran h p)
  scale : ∀ {h p}, (h, p) ∈ A.dom → ∀ ρ : ℝ, 0 < ρ →
    let h' := h / ρ
    let p' := (Real.sqrt ρ * p.1, p.2)
    (h', p') ∈ A.dom ∧
    A.vert h' p' = Real.sqrt ρ • A.vert h p ∧
    A.tran h' p' = stretch ρ * A.tran h p * (stretch ρ)⁻¹

/-- The germ m at z is an edge of the hyperbolic chart, with v(z)=p.
Local coordinates z are the vertex parameters up to affine normalization. -/
def Represents (A : Atlas) (h : ℝ) (p : Plane) (m : Plane → Mat) (z : Plane) : Prop :=
  (h, p) ∈ A.dom ∧
    ∃ (v : Plane → Plane) (c : ℝ) (b : Plane),
      c ≠ 0 ∧ v z = p ∧ DifferentiableAt ℝ v z ∧
        ∀ᶠ u in 𝓝 z, A.vert h (v u) = c • u + b ∧ m u = A.tran h (v u)

/-- Curvature and its derivatives in the second vertex. -/
def jet (m : Plane → Mat) : ℕ → Plane → Mat
  | 0 => dy (vel m)
  | n + 1 => dy (jet m n)

def LieClosed (D : Submodule ℝ Mat) : Prop :=
  ∀ {a b}, a ∈ D → b ∈ D → a * b - b * a ∈ D

/-- Full Lie span (to be used for `v` valued in `lieSpace`). -/
def Spans (v : ℕ → Mat) : Prop :=
  ∀ D : Submodule ℝ Mat, D ≤ lieSpace → LieClosed D →
    (∀ n, v n ∈ D) → lieSpace ≤ D

/-- Rank witnessed in same variable-energy component as (h₀,p₀). -/
def Witness (A : Atlas) (h₀ : ℝ) (p₀ : Plane) : Prop :=
  ∃ h p m z,
    (h, p) ∈ connectedComponentIn A.dom (h₀, p₀) ∧
    Represents A h p m z ∧
    Spans (fun n => jet m n z)

/-! ## Tangency bridges -/

/-- Invertible changes of Special frames, independently at each vertex.
Orientation chosen as follows: M is in smooth frames, Q in wave frames.
They are related by `M = b Q a`. -/
def GaugeAt (M Q : Plane → Mat) (z : Plane) : Prop :=
  ∃ a b : ℝ → Mat, ContDiffAt ℝ ∞ a z.1 ∧ ContDiffAt ℝ ∞ b z.2 ∧
    ∀ᶠ u in 𝓝 z, Special (a u.1) ∧ Special (b u.2) ∧
      M u = b u.2 * Q u * a u.1

/-- One hyperbolic side of a tangency bridge.
Here `M` uses the smooth frames, `Q` uses the wave frames; the latter
is quasianalytic and represents regular edges in the given patch.
Their relationship is asserted only as s ↓ 0; the changes of frame
need appropriate regularity for fixed s, not jointly with s. -/
def BridgeSide (A : Atlas) (h : ℝ) (p : Plane) (M : ℝ → Plane → Mat) (z : Plane) : Prop :=
  ∃ Q, (∃ m, QA m (Function.uncurry Q) z) ∧
    ∀ᶠ su in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 z,
      GaugeAt (M su.1) (Q su.1) su.2 ∧
      ∃ p' ∈ A.patch h p, Represents A h p' (Q su.1) su.2

/-- Smooth on some neighborhood (not merely smooth at point). -/
def SmoothGerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Plane → E) (z : Plane) : Prop :=
  ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ (Function.uncurry F) p

/-- Movement by hyperbolic segments and over tangencies. -/
inductive Travel (A : Atlas) (h : ℝ) : Plane → Plane → Prop where
  | patch {p q} : q ∈ A.patch h p → Travel A h p q
  | across {M z p q} :
      SmoothGerm M z →
      BridgeSide A h p (fun s => M (-(s ^ 2))) z →
      BridgeSide A h q (fun s => M (s ^ 2)) z →
      Travel A h p q
  | trans {p q r} : Travel A h p q → Travel A h q r → Travel A h p r

/-- Smooth family of passage data. As t ↓ 0, required to be realizable,
using actual bindings equal to t^l times the parameters. -/
def Scaled (P : Dock) (l : ℕ) (F : ℝ → Passage) (z : Plane) : Prop :=
  SmoothGerm F z ∧ ∀ᶠ tu in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 z,
    P.valid (fun x => F tu.1 ((tu.1 ^ l)⁻¹ • x)) ((tu.1 ^ l) • tu.2)

/-- Last tangency exits into the returning regime; additional edges
to and from zero to cap off an excursion construction. -/
def PathToDock (A : Atlas) (h : ℝ) (p₀ : Plane) (P : Dock) : Prop :=
  ∃ p z l F L R,
    Travel A h p₀ p ∧ 0 < z.1 ∧ 0 < z.2 ∧ Odd l ∧
    BridgeSide A h p (fun s u => (F (-(s ^ 2)) u).2) z ∧
    Scaled P l F z ∧ Scaled P l L (0, 1) ∧ Scaled P l R (1, 0)

def Spec : Prop :=
  ∀ {A P h p}, IsAtlas A → IsDock P → h < 0 → Witness A h p →
    PathToDock A h p P → Rich P

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
