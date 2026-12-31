module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalTransWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Wavefront from an incoming ray source

[V] I. Auxiliary calculus also used for the short kernel in local
blown-up coordinates. The adjoint of reading at a port solves a
transposed wave equation with an incoming ray distribution as
source (plus smooth terms from transposed memory). Consequently,
apart from an obstruction at the future boundary, all wavefront
points either come from this line source (conormal, or its vertex)
or else propagate from its vertex.

This file has definitions only; see `String` for
theorems (including regularity of line integrals under transversality).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Weak Veil ER Ray Set

/-- A null segment within `D` from here to the receiver's event with initial
covector proportional to the one in question (used with `ξ ≠ 0`). -/
def chord (G : Pt → Mat 4) (D : Set Pt) (q : Port) (x ξ : Pt) : Prop :=
  x 0 < q.time ∧ ∃ z : Phase 3, event (x 0) z = x ∧ Segment G (x 0) q.time z D ∧
    event q.time (flow G 0 (x 0) q.time z) = q.1 ∧ ∃ r : ℝ, ξ = r • Ray.cov (G x) 0 z.2

/-- Vertex, ray conormal, or characteristic propagation. -/
def ChordFront (G : Pt → Mat 4) (D : Set Pt) (q : Port) (x ξ : Pt) : Prop :=
  x = q.1 ∨
  (x 0 < q.time ∧ q.hit G (x 0) = x ∧ ξ ⬝ᵥ q.l G (x 0) = 0) ∨
  chord G D q x ξ

/-- Differential operator on tests. -/
def wave (L : Wave.LinearEq IdS) (φ : TenF) : TenF :=
  fun x => pds [0, 0] φ x - (L x).acc φ x

section

variable {P A κ : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]

/-- Regularize a family of functionals on packed tensors. -/
def packReg (D : Set Pt) (T : A → P → TenF → ℝ) : A → 𝒲 (P × Pt → Ten ℝ) :=
  fun a => fun z => packedMoll D (T a z.1) z.2

/-- A smooth family of incoming ray sources. -/
structure RayLine (I : Set ℝ) (U : Set P) (D : Set Pt)
    (G : P → Pt → Mat 4) (q : P → Port) : Prop where
  p_open : IsOpen U
  x_open : IsOpen D
  t_open : IsOpen I
  time : ∀ x ∈ D, x 0 ∈ I
  metric : COn ⊤ (Function.uncurry G) (U ×ˢ D)
  temporal : ∀ p ∈ U, ∀ x ∈ D, Temporal (G p x)
  port : COn ⊤ q U
  vertex : ∀ p ∈ U, (q p).1 ∈ D ∧ (q p).2 ≠ 0
  ray : ∀ p ∈ U, ∀ t ∈ I, t ≤ (q p).time →
    Segment (G p) (q p).time t (Sky.phase (G p) (q p).1 (ang (q p).2)) D

/-- A transposed wave equation forced by an incoming ray and smooth terms.
`I` allows for working on a slab. -/
structure Strung (I : Set ℝ) (U : Set P) (D : Set Pt)
    (G : P → Pt → Mat 4) (q : P → Port) (T : P → TenF → ℝ)
    (L : P → Wave.LinearEq IdS) (f : P → TenF) : Prop extends RayLine I U D G q where
  coeff : COn ⊤ (Function.uncurry L) (U ×ˢ D)
  prin : ∀ p ∈ U, ∀ x ∈ D, (L p x).p = Wave.wpOf (G p x)
  rest : COn ⊤ (Function.uncurry f) (U ×ˢ D)
  action : ParamAction U D (fun _ : Unit => T)
  eqn : ∀ p ∈ U, ∀ φ, Test D φ →
    T p (wave (L p) φ) =
    (∫ t in I ∩ Iic (q p).time, rate (G p) φ (q p) t) + ∫ x, f p x ⬝ᵥ φ x

end

/-! ## Regular line integrals -/

section

variable {A P Q κ τ : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Axes Q τ]

/-- Limit exists, is smooth and locally bounded (in families) along with the
sequence itself. -/
structure Regular (F : A → 𝒲 (Q → ℝ)) (q : Q) : Prop where
  tendsto (a : A) : Tendsto (Weak.seq (F a q)) atTop (𝓝 (wlim (F a q)))
  limit : UniformAt (fun a => wread (F a)) q
  uniform : UniformAt (fun i : A × ℕ => Weak.seq (F i.1) i.2) q

/-- Suitable line for integration. Allow weight cutoff to clear
transversality obstructions. -/
structure Probe (w : A → 𝒲 (P × Pt → Ten ℝ)) (g : Q → P)
    (x : Q × ℝ → Pt) (h : Q × ℝ → Ten ℝ) (l r : Q → ℝ) (q : Q) : Prop where
  span : l q < r q
  left : ∀ᶠ q' in 𝓝 q, CAt ⊤ l q'
  right : ∀ᶠ q' in 𝓝 q, CAt ⊤ r q'
  param : ∀ᶠ q' in 𝓝 q, CAt ⊤ g q'
  path (t) : t ∈ Icc (l q) (r q) → ∀ᶠ z in 𝓝 (q, t), CAt ⊤ x z
  weight (t) : t ∈ Icc (l q) (r q) → ∀ᶠ z in 𝓝 (q, t), CAt ⊤ h z
  valid (t) : t ∈ Icc (l q) (r q) → PWAt w (g q) (x (q, t))
  transverse (t) : t ∈ Icc (l q) (r q) → (q, t) ∈ tsupport h →
    ∀ ξ, PWF w (g q) (x (q, t)) ξ → t ∈ Ioo (l q) (r q) ∧ ξ ⬝ᵥ deriv (fun u => x (q, u)) t ≠ 0

end

/-! ## Packaging operators -/

/-- Interoperate `Wave` and `Weak`. -/
structure Package (D : Set Pt) (G : Pt → Mat 4) (L : Wave.LinearEq IdS) where
  a : Fin 4 → Fin 4 → Pt → ℝ
  b : Fin 4 → Pt → (Ten ℝ →L[ℝ] Ten ℝ)
  c : Pt → (Ten ℝ →L[ℝ] Ten ℝ)
  a_reg (i j) : COn ⊤ (a i j) D
  b_reg (i) : COn ⊤ (b i) D
  c_reg : COn ⊤ c D
  a_eq (x) : x ∈ D → ∀ i j, a i j x = (G x).inv i j / (G x).inv 0 0
  op (φ x) : CAt 2 φ x → wave L φ x =
    (∑ i, ∑ j, a i j x • pd i (pd j φ) x) + (∑ i, b i x (pd i φ x)) + c x (φ x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel
