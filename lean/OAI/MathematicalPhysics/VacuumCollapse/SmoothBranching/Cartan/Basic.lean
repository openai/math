module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Cartan geometry

This file fixes conventions for the tractor-matrix side.
Applications include CEFE (Zc2) and incoming news.
Tractor slots 0,1 are the top and bottom null slots, then 2–5 middle (Lorentzian).
We call `X` the distinguished null vector (slot 1); not to be confused with
the matter stress notation in Zc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

def X : V 6 := Pi.single 1 1
def Y₀ : V 6 := Pi.single 0 1

def middle (v : V 6) : V 4 := sp (sp v)
def ofMiddle (v : V 4) : V 6 := tx 0 (tx 0 v)

/-- Tractor form, signature (4,2). -/
def tau : Mat 6 6 :=
  Matrix.of (Fin.cons X (Fin.cons Y₀ (fun i => ofMiddle (eta 4 i))))

def pair (v w : V 6) : ℝ := bil tau v w

def skew (a : Mat 6 6) : Prop :=
  aᵀ * tau + tau * a = 0

abbrev Fiber := Fin 4 → Mat 6 6
abbrev Conn := V 4 → Fiber
abbrev Frame := Fin 4 → V 6

/-- The induced tractor-valued frame. -/
def e (a : Fiber) : Frame := fun i => a i *ᵥ X

def coframe (a : Fiber) : Mat 4 4 :=
  Matrix.of (fun i j => middle (e a j) i)

def gram (f : Frame) : Mat 4 4 :=
  Matrix.of (fun i j => pair (f i) (f j))

def metric (a : Fiber) : Mat 4 4 := gram (e a)

/-- Companion null vector, orthogonal to the given frame and pairing to 1 with
`ξ`. Assumes ξ a nonzero multiple of X, frame orthogonal to ξ, gram nonsingular. -/
def dual (ξ : V 6) (f : Frame) : V 6 :=
  let v := (pair Y₀ ξ)⁻¹ • Y₀
  let p := v - ∑ i, ∑ j, ((gram f)⁻¹ i j * pair (f j) v) • f i
  p - (pair p p / 2) • ξ

def Y (a : Fiber) : V 6 := dual X (e a)

variable (A : Conn)

def D (s : V 4 → V 6) (x : V 4) (i : Fin 4) : V 6 :=
  pd i s x + A x i *ᵥ s x

def F (x : V 4) (i j : Fin 4) : Mat 6 6 :=
  pd i A x j - pd j A x i + A x i * A x j - A x j * A x i

def K (x : V 4) (i j : Fin 4) : V 6 := F A x i j *ᵥ X

def L (x : V 4) (j : Fin 4) : V 6 :=
  ∑ i, ∑ k, (metric (A x))⁻¹ i k • (F A x i j *ᵥ e (A x) k)

structure Good (a : Fiber) : Prop where
  sk : ∀ i, skew (a i)
  det : (metric a).det ≠ 0

structure Regular (k : ℕ∞ω) (x : V 4) : Prop where
  cd : ContDiffAt ℝ k A x
  eventually_good : ∀ᶠ y in 𝓝 x, Good (A y)

/-- Normality tests (pointwise). -/
structure Normal (x : V 4) : Prop where
  k : K A x = 0
  l : L A x = 0

/-- Coordinate pullback. -/
def pullback (y : V 4 → V 4) (x : V 4) (i : Fin 4) : Mat 6 6 :=
  ∑ j, jacmat y x j i • A (y x) j

/-- Tractor gauge in the line stabilizer. -/
structure IsGauge (h : Mat 6 6) : Prop where
  iso : hᵀ * tau * h = tau
  line : ∃ r : ℝ, h *ᵥ X = r • X

/-- Scale factor of a gauge: inverse of the line multiplier. -/
def factor (h : Mat 6 6) : ℝ := ((h *ᵥ X) 1)⁻¹

def changeGauge (h : V 4 → Mat 6 6) (x : V 4) (i : Fin 4) : Mat 6 6 :=
  (h x * A x i - pd i h x) * (h x)⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
