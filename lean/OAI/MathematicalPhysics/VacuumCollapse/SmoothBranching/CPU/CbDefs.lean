module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Formal field calculus

Core definitions used in CPU modules. See Cb, Vc in the manuscript.

In the ultrapower picture, we can avoid quotient spaces. We do all operations
on actual families ("internal representatives"). The estimates and theorems
concern tests on such representatives. For scalar outputs such tests often just
mean magnitude modulo subpower losses. Agreement to all orders is how we state
solver theorems. Causality and analytic dependence are replaced by tests of weak
smoothness along paths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param
open scoped ContDiff Topology

/-! ### Fields locally at a scale -/

/-- Limited relative to the year level. -/
abbrev Lim (t : Hy ℝ) := t ≲[Budget.level YY] 1

section Local
variable [Scale] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Microscopically near at exponent p. When p is positive, the second conjunct
implies the first (assuming the usual standardness and valid scale). At zero this
reduces to being microscopically near at the year level. -/
def Mic (p : Hy ℝ) (x y : Hy E) :=
  ‖y - x‖ ≺[Budget.level YY] 1 ∧ ‖y - x‖ ≲[sub] hh ^ p

/-- Reachable zone of a clock center. Transitive. Its progression to later
times must be little-o of a main loop, but it can look far into the past. -/
def Zone (c t : Hy ℝ) :=
  (max (c - t) 0 ≺[Budget.level YY] L ^ 4) ∧ (max (t - c) 0 ≺[Budget.level YY] L)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A jet bound through order k, at exponent p and cost a. -/
def Jet (k : Hy ℕ) (p a : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  Ev (ContDiffAt ℝ k f x) ∧
    ∀ j : Hy ℕ, Ev (j ≤ k) →
      ‖iteratedFDeriv ℝ j f x‖ ≲[sub] hh ^ (a - j * p)

/-- Jet bounds at every standard order (relative to year level). -/
def Typed (p a : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  ∀ k : Hy ℕ, Std YY k → Jet k p a f x

end Local

/-! ### Regular curves -/

/-- Forward finite difference. -/
def fd {X E : Type} [AddCommMonoid X] [AddCommGroup E]
    (n : ℕ) (f : X → E) (x s : X) : E :=
  (fwdDiff s)^[n] f x

section Curve
variable [Scale] {F : Type} [NormedAddCommGroup F]

/-- A discrete smoothness estimate on the curve, at cost a.
Only testing small step sizes (positive exponent) simplifies some proofs;
testing all centers and orders, one step size per test, makes possible both
interpolation and composition with linear operations. -/
def RegularAt (a : Hy ℝ) (z : Hy (ℝ → F)) :=
  ∀ t : Hy ℝ, Lim t → ∀ n : Hy ℕ, Std YY n →
  ∀ d : Hy ℝ, Std YY d → Ev (0 < d) →
  ∀ s : Hy ℝ, s ≲[sub] hh ^ d → ‖fd n z t s‖ ≲[sub] hh ^ (a + n * d)

/-- Weak smoothness of a curve. Importantly, there is one qualitative
property, independent of amplitudes. The bounds can be sharpened if values
are smaller. -/
def Regular (z : Hy (ℝ → F)) :=
  ∃ a : Hy ℝ, Std YY a ∧ RegularAt a z

end Curve

/-! ### Chamber -/

/-- Radius used during formal calculations. -/
def Rcpu : ℝ := 0.1326

/-- Spatial radius strictly inside. -/
def Inner (x : Hy (V 4)) :=
  ∃ r : Hy ℝ, Std YY r ∧ Ev (r < Rcpu ∧ rad (sp x) ≤ r)

def InCh [Clock] [Scale] (x : Hy (V 4)) :=
  Alive (x 0) ∧ Inner x

section Chamber
variable [Clock] {F : Type} [NormedAddCommGroup F]

/-- A field has exponent p and cost a in the chamber. Outside the chamber
we require only smoothness; this fixes convenient representatives. -/
def Ch [NormedSpace ℝ F] (p a : Hy ℝ) (f : Hy (V 4 → F)) :=
  Ev (ContDiff ℝ ∞ f) ∧
  Scaled (∀ x : Hy (V 4), InCh x → Typed p a f x)

/-- A path of fields passes regularity tests in the zone. -/
def ChPath [Scale] (c : Hy ℝ) (z : Hy (ℝ → V 4 → F)) :=
  ∀ x : Hy (V 4), InCh x → Zone c (x 0) → Regular (fun t ↦ z t x)

end Chamber

/-! ### Smoothing and low pass -/

/-- Extend smoothly from the region of local smoothness, allowing
a microscopic boundary loss. -/
def full [Clock] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Hy ((V 4 → F) → V 4 → F) :=
  fun f ↦ Classical.epsilon fun g ↦ ContDiff ℝ ∞ g ∧ ∀ x,
    (∀ y ∈ Metric.ball x (hc (x 0) ^ giant (YY + 1)), ContDiffAt ℝ ∞ f y) → g x = f x

open MeasureTheory

/-- Kernel specification up to finitely many moments. -/
def IsLowKernel (m : ℕ) (φ : V 4 → ℝ) :=
  ContDiff ℝ ∞ φ ∧
  (∀ x, φ x ≠ 0 → ‖x‖ ≤ 3 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2) ∧
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (n : ℕ), n ≤ m → ∀ f : V 4 → F, Continuous f →
    (∀ (r : ℝ) x, f (r • x) = r ^ n • f x) → (∫ x, φ x • f x) = f 0

def lowKernel : Hy (V 4 → ℝ) :=
  Classical.epsilon (IsLowKernel (giant (YY + 1)))

/-- Dilation convention for kernels. -/
def dilate (φ : V 4 → ℝ) (r : ℝ) (x : V 4) : ℝ :=
  (r ^ 4)⁻¹ * φ (r⁻¹ • x)

/-- Scale used by the low pass, capped to strictly localize its kernel. -/
def lowScale [Clock] : Hy (ℝ → ℝ → ℝ) :=
  fun p t ↦ min (hc t ^ p) (giant (YY + 1) : ℝ)⁻¹

/-- Causal spacetime low pass (Cb3.1). It is used for representatives in a
chamber with locally continuous input. The final smooth extension can
improve handling of an open disk, and we won't need a global support rule. -/
def low [Clock] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Hy (ℝ → (V 4 → F) → V 4 → F) :=
  fun p f ↦ full (fun x ↦ ∫ y, dilate lowKernel (lowScale p (y 0)) (x - y) • f y)

attribute [irreducible] full lowKernel low

/-! ### Local frequencies -/

section Frequency
variable [Scale] {n : ℕ}

/-- Bounded smooth mask on a microscopic window. -/
def WFMask (p : Hy ℝ) (x : Hy (V n)) (χ : Hy (V n → ℂ)) :=
  (∀ y : Hy (V n), Typed p 0 χ y) ∧
  (∀ y : Hy (V n), Ev (χ y ≠ 0) → Mic p x y)

/-- Possibly extended integral against a mask-modulated plane wave. -/
def probe (χ : V n → ℂ) (k : V n) : (V n → ℂ) →ₗ[ℂ] ℂ :=
  Micro.hintegral volume ∘ₗ Micro.diagOp (fun x ↦ Micro.cis (-(k ⬝ᵥ x))) ∘ₗ Micro.diagOp χ

omit [Scale] in
lemma probe_def (χ : V n → ℂ) (k : V n) (f : V n → ℂ) :
    probe χ k f =
      Micro.hintegral volume (fun x ↦ Micro.cis (-(k ⬝ᵥ x)) * (χ x * f x)) :=
  rfl

attribute [irreducible] probe

variable {E : Type} [NormedAddCommGroup E]

/-- A scalar test finds frequency k at cost no worse than a. Transform without
volume normalization. -/
def FoundK (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
    (p : Hy ℝ) (f : Hy (V n → E)) (x k : Hy (V n)) (a : Hy ℝ) :=
  ∃ m : Hy (E →L[𝕜] ℂ), ‖m‖ ≲[sub] 1 ∧
    ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧
      hh ^ a ≲[sub] ‖probe χ k (fun y ↦ m (f y))‖

abbrev Found [NormedSpace ℂ E]
    (p : Hy ℝ) (f : Hy (V n → E)) (x k : Hy (V n)) (a : Hy ℝ) :=
  FoundK ℂ p f x k a

/-- Real-vector version. Symmetric under frequency sign reversal, even if
the space also has a complex structure. -/
abbrev FoundR [NormedSpace ℝ E]
    (p : Hy ℝ) (f : Hy (V n → E)) (x k : Hy (V n)) (a : Hy ℝ) :=
  FoundK ℝ p f x k a

end Frequency

/-! ### Sound ball systems

This structure is the unnamed ambient hypothesis of our Schwarz and
solver theorems. The key pair are stretch and tighten. Together they allow
travel between

* global ball statements at an extra cost d,
* regular-path statements testing finite differences at steps of size
  the local clock scale to the power d.

Regular paths, here, means the property P. Stretchability spells out the
path, which also makes it easy to enhance the ball system.
-/

/-- Linear path with a spike replacing one sample. -/
def spike {E : Type} [SMul ℝ E] (v x : E) (s t : ℝ) : E :=
  if t = s then x else t • v

structure Sound [Clock] {E : Type} [AddCommGroup E] [Module ℝ E]
    (B : Hy ℝ → Hy E → Prop)
    (P : [Scale] → Hy ℝ → Hy (ℝ → E) → Prop) : Prop where
  local_b : Local₂ YY B
  local_p [Scale] : Local₂ YY P
  zero {a : Hy ℝ} : Std YY a → B a 0
  add {a : Hy ℝ} {x y : Hy E} : Std YY a → B a x → B a y → B a (x + y)
  smul {a t : Hy ℝ} {x : Hy E} : Std YY a → Lim t → B a x → B a (t • x)
  mono {a b : Hy ℝ} {x : Hy E} :
    Std YY a → Std YY b → Ev (b ≤ a) → B a x → B b x
  const [Scale] {a c : Hy ℝ} {x : Hy E} :
    Alive c → Std YY a → B a x → P c (fun _ ↦ x)
  path_add [Scale] {c : Hy ℝ} {z w : Hy (ℝ → E)} :
    Alive c → P c z → P c w → P c (fun t ↦ z t + w t)
  path_neg [Scale] {c : Hy ℝ} {z : Hy (ℝ → E)} :
    Alive c → P c z → P c (fun t ↦ -z t)
  closed [Scale] {a c : Hy ℝ} {z : Hy (ℝ → E)} :
    Alive c → Std YY a → (∀ t : Hy ℝ, Lim t → B a (z t)) →
    (∀ d : Hy ℝ, Std YY d → ∃ w : Hy (ℝ → E), P c w ∧
      ∀ t : Hy ℝ, Lim t → B a (w t) ∧ B d (z t - w t)) →
    P c z
  complete {a d : Hy ℝ} : Std YY a → Std YY d → Ev (0 < d) →
    ∃ lim : Hy ((ℕ → E) → E), ∀ x : Hy (ℕ → E),
      (∀ n : Hy ℕ, Std YY n → B (a + n * d) (x (n + 1) - x n)) →
      ∀ n : Hy ℕ, Std YY n → B (a + n * d) (lim x - x n)
  stretch {a d : Hy ℝ} {x : Hy E} :
    Std YY a → Std YY d → Ev (0 < d) → B (a + d) x →
    ∃ v : Hy E, B a v ∧ ∀ [Scale] (c : Hy ℝ), Alive c → P c (spike v x (hc c ^ d))
  tighten {a d : Hy ℝ} {x y : Hy E} :
    Std YY a → Std YY d → Ev (0 < d) → B a x → B a y →
    (∀ [Scale] (c : Hy ℝ), Alive c → ∃ z : Hy (ℝ → E), P c z ∧
      (∀ t : Hy ℝ, Lim t → B a (z t)) ∧ Ev (z 0 = x ∧ z (hc c ^ d) = y)) →
    B (a + d) (y - x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
