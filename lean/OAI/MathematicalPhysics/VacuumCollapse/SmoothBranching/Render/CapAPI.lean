module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

/-!
# Cap toolkit

The C-method (V.C, Zb) has two mechanisms for imposing support and gauge:
stress correction in the cap with the range condition given by divergence;
and recovering the geometric equations by ruling out solutions to a
homogeneous elliptic gauge equation. Here are contracts for these mechanisms,
including the rough perturbations used in constructions of regular stations.

* `Cap.HighAPI`: high-frequency divergence solver and low-pass operators.
* `Cap.DZAPI`: robust injectivity of `D Z`.

In the high construction we use that the cap occupies a closed convex cone
in our coordinates; kernels propagating support at high frequencies can be
directed into this cone. Thus cap stress can be prescribed **simultaneously**
with metric. This implements a joint-operator version of the reduction:
we need not separately invert the underdetermined divergence exactly with
support before prescribing metric corrections.

In the gauge argument the key estimate uses positivity and ellipticity of
the gauge operator with adapted connection, and (alternatively)
a cap Killing witness or Hamilton damping to rule out the low-frequency obstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- No kernel in the uniformly local class. -/
def Triker (g : Tensor) (b : BlockField) : Prop :=
  ∀ ⦃u : VField⦄, (cdGauge 3).mem u → divert g (gaugeZ b u) = 0 → u = 0

namespace Cap

local notation "T" => V 4
local notation:max "ℋ " s:max => loc (n := 4) (Micro.sob s)

/-! ## High solver -/

/-- A divergence solver up to a smoothing error at the zero connection.
The sup estimate allows low-regularity interpolation in the statistical
construction. Mapping estimates do **not** require support. -/
structure Pipe (α : ℝ) (P : VField →ₗ[ℝ] Tensor) : Prop where
  scroll_eq (j : ℤ) (f : VField) : P (scroll j f) = scroll j (P f)
  cap {f : VField} : IsCd 0 f → Cap α f → Cap α (P f)
  bound (s : ℝ) : ((ℋ s).op (ℋ (s+1))).mem P
  smoothing (s t : ℝ) : ∃ C > 0, ∀ ⦃f : VField⦄, (ℋ 4).mem f → ∀ ⦃r⦄, ℋ s f r →
    ℋ t (divert 0 (P f) - f) (C * r)
  sup : ∃ C > 0, ∀ ⦃δ⦄, 0 < δ → δ ≤ 1 → ∀ ⦃f : VField⦄ ⦃a b⦄,
    cdGauge 0 f a → ℋ 0 f b → cdGauge 0 (P f) (C * (δ * a + (δ ^ 2)⁻¹ * b))

/-! ## Low operators -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cap-preserving family of smoothers at frequency `R`. -/
structure Buffer (α : ℝ) (S : ℝ → (T → E) →ₗ[ℝ] (T → E)) : Prop where
  scroll_eq (R : ℝ) (j : ℤ) (f : T → E) :
    S R (scroll j f) = scroll j (S R f)
  cap {R : ℝ} {f : T → E} : IsCd 0 f → Cap α f → Cap α (S R f)
  bound (s t : ℝ) (hst : s ≤ t) : ∃ C > 0, ∀ R ≥ 1,
    (ℋ s).op (ℋ t) (S R) (C * R ^ (t - s))
  err (s t : ℝ) (hts : t ≤ s) (hst : s ≤ t+1) : ∃ C > 0, ∀ R ≥ 1,
    (ℋ s).op (ℋ t) (fun f => f - S R f) (C * R ^ (t - s))

/-- Analysis and synthesis with finitely many columns per cell. -/
structure Screen (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  m : ℕ
  read : (T → E) →ₗ[ℝ] (ℤ → Fin m → ℝ)
  write : (ℤ → Fin m → ℝ) →ₗ[ℝ] (T → E)

namespace Screen

def filter (d : Screen E) : (T → E) →ₗ[ℝ] (T → E) := d.write ∘ₗ d.read

structure Good (d : Screen E) (α : ℝ) : Prop where
  read_scroll (i : ℤ) (f : T → E) :
    d.read (scroll i f) = fun j => d.read f (j + i)
  write_scroll (i : ℤ) (a) : d.write (fun j => a (j + i)) = scroll i (d.write a)
  read_bound (s : ℝ) : ((ℋ s).op (Gauge.pi (fun _ => Gauge.ofNorm))).mem d.read
  write_bound (k : ℕ) :
    ((Gauge.pi (fun _ => Gauge.ofNorm)).op (cdGauge k)).mem d.write
  write_smooth (a) : IsCd ∞ (d.write a)
  write_cap (a) : Cap α (d.write a)
  write_local : ∃ N : ℤ, ∀ (i : ℤ) (a a'), EqOn a a' (Icc (i-N) (i+N)) →
    EqOn (d.write a) (d.write a') (band (shift i) (shift (i+1)))
  read_local (f) (j : ℤ) : spot j f = 0 → d.read f j = 0

end Screen

/-- The finite-column approximation is uniform in each requested Sobolev
order and approximates the identity to any accuracy, in operator norm with
loss of one derivative, on the space with cap support. For the version with
no support restriction take `α = -1`. -/
class HighAPI : Prop where
  pipe {α : ℝ} (hα : α ∈ Ioo 0 1) : ∃ P, Pipe α P
  buffer (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} (hα : α ∈ Ioo 0 1) : ∃ S, Buffer (E := E) α S
  screen (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} (hα : α = -1 ∨ α ∈ Ioo 0 1) (levels : Finset ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ d : Screen E, d.Good α ∧
      ∀ s ∈ levels, ∀ ⦃f : T → E⦄ ⦃r⦄, Cap α f → ℋ s f r →
        ℋ s (d.filter f) (C * r) ∧ ℋ (s-1) (f - d.filter f) (ε * r)

/-! ## Gauge kernel -/

/-- Reference data used for gauge kernel exclusion. No equation required. -/
structure Reference (α : ℝ) (p : ℕ) (g : Tensor) (b : BlockField) : Prop where
  loop_g : Loops p g
  loop_b : Loops p b
  cg : IsCd 50 g
  cb : IsCd 50 b
  good : Good g
  pos : b.Pos
  adapted : b.Adapted g
  rigid : Witness α g ∨ Damping.Damped 2 g

class DZAPI : Prop where
  /-- Global kernel exclusion near the reference family on every window,
  e.g. along slow transitions. -/
  near {α : ℝ} {p : ℕ} (hp : 0 < p) {g : Hy Tensor} {b : Hy BlockField}
    (hg : g ≲g[cdGauge 2] 1) (hb : b ≲g[cdGauge 2] 1)
    (h : ∀ i : Hy ℤ, ∃ (g₀ : Tensor) (b₀ : BlockField), Reference α p g₀ b₀ ∧
      (∀ x : T, ‖scroll (i * p) g x - g₀ x‖ ≺ 1) ∧
      (∀ x : T, ‖scroll (i * p) b x - b₀ x‖ ≺ 1)) : Ev (Triker g b)

  /-- Rough perturbations with derivative possibly large throughout,
  as in the statistical construction. -/
  rough {α : ℝ} {p : ℕ} (hp : 0 < p) {g₀ : Tensor} {b₀ : BlockField}
    (hr : Reference α p g₀ b₀) :
    ∃ ε > 0, ∀ ⦃g h : Tensor⦄ ⦃b : BlockField⦄ ⦃δ m : ℝ⦄,
      cdGauge 1 (g - g₀) ε → cdGauge 1 (b - b₀) ε →
      cdGauge 0 h δ → cdGauge 1 h m → δ ≤ ε → δ * m ≤ ε →
      Triker (g+h) b

  /-- Periodic perturbations small in C⁰ ∩ W^{1,4}. -/
  critical {α : ℝ} {p : ℕ} (hp : 0 < p) {g₀ : Tensor} {b₀ : BlockField}
    (hr : Reference α p g₀ b₀) :
    ∃ K : Set T, IsCompact K ∧ K ⊆ X ∧ ∃ ε > 0, ∀ ⦃g : Tensor⦄ ⦃b : BlockField⦄,
      Loops p g → Loops p b → IsCd 1 g → IsCd 1 b →
      (∀ x ∈ K, ‖g x - g₀ x‖ ≤ ε) →
      (∀ x ∈ K, ‖b x - b₀ x‖ ≤ ε) →
      (∫ x in K, ‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ^ 4) ≤ ε →
      Triker g b

end Cap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
