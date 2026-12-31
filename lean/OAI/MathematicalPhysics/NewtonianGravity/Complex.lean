module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Cplx

/-!
# Analytic estimates: definitions
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F X Y ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

namespace Cplx

/-- Analytic continuation of $f$ up the vertical segment ending at $z$. -/
structure Continues (f : E → F) (g : Cplx E → Cplx F) (z : Cplx E) : Prop where
  analytic : AnalyticOnNhd ℂ g (segment ℝ (ofReal z.re) z)
  agrees : ∀ᶠ y in 𝓝 z.re, g (ofReal y) = ofReal (f y)

open Classical in
/-- Canonical extension of $f$: analytic continuation along the vertical
segment whenever it exists. Always agrees with $f$ on real points. -/
def extend (f : E → F) (z : Cplx E) : Cplx F :=
  if h : ∃ g, Continues f g z then h.choose z else ofReal (f z.re)

theorem extend_spec {f : E → F} {z : Cplx E} (h : ∃ g, Continues f g z) :
    ∃ g, Continues f g z ∧ extend f z = g z :=
  ⟨_, h.choose_spec, dite_eq_left h⟩

@[simp] theorem extend_ofReal (f : E → F) (x : E) :
    extend f (ofReal x) = ofReal (f x) := by
  unfold extend
  split
  · rename_i h
    exact h.choose_spec.agrees.self_of_nhds
  · rfl

end Cplx

@[expose] section

/-- Analytic and bounded on an open complex ball. -/
structure HolBound (r : ℝ) (f : X → Y) (x : X) (M : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball x r)
  bound : ∀ y ∈ ball x r, ‖f y‖ ≤ M

/-- The real function $f$ has holomorphic extension to the open ball, with the given bound. -/
def ABound (r : ℝ) (f : E → F) (x : E) (M : ℝ) : Prop :=
  HolBound r (Cplx.extend f) (Cplx.ofReal x) M

/-- Uniform holomorphic bound on a tube, for a complex family. -/
structure AHol (l : Filter ι) (x : ι → X) (r : ι → ℝ)
    (f : ι → X → Y) (w : ι → ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < r i
  bound : ∃ d > 0, ∃ C > 0, ∀ᶠ i in l, HolBound (d * r i) (f i) (x i) (C * |w i|)

/-- Uniform holomorphic bound on a tube, for a real family. -/
def AEst (l : Filter ι) (x : ι → E) (r : ι → ℝ)
    (f : ι → E → F) (w : ι → ℝ) : Prop :=
  AHol l (fun i => Cplx.ofReal (x i)) r (fun i => Cplx.extend (f i)) w

/-- As `AHol`, after subtracting the value at the center. -/
def AHolMov (l : Filter ι) (x : ι → X) (r : ι → ℝ)
    (f : ι → X → Y) (w : ι → ℝ) : Prop :=
  AHol l x r (fun i y => f i y - f i (x i)) w

/-- As `AEst`, after subtracting the value at the center. -/
def AMov (l : Filter ι) (x : ι → E) (r : ι → ℝ)
    (f : ι → E → F) (w : ι → ℝ) : Prop :=
  AEst l x r (fun i y => f i y - f i (x i)) w

/-- Holomorphic convergence on some neighborhood. -/
def AHolConv (l : Filter ι) (x : X) (f : ι → X → Y) (g : X → Y) : Prop :=
  ∃ r > 0, AnalyticOnNhd ℂ g (ball x r) ∧ ∀ ε > 0, ∀ᶠ i in l, HolBound r (f i - g) x ε

/-- Analytic convergence on some neighborhood, with uniform radius. -/
def AConv (l : Filter ι) (x : E) (f : ι → E → F) (g : E → F) : Prop :=
  AHolConv l (Cplx.ofReal x) (fun i => Cplx.extend (f i)) (Cplx.extend g)

end
end OAI.MathematicalPhysics.NewtonianGravity
