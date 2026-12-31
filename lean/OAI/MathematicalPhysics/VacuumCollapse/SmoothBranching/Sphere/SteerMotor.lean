module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SteerCorrect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core

/-!
# Nonlinear correction for CSS gas

`Motor.API` (verified in Steer.Engine): hypotheses of the two correction
lemma are available uniformly on a reference line of regular CSS solutions.
Also, we calculate the derivative tested by `System.Admits`.

This part does not require radial symmetry; it works with a cap or in the
full domain. Besides regularity losses only qualitative hypotheses on
the reference are needed (not even uniform in the parameter).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Render Render.Gas Gauge
open Damping

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l k : ℕ} {p : P}

lemma SeedAt.src_mem {f : P → Seed} (h : SeedAt l k f p) (hl : l ≠ 0) :
    (srcG l k).mem (f p) :=
  srcG_mem.mpr ⟨h.fst.mem, h.snd.mem hl⟩

lemma gas_seedC (α : ℝ) (k : ℕ) : seedC (gasMode α) k = srcG 1 k :=
  Gauge.ext fun _ _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => (by cases e), h.2⟩⟩

variable {α : ℝ} {f : P → Seed}

lemma SeedAt.seed_mem (h : SeedAt 1 k f p) :
    (seedC (gasMode α) k).mem (f p) := by
  rw [gas_seedC]
  exact h.src_mem one_ne_zero

lemma SeedAt.seed_tendsto (h : SeedAt 1 k f p) :
    (seedC (gasMode α) k).Tendsto f (𝓝 p) (f p) := by
  rw [gas_seedC]
  exact h.fst.tendsto.prodMk (h.snd.tendsto one_ne_zero)

end

namespace Steer

/-- Equation for stationary gas; on brightness, not root. -/
def equation (y : Seed) := Render.grav y.1 - Gas.stressField y.1 y.2

namespace Motor

def motor (α : ℝ) (b : ℝ → Seed) : System := ⟨b, α, equation⟩

theorem solves (α b y) : (motor α b).Solves y ↔ ExactSeed α y := by
  unfold ExactSeed stressOp; rfl

structure Reference (n : ℕ) (α : ℝ) (b : ℝ → Seed) : Prop where
  baseAt (a) : SeedAt 1 n b a
  reg (a) : Plot (gasMode α) 1 (b a)
  gentle (a) : Gentle n (b a).1

/-- Uniform regularity costing for a correction property on reference lines. -/
def Pay (P : System → ℕ → ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∃ l ≥ k, ∀ {n α b}, l ≤ n → Reference n α b → P (motor α b) k l

class API : Prop where
  smooth : Pay System.Smooth
  step : Pay System.Step
  line {s t : ℝ → Seed} {f : ℝ → Launch} {a : ℝ}
    (hs : SeedAt 1 8 s a) (ht : SeedAt 1 8 t a) (hf : PhaseAt 2 8 f a)
    (hg : Gentle 8 (s a).1) {x} (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ => equation (lit (s a) + r • bend (s a) (t a) (f a)) x)
      ((stressLin (s a) (t a) - stressField (s a).1 (f a)) x) 0

end Motor

end Steer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
