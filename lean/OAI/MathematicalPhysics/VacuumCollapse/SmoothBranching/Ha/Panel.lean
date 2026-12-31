module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Concentric domains for chamber evolution

Interior and exterior, and stencil choices giving canonical representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

noncomputable section

open Set Micro MeasureTheory

@[expose] public section

def copies (K : Set (V 3)) : Set (V 3) := {x | ∃ k, x + grid k ∈ K}

def ball (r : ℝ) := copies {x | rad x < r}

def outer (r : ℝ) := (copies {x | rad x ≤ r})ᶜ

/-- Interior of expanding chamber. -/
def band (r : ℝ) := ball r ∩ outer 0.123

def ForBall (st : Stencil 3) : Prop := st.Narrow 0.00001 ∧
  ∀ r ∈ Icc 0.05 0.25, st.Inward (ball r)

def ForOuter (st : Stencil 3) : Prop := st.Narrow 0.00001 ∧
  ∀ r ∈ Icc 0.05 0.25, st.Inward (outer r)

def ForBand (st : Stencil 3) : Prop := st.Narrow 0.00001 ∧
  ∀ r ∈ Icc 0.18 0.25, st.Inward (band r)

theorem nonemptyStencil (n : ℕ) : Nonempty (Stencil n) := by
  let f : ContDiffBump (0 : V n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : tsupport (f.normed volume) ⊆ Metric.ball 0 3 := by
    rw [f.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (by show (2:ℝ) < 3; norm_num)
  let p : Patch n :=
    ⟨fun _ => 1, fun _ _ => rfl, fun _ => zero_le_one, contDiff_const,
      0, 3, by norm_num, f.normed volume, f.contDiff_normed, hb, f.integral_normed⟩
  exact ⟨1, fun _ => p, fun x => by simp [p]⟩

def ballStencil := @Classical.epsilon (Stencil 3) (nonemptyStencil 3) ForBall

def outerStencil := @Classical.epsilon (Stencil 3) (nonemptyStencil 3) ForOuter

def bandStencil := @Classical.epsilon (Stencil 3) (nonemptyStencil 3) ForBand

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
