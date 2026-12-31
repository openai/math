module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairRadius
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Concentric domains for chamber evolution

Interior and exterior, and stencil choices giving canonical representatives.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set SmoothBranching.Micro MeasureTheory

@[expose] public section

def copies (K : Set (V 3)) : Set (V 3) := {x | ∃ k, x + grid k ∈ K}

def ball (r : ℝ) := copies {x | rad x < r}

def outer (r : ℝ) := (copies {x | rad x ≤ r})ᶜ

def torRad (x : V 3) := ⨅ k, rad (x + grid k)

def torRadF (x : V 3) := radF (torRad x • dir 1)

/-- Expanding counterpart of `ball`: in the relevant depth range this is
actually an exterior region cut out by the toroidal radius
(i.e., `outer` at the flipped radius). -/
def ballE (r : ℝ) := {x | torRadF x < r}

/-- Interior of expanding chamber (used with depth at least 0.18). -/
def band (r : ℝ) := {x | torRadF x ∈ Ioo 0.123 r}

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

def bandStencil := ballStencil

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
