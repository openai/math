module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Split

/-!
# Interfaces: return spectrum and local tracking graph

* `SpectrumTheory` covers Lemma 7.3 and the orbit smoothness step of Lemma 7.4.
* `TrackingGraphTheory` is Lemma 7.5.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Topology BoundedContinuousFunction Analysis.NormEstimates.FastNormed
  Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Spectral

class SpectrumTheory : Prop where
  split {P : ProfileClass} {y : E} {D : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g) (k : Cut) :
    Nonempty (Split (monodromy y D g) k)
  count_finite {P : ProfileClass} {y : E} {D : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g) (k : Cut) :
    CountFinite (monodromy y D g) k
  count_eq {P : ProfileClass} {y : E} {D : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g) (k : Cut) :
    count (monodromy y D g) k = P.spectralCount k
  rank {P : ProfileClass} {y : E} {D : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g)
    {k : Cut} (d : Split (monodromy y D g) k) :
    d.rank = P.spectralCount k
  bijOn {P : ProfileClass} {y : E} {D h : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g) (hh : 0 ≤ h)
    {k : Cut} (d : Split (monodromy y D g) k) (d' : Split (monodromy (F h y) D g) k) :
    Set.BijOn (fderiv ℝ (F h) y) d.Z d'.Z
  orbit_analytic {P : ProfileClass} {y : E} {D : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g) :
    ∃ a : (R3 →L[ℝ] R3) × ℝ → (ℤ →ᵇ E), AnalyticAt ℝ a (1, 0) ∧
    ∀ᶠ p : O3 × ℝ in 𝓝 (1, 0), ∀ j : ℤ,
      a (O3.op p.1, p.2) j = rotate ((g ^ j)⁻¹ * p.1 * g ^ j) (F p.2 y)

/-- Allowed rate `γ` per scale time. We express the strict spectral-radius
inequality by its equivalent power bound with some slack. -/
def Allowed {M : E →L[ℝ] E} (d : Split M .all) (D γ : ℝ) : Prop :=
  0 < γ ∧ ∃ r : ℝ, 0 < r ∧ Real.exp (γ * D) * r < 1 ∧ Rate (fun n => M ^ n * d.Q) r

/-- Global future existence and weighted distance bounded by `b`. -/
def Shadows (γ b : ℝ) (x y : E) : Prop :=
  ((1/2 : ℝ) : EReal) ≤ life x ∧
    ∀ h : ℝ, 0 ≤ h → Real.exp (γ * h) * ‖F h x - F h y‖ ≤ b

/-- Local equations. We give an ambient analytic extension in both inputs.
Their dynamical characterization applies for the second input on the pose manifold. -/
structure TrackingGraph (P : ProfileClass) (y : E) {M : E →L[ℝ] E}
    (d : Split M .all) (γ : ℝ) where
  eqns : E × E → d.Z
  analytic : AnalyticAt ℝ eqns (y, y)
  zero : eqns (y, y) = 0
  normal : ∀ z : d.Z, eqns (y + z, y) = z
  deriv : HasFDerivAt eqns (d.proj ∘L (ContinuousLinearMap.fst .. -
    ContinuousLinearMap.snd ..)) (y, y)
  forward : ∃ C > 0, ∀ᶠ p in 𝓝 (y, y), p.2 ∈ P.poses → eqns p = 0 →
      Shadows γ (C * ‖d.Q (p.1 - p.2)‖) p.1 p.2
  converse : ∃ ε > 0, ∀ᶠ p in 𝓝 (y, y), p.2 ∈ P.poses → Shadows γ ε p.1 p.2 → eqns p = 0

class TrackingGraphTheory : Prop where
  graph {P : ProfileClass} {y : E} {D γ : ℝ} {g : O3}
    (hy : y ∈ P.poses) (hD : Returns y D g)
    (d : Split (monodromy y D g) .all) (ha : Allowed d D γ) :
    Nonempty (TrackingGraph P y d γ)

theorem exists_allowed {M : E →L[ℝ] E} (d : Split M .all) (D : ℝ)
    {α : ℝ} (hα : 0 < α) : ∃ γ < α, Allowed d D γ := by
  obtain ⟨r, hr, hr', h⟩ := d.forth
  have hc : Continuous (fun x => Real.exp (x * D) * r) := by fun_prop
  have he : ∀ᶠ x in 𝓝 (0:ℝ), Real.exp (x * D) * r < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ :=
    ((he.and (gt_mem_nhds hα)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨x, hx', hx'', r, hr, hx, h⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
