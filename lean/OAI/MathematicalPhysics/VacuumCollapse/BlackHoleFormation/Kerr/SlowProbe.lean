module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrTest
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Spilling major-envelope estimates to slow cutoffs

Also provides smooth cutoffs for localization: `Jet.hood`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

section
namespace Slow

open Filter Set SmoothBranching.Ultra
open scoped Topology

set_option autoImplicit false

variable {z : Zone} {μ : Test z}

theorem spill_probe (P : ∀ [UIdx], ℝ → z.Loc → ℝ → Prop)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ p in μ.probes, Ev (P r p.x p.A)) :
    ∀ᶠ (δ : Hy ℝ) in Slow, ∀ᶠ p in μ.probes, Ev (P δ p.x p.A) := by
  simp only [Test.eventually_probes_iff] at *
  have H := spill_major (μ := μ.m) (fun r x A => P r (z.loc x) A)
    (h.mono fun _ hr => μ.major_pos.mp hr)
  exact H.mono fun _ hr => hr.mono fun _ _ h _ => h

theorem tiny_probe (k : ℕ) (x f g : ∀ [UIdx], z.Loc → ℝ → ℝ)
    (h : ∀ᶠ p in μ.probes, 1 ≲ x p.x p.A → f p.x p.A ≺₀ g p.x p.A) :
    ∀ᶠ (δ : Hy ℝ) in Slow, ∀ᶠ p in μ.probes,
      δ^k ≲ x p.x p.A → f p.x p.A ≺₀ δ^k * g p.x p.A := by
  have H := spill_probe (μ := μ) (fun δ y A => test k δ (x y A) (f y A) (g y A))
    (eventually_mem_nhdsWithin.mono fun _ hr => h.mono fun _ hp => test_std k hr hp)
  filter_upwards [H, pos, tiny] with δ hd hp ht
  exact hd.mono fun _ h => test_soft hp ht h

end Slow
end

/-! ## A smooth cutoff at scale δ -/

namespace Jet
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

set_option autoImplicit false
open SmoothBranching.Ultra Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

private def χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩

variable {z : Zone}

/-- Localize to a δ-neighborhood of `f = 0`. -/
def hood (f : Jet z ℝ) (δ : Hy ℝ) : Jet z ℝ :=
  (const _ ((δ : ℝ)⁻¹) * f).post χ fun _ => χ.contDiffAt

variable (f : Jet z ℝ) (δ : Hy ℝ) (u : ∀ [UIdx], z.Loc) (X : Jet z (V 4))

lemma hood_nonneg : Ev (0 ≤ f.hood δ u) :=
  .of_forall χ.nonneg

lemma hood_bound : f.hood δ u ≲ 1 :=
  .of_le (f.hood_nonneg δ u) (.of_forall χ.le_one)

private lemma D_hood [UIdx] (y : z.Loc) :
    D X (f.hood δ) y = fderiv ℝ χ (δ⁻¹ * f y) (δ⁻¹ * D X f y) := by
  rw [hood, D_post, D_mul, D_const, zero_mul, zero_add]
  rfl

lemma D_hood_zero [UIdx] (y : z.Loc) (h : D X f y = 0) : D X (f.hood δ) y = 0 := by
  rw [D_hood, h, mul_zero, map_zero]

lemma D_hood_bound : D X (f.hood δ) u ≲ δ⁻¹ * D X f u := by
  obtain ⟨C,hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp))
  refine Bound.of_at C (.of_forall ?_)
  intro i
  rw [D_hood]
  exact ((fderiv ℝ χ _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

variable {δ u}

private lemma hood_const {c : ℝ} (h : Ev (χ =ᶠ[𝓝 (δ⁻¹ * f u)] fun _ => c)) :
    Ev (f.hood δ u = c) ∧ (∀ X : Jet z (V 4), Ev (D X (f.hood δ) u = 0)) :=
  ⟨h.mono (fun he => he.self_of_nhds),
    fun _ => h.mono (fun he => by rw [D_hood, he.fderiv_eq, fderiv_const_apply]; rfl)⟩

lemma hood_one (h : f u ≺ δ) :
    Ev (f.hood δ u = 1) ∧ (∀ X : Jet z (V 4), Ev (D X (f.hood δ) u = 0)) := by
  have t : Ev (|δ⁻¹ * f u| < 1) := by ugrow [h]
  refine f.hood_const (t.mono fun ht => χ.eventuallyEq_one_of_mem_ball ?_)
  rw [Metric.mem_ball, dist_zero_right]
  exact ht

lemma hood_zero (hδ : Ev (0 < δ)) (h : δ ≺ f u) :
    Ev (f.hood δ u = 0) ∧ (∀ X : Jet z (V 4), Ev (D X (f.hood δ) u = 0)) := by
  have t : Ev (2 < |δ⁻¹ * f u|) := by ugrow [hδ, h]
  refine f.hood_const (t.mono fun ht => ?_)
  exact (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono
    fun _ hx => χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hx)

end Jet

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
