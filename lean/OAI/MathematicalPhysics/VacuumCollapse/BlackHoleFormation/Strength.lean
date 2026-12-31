module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsSpace

/-!
# Increasing pulse strength

Strict derivative of both the per-angle energy and ADM rest mass.
(The convention `deriv` zero in the non-differentiable case means
the strict inequalities include differentiability.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching

def restMass (p : V 4) : ℝ :=
  Real.sqrt ((p 0) ^ 2 - sp p ⬝ᵥ sp p)

structure StrengthAt (f : ℝ → News) (p : ℝ → V 4) (b : ℝ) : Prop where
  timelike : rad (sp (p b)) < p b 0
  mass : 0 < deriv (fun t => restMass (p t)) b
  energy (N : V 3) : rad N = 1 → 0 < deriv (fun t => (f t).energy N) b

open Set Filter
open scoped Topology

lemma StrengthAt.congr {f g : ℝ → News} {p q : ℝ → V 4} {b : ℝ}
    (h : StrengthAt f p b) (hg : g =ᶠ[𝓝 b] f) (hq : q =ᶠ[𝓝 b] p) :
    StrengthAt g q b where
  timelike := by rw [hq.eq_of_nhds]; exact h.timelike
  mass := h.mass.trans_eq (hq.fun_comp restMass).deriv_eq.symm
  energy N hN := (h.energy N hN).trans_eq (hg.fun_comp (fun n => n.energy N)).deriv_eq.symm

/-- Stability under addition of common news. Only smoothness on finite
dimensional test families is needed of the momentum functional. -/
class StrengthAPI : Prop where
  stable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : Set (ℝ × Y)} (hK : IsCompact K)
    {f : ℝ × Y → News} (hf : PulseFamily univ f)
    {p : News → V 4}
    (hp : ∀ g : ℝ × ℝ → SNews, SNews.PlotOn g univ → ContDiff ℝ 1 (fun z => p (g z).val))
    (h : ∀ z ∈ K, StrengthAt (fun t => f (t,z.2)) (fun t => p (f (t,z.2))) z.1) :
    ∀ᶠ s in newsSmall, ∀ z ∈ K,
      StrengthAt (fun t => f (t,z.2) + s) (fun t => p (f (t,z.2) + s)) z.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
