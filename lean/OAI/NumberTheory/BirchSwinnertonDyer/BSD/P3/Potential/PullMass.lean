module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Disk
public import Mathlib.Analysis.Analytic.Order

/-!
# Counting preimages with multiplicities (including boundary)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P3.Potential
open Germ TopologicalSpace MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal

variable {U : Opens ℂ} {g : ℂ → ℂ} {D E : Disk} {a : ℂ}


/-- Nowhere locally constant holomorphic map. -/
structure Substitution (U : Opens ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g U
  nonconst {z} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, g w = g z

theorem Substitution.of_preconnected (h : AnalyticOnNhd ℂ g U) (hc : IsPreconnected (U : Set ℂ))
    (hn : ∃ z ∈ U, ∃ w ∈ U, g z ≠ g w) : Substitution U g where
  analytic := h
  nonconst hz e := by
    obtain ⟨a,ha,b,hb,ne⟩ := hn
    have E := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz e
    exact ne ((E ha).trans (E hb).symm)

/-- Number of solutions of g(z) = a in D, including multiplicities. -/
def countZeros (g : ℂ → ℂ) (D : Disk) (a : ℂ) : ℝ :=
  ∑ᶠ z ∈ D.set, (analyticOrderNatAt (fun y => g y - a) z : ℝ)

/-- Disk mass after change of variables g. -/
def nMass (g : ℂ → ℂ) (μ : Measure ℂ) (D : Disk) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (countZeros g D a) ∂μ

end BSD.P3.Potential

end OAI.NumberTheory.BirchSwinnertonDyer
