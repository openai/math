module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreEquation
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreLogSolution

/-!
# Logarithmic growth estimates for rank-two systems
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator
open PurePeriod

lemma Equation.soft {T t : ℂ → ℂ} {P : ℂ → GL Ix ℂ}
    (h : Equation T P) (ht : AnalyticAt ℂ t 0) (e : T =ᶠ[high] t ∘ q) :
    Soft high (fun z => ‖z‖) (fun z => (P z).val) := by
  obtain ⟨N,C,G,_,_,g,l⟩ := h.log ht e
  have hz : Soft high (fun z => ‖z‖) (fun z : ℂ => z) := Soft.self.of_norm
  exact (((Soft.const C.val).mul ((Soft.const 1).add
    (hz.smul (Soft.const N)))).mul
      (Soft.of_tendsto (g.comp (tendsto_q.mono_right nhdsWithin_le_nhds)))).congr
        (l.mono fun _ e => e.symm)

variable {Y : Type*} {l : Filter Y} {B : Y → ℝ}

lemma inv_soft {P : Y → GL Ix ℂ} {d : ℂ}
    (h : Soft l B (fun z => (P z).val)) (e : ∀ z, (P z).val.det = d) :
    Soft l B (fun z => ((P z)⁻¹).val) := by
  simp_rw [GeneralLinearGroup.coe_inv, Matrix.inv_def, e, Matrix.adjugate_fin_two]
  refine (Soft.const _).smul (Soft.matrix fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact h.entry 1 1
  · exact (h.entry 0 1).neg
  · exact (h.entry 1 0).neg
  · exact h.entry 0 0

lemma gauge_soft (b : Y → ℂˣ)
    (h : Soft l B (fun z => (b z).val)) (k : Soft l B (fun z => (b z).val⁻¹)) :
    Soft l B (fun z => (gauge (b z)).val) := by
  simp_rw [gauge_val]
  refine Soft.matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact k
  · exact Soft.const 0
  · exact Soft.const 0
  · exact h

lemma gauge_soft_of_tendsto (b : Y → ℂˣ) {w : ℂ}
    (h : Tendsto (fun z => (b z).val) l (𝓝 w)) (ne : w ≠ 0) :
    Soft l B (fun z => (gauge (b z)).val) :=
  gauge_soft b (.of_tendsto h) (.of_tendsto (h.inv₀ ne))

lemma gauge_det (b : ℂˣ) : (gauge b).val.det = 1 := by
  simp [gauge_val,det_fin_two]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
