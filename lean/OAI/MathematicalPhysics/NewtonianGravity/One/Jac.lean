module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
public import OAI.MathematicalPhysics.NewtonianGravity.One.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Jacobian in the tame calculus

* Moderate invertibility iff moderate with Jacobian a unit.
  Uses a crude bound on the inverse norm from augmenting by a row and column.
* Absolute Jacobian in moderate smooth norms. Reduce to a neighborhood
  of the identity by factoring out the (moderate and moderately invertible)
  value at the center.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open scoped FastNormed

open Filter MeasureTheory Module

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

section
variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {A : ι → E →L[ℝ] F}

protected theorem Moderate.jac (h : Moderate l a A) : Moderate l a (fun i => jac (A i)) := by
  growth [h.norm.pow (finrank ℝ E), fun i => jac_le (A i) le_rfl, fun i => jac_nonneg (A i)]

protected theorem ModIso.jac (h : ModIso l a A) : ModUnit l a (fun i => jac (A i)) := by
  have e : ∀ᶠ i in l, OAI.MathematicalPhysics.NewtonianGravity.jac (A i) * OAI.MathematicalPhysics.NewtonianGravity.jac (A i).inverse = 1 := h.invertible.mono fun i ⟨L, hL⟩ => by
    rw [← hL, ContinuousLinearMap.inverse_equiv, jac_symm]
    exact mul_inv_cancel₀ (jac_pos.mpr L.bijective).ne'
  growth [e, h.moderate.jac, h.moderate_inverse.jac]

open ContinuousLinearMap in
private theorem bound (B : E →L[ℝ] F) (h : 0 < jac B) :
    ‖B.inverse‖ ≤
      (volume.real (Metric.ball (0 : F × ℝ) 1) / volume.real (Metric.ball (0 : E × ℝ) 1)
        * (‖B‖ + 1) ^ finrank ℝ (E × ℝ)) / jac B := by
  have hb : B.IsInvertible := ⟨clEquivOfBijective _ (jac_pos.mp h), rfl⟩
  refine opNorm_le_of_unit_norm (div_nonneg
    (mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)) h.le)
    fun y hy => (le_div_iff₀' h).mpr ?_
  let x := B.inverse y
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
  change g x = ‖x‖ at hx
  let p := fst ℝ E ℝ
  let q := snd ℝ E ℝ
  let L := (B.comp p - q.smulRight y).prod (g.comp p)
  let R := (p + q.smulRight x).prod q
  have e : jac R = 1 := by
    rw [jac_upper_triangular rfl R (ContinuousLinearMap.id ℝ E)
        (ContinuousLinearMap.id ℝ ℝ) _ (fun _ => rfl), jac_id, jac_id, mul_one]
    intro u
    show u + (0 : ℝ) • x = u
    rw [zero_smul, add_zero]
  have e' : jac L = jac B * ‖x‖ := calc
    _ = jac (L.comp R) := by rw [jac_comp rfl, e, mul_one]
    _ = jac B * jac (‖x‖ • ContinuousLinearMap.id ℝ ℝ) := by
      apply jac_lower_triangular (jac_finrank h)
      · intro z
        show B (z.1 + z.2 • x) - z.2 • y = _
        rw [map_add, map_smul, hb.self_apply_inverse, add_sub_cancel_right]
      · intro u
        show g (0 + u • x) = ‖x‖ * u
        rw [zero_add, map_smul, hx, smul_eq_mul, mul_comm]
    _ = _ := by rw [jac_smul, jac_id, finrank_self, pow_one, mul_one, abs_norm]
  rw [← e']
  apply jac_le
  refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
  change max ‖B z.1 - z.2 • y‖ ‖g z.1‖ ≤ _
  apply max_le
  · refine (norm_sub_le ..).trans (add_le_add ((B.le_opNorm _).trans ?_) ?_)
    · exact mul_le_of_le_one_right (norm_nonneg _) ((norm_fst_le z).trans hz.le)
    · rw [norm_smul, hy, mul_one]
      exact (norm_snd_le z).trans hz.le
  · exact le_trans (g.le_opNorm _) ((mul_le_of_le_one_right (norm_nonneg _)
      ((norm_fst_le z).trans hz.le)).trans (hg.trans (le_add_of_nonneg_left (norm_nonneg _))))

theorem modIso_iff_jac : ModIso l a A ↔ Moderate l a A ∧ ModUnit l a (fun i => jac (A i)) := by
  refine ⟨fun h => ⟨h.moderate, h.jac⟩, ?_⟩
  rintro ⟨m, h⟩
  have p : ∀ᶠ i in l, 0 < jac (A i) := by growth [h, fun i => jac_nonneg (A i)]
  refine ⟨m, p.mono (fun i hi => ⟨clEquivOfBijective _ (jac_pos.mp hi), rfl⟩), ?_⟩
  growth [h, (m.norm.add (.const (1 : ℝ))).pow (finrank ℝ (E × ℝ)),
    p.mono fun i hi => bound _ hi]

end

open Topology

private theorem jac_split {A : E →L[ℝ] F} (h : A.IsInvertible) (B : E →L[ℝ] F) :
    jac B = jac A * jac (A.inverse.comp B) := by
  rw [← jac_comp rfl, ← ContinuousLinearMap.comp_assoc,
    h.self_comp_inverse, ContinuousLinearMap.id_comp]

private theorem analyticAt_jac_id :
    AnalyticAt ℝ jac (ContinuousLinearMap.id ℝ E) := by
  rw [show (jac : (E →L[ℝ] E) → ℝ) = fun B => |B.det| from funext jac_eq_abs_det]
  refine (AnalyticAt.ngAbs (AnalyticAt.ngDet analyticAt_id)) (abs_pos.mp ?_)
  rw [← jac_eq_abs_det, id_eq, jac_id]
  exact zero_lt_one

theorem analyticAt_jac {A : E →L[ℝ] F} (h : 0 < jac A) : AnalyticAt ℝ jac A := by
  have hi : A.IsInvertible := ⟨clEquivOfBijective A (jac_pos.mp h), rfl⟩
  rw [show (jac : (E →L[ℝ] F) → ℝ) = _ from funext (jac_split hi)]
  have hB : AnalyticAt ℝ (fun B => A.inverse.comp B) A :=
    (AnalyticAt.ngClmComp analyticAt_const) analyticAt_id
  exact analyticAt_const.fun_mul
    (analyticAt_jac_id.fun_comp_of_eq hB hi.inverse_comp_self)

variable {ι X : Type*} {l : Filter ι} {a : ι → ℝ} {k : ℕ}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {x : ι → X}

/-- Jacobian in the tame calculus at a moderately invertible center. -/
protected theorem Tame.jac {f : ι → X → E →L[ℝ] F} (hf : Tame k l a x f)
    (hi : ModIso l a (fun i => f i (x i))) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i y => jac (f i y)) := by
  let A i := f i (x i)
  have hv : Moderate l a (fun i => OAI.MathematicalPhysics.NewtonianGravity.jac (A i)) := hf.moderate.jac
  have g := (Tame.const hi.moderate_inverse).clm_comp hf
  have ht : Tendsto (fun i => (A i).inverse.comp (A i)) l
      (𝓝 (ContinuousLinearMap.id ℝ E)) :=
    tendsto_const_nhds.congr' (hi.invertible.mono fun _ h => h.inverse_comp_self.symm)
  have u := g.trans (Tame.of_tendsto ht analyticAt_jac_id.contDiffAt) hk
  exact ((Tame.const hv).mul u).congr
    ((micro_fst.eventually hi.invertible).mono fun _ h => (jac_split h _).symm)

end OAI.MathematicalPhysics.NewtonianGravity.One
