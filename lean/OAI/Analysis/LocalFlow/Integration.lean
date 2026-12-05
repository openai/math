module

public import OAI.Analysis.LocalFlow.Composition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Bounded integration and pairing operators on continuous curves. -/

@[expose] public section

open Filter Function Set MeasureTheory
open scoped Topology ContDiff unitInterval

noncomputable section

namespace OAI.Analysis.LocalFlow

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fixed interval for the integral equation contains both zero and one in its interior. -/
abbrev timeInterval := Icc (-2 : ℝ) 2

instance : Fact ((0 : ℝ) ∈ Ioo (-2 : ℝ) 2) := ⟨by simp⟩

def clampTime : C(ℝ, ↥timeInterval) := ⟨projIcc (-2 : ℝ) 2 (by norm_num), continuous_projIcc⟩

abbrev Curve (E : Type*) [TopologicalSpace E] := C(timeInterval, E)

def extendCurve (P : Curve E) : ℝ → E := P.comp clampTime

omit [NormedSpace ℝ E] in
@[fun_prop]
lemma continuous_extendCurve (P : Curve E) : Continuous (extendCurve P) :=
  (P.comp clampTime).continuous

@[simp]
lemma clampTime_eq_self (x : timeInterval) : clampTime x = x :=
  Set.projIcc_of_mem (by norm_num) x.prop

omit [NormedSpace ℝ E] in
@[simp]
lemma extendCurve_apply (x : timeInterval) (P : Curve E) : extendCurve P x = P x :=
  by simp [extendCurve]

section

variable [CompleteSpace E] [CompleteSpace F]

def primitive (P : Curve E) (x : ℝ) := ∫ u in (0 : ℝ)..x, extendCurve P u

lemma hasDerivAt_primitive (P : Curve E) (x : ℝ) : HasDerivAt (primitive P) (extendCurve P x) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extendCurve P).intervalIntegrable 0 x)
    (continuous_extendCurve P).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_extendCurve P).continuousAt

@[fun_prop]
lemma continuous_primitive (P : Curve E) : Continuous (primitive P) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_primitive P x).continuousAt

def integration : Curve E →L[ℝ] Curve E :=
  let v : Curve E →ₗ[ℝ] Curve E := {
    toFun P := ⟨fun x => primitive P x, continuous_primitive P |>.comp continuous_subtype_val⟩
    map_add' P Q := ContinuousMap.ext fun x => intervalIntegral.integral_add
      ((continuous_extendCurve P).intervalIntegrable 0 x.val)
      ((continuous_extendCurve Q).intervalIntegrable 0 x.val)
    map_smul' c P := ContinuousMap.ext fun x => intervalIntegral.integral_smul (μ := volume) _ _ }
  v.mkContinuous 2 (fun x => ((v x).norm_le (by positivity)).mpr fun y =>
    calc
      _ ≤ ‖x‖ * |y.val - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => x.norm_coe_le_norm _
      _ ≤ ‖x‖ * 2 := by gcongr; simpa [abs_le] using And.intro y.prop.1 y.prop.2
      _ = _ := mul_comm ..)

@[simp]
lemma integration_eq_primitive (P : Curve E) (x : timeInterval) :
    integration P x = primitive P x := rfl

omit [CompleteSpace E] in
@[simp]
lemma primitive_zero (P : Curve E) : primitive P 0 = 0 := by simp [primitive]

end

def constCurve : E →L[ℝ] Curve E := ContinuousLinearMap.const _ _

lemma constCurve_apply (e : E) (t) : constCurve e t = e := rfl

lemma norm_constCurve_le (e : E) : ‖constCurve e‖ ≤ ‖e‖ :=
  ((constCurve e : Curve E).norm_le (norm_nonneg _)).mpr fun _ => le_refl _

def pairCurves : Curve E × Curve F →L[ℝ] Curve (E × F) :=
  let L : Curve E × Curve F →ₗ[ℝ] Curve (E × F) := {
    toFun p := p.1.prodMk p.2
    map_add' p q := ContinuousMap.ext fun _ => rfl
    map_smul' c p := ContinuousMap.ext fun _ => rfl }
  L.mkContinuous 1 (fun p => ((L p).norm_le (by positivity)).mpr fun x => by
    rw [one_mul, Prod.norm_def]
    change ‖(p.1 x, p.2 x)‖ ≤ _
    exact (max_le_max (p.1.norm_coe_le_norm _) (p.2.norm_coe_le_norm _)))

@[simp]
lemma pairCurves_apply (p : Curve E × Curve F) (x : timeInterval) :
    pairCurves p x = (p.1 x, p.2 x) := rfl

end OAI.Analysis.LocalFlow
