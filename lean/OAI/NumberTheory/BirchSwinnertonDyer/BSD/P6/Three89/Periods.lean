module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.PeriodBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Clock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change

/-!
# The three periods

Normalization and uniqueness per the elliptic comparator.
Scaling across twists F₀, F₁.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common Cubic WeierstrassCurve
open BSDSpec.Elliptic Filter

public lemma period_iff (d : ℤ) (x : ℝ) :
    IsPeriod (W d) x ↔ x = (C d).period :=
  BSD.Comparator.Elliptic.period_iff (minimal d) x

namespace Scaling

variable {U V : WeierstrassCurve ℚ} [U.IsElliptic] [V.IsElliptic]

def dilation (d : ℝˣ) : VariableChange ℝ := ⟨d,0,0,0⟩

private local instance base (U : WeierstrassCurve ℚ) [U.IsElliptic] :
    (U.baseChange ℝ).IsElliptic :=
  inferInstanceAs (U.map (algebraMap ℚ ℝ)).IsElliptic

variable (d : ℝˣ) (hs : dilation d • V.baseChange ℝ = U.baseChange ℝ)

def iso (hs : dilation d • V.baseChange ℝ = U.baseChange ℝ) :
    Points U ℝ ≃+ Points V ℝ :=
  (ofPt (U.baseChange ℝ) (.id ℝ)).trans
    ((GS.isoPt (Change.iso _ hs) (.id ℝ)).trans
      (ofPt (V.baseChange ℝ) (.id ℝ)).symm)

lemma map_chart (T : Points U ℝ) (u v : ℝ) (h : chart U T = some (u,v)) :
    chart V (iso d hs T) = some (u / d, v / (d:ℝ)^3) := by
  cases T with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [show Affine.Point.zero = (0 : Points U ℝ) from rfl, map_zero,zero_div,zero_div]
    rfl
  | some x y p =>
    rw [chart] at h
    split at h
    · contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have eq : iso d hs (.some _ _ p) =
        .some _ _ (Change.nonsingular (dilation d) hs p) := by
      apply (ofPt (V.baseChange ℝ) (.id ℝ)).symm_apply_eq.mpr
      exact Change.hom_aff (dilation d) hs (.id ℝ) p.1
    rw [eq,chart]
    simp [Change.xNew,Change.yNew,dilation, *]
    constructor <;> field_simp

include hs in
lemma period (hd : 0 < (d:ℝ)) (Ω) (hp : IsPeriod U Ω) : IsPeriod V (Ω/d) := by
  obtain ⟨f, hf, t, ht, rfl⟩ := hp
  let e : ℝ ≃+ ℝ :=
    { toFun := fun x => d * x
      invFun := fun x => x / d
      left_inv := by intro; field_simp
      right_inv := by intro; field_simp
      map_add' := mul_add _ }
  let i := iso d hs
  let g := i.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  have gx (x) : g x = i (f (d*x)) := rfl
  refine ⟨g, ?_, t/d, ?_, ?_⟩
  · obtain ⟨u,v,hu,hv,hc⟩ := hf
    have slope : HasDerivAt (fun x : ℝ => (d:ℝ) * x) (d:ℝ) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).const_mul (d:ℝ)
    have lim : Tendsto (fun x : ℝ => (d:ℝ) * x) (nhds 0) (nhds 0) := by
      simpa using slope.continuousAt.tendsto
    refine ⟨fun x => u (d*x) / d, fun x => v (d*x) / (d:ℝ)^3, ?_, ?_, ?_⟩
    · simpa [Function.comp_def] using ((show HasDerivAt u 1 ((d:ℝ)*0) by simpa).comp 0 slope).div_const (d:ℝ)
    · simpa [ContinuousAt,Function.comp_def] using (hv.tendsto.comp lim).div_const ((d:ℝ)^3)
    · filter_upwards [lim.eventually hc] with x hx
      exact map_chart d hs _ _ _ hx
  · refine ⟨⟨div_pos ht.1.1 hd, ?_⟩, ?_⟩
    · rw [gx,show (d:ℝ) * (t / d) = t by field_simp, ht.1.2,map_zero]
    · intro x hx
      rw [div_le_iff₀' hd]
      exact ht.2 ⟨mul_pos hd hx.1, i.injective ((gx x).symm.trans (hx.2.trans (map_zero i).symm))⟩
  · rw [GS.index_range_eq_of_equiv g f e i.symm (fun _ => i.symm_apply_apply _)]
    ring

end Scaling

public lemma periodF0 : F0.period = Real.sqrt 2 * F1.period := by
  let d : ℝˣ := Units.mk0 (Real.sqrt 2) (by positivity)
  have hd : 0 < (d:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  apply (div_eq_iff hd.ne').mp ?_ |>.trans (mul_comm _ _)
  apply (period_iff (-4) _).mp
  refine Scaling.period d ?_ hd _ ((period_iff (-2) _).mpr rfl)
  ext <;> norm_num [W,model,d,Scaling.dilation,variableChange_def]
  · rw [show 4 = 2 * 2 by rfl, pow_mul]; norm_num
  · rw [show 6 = 2 * 3 by rfl, pow_mul]; norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
