module

public import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K]

section
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {a : ℝ} (ha : 0 < a)

include hv ha in
private theorem ultraPow : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rw [← Real.rpow_max (v.nonneg _) (v.nonneg _) ha.le]
  exact Real.rpow_le_rpow (v.nonneg _) (hv x y) ha.le

/-- Real power of an ultrametric absolute value. -/
public def powAbs (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {a : ℝ} (ha : 0 < a) : AbsoluteValue K ℝ where
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := (Real.rpow_eq_zero (v.nonneg _) ha.ne').trans v.eq_zero
  add_le' x y := (ultraPow v hv ha x y).trans (max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg _) _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg _) _)))

public theorem powAbs_apply (x : K) : powAbs v hv ha x = v x ^ a := by unfold powAbs; rfl

public theorem powAbs_ultra : IsNonarchimedean (powAbs v hv ha) := ultraPow v hv ha

public theorem powAbs_le_one (x : K) : powAbs v hv ha x ≤ 1 ↔ v x ≤ 1 := by
  simpa only [powAbs_apply, Real.one_rpow] using
    (Real.rpow_le_rpow_iff (v.nonneg x) zero_le_one ha)

end

public theorem soft_scale {I : Type*} [Fintype I]
    (w : ℝ) (f : I → WithBot ℝ) {a : ℝ} (ha : 0 < a) :
    scaleBot a (soft w f) = soft (a*w) (fun i => scaleBot a (f i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    generalize (Finset.univ : Finset I) = s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, (scaleBot_mono ha.le).map_sup, ih]
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot,
    mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

public theorem logBot_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    logBot (x ^ a) = scaleBot a (logBot x) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x; simp [Real.zero_rpow ha.ne']
  simp only [logBot, ite_eq_right hx.ne', ite_eq_right (Real.rpow_pos_of_pos hx a).ne', Real.log_rpow hx,
    scaleBot_coe]

open scoped RealInnerProductSpace in
public theorem width_scale [DecidableEq Plane]
    (s : Finset Plane) {g : ℝ} (hg : 0 ≤ g) :
    Flat.width (s.image (g • ·)) = g * Flat.width s := by
  by_cases hs : s.Nonempty
  · rw [Flat.width, dite_eq_left (hs.image _), Flat.width, dite_eq_left hs, mul_left_comm g,
      ← MeasureTheory.integral_const_mul g]
    simp only [Finset.sup'_image, Function.comp_def, real_inner_smul_right, Finset.mul₀_sup' hg]
  simp [Flat.width, hs]

private def priceScale {v : AbsoluteValue K ℝ} (P : PlanePrice v) {g : ℝ} (hg : 0 < g) :
    PlanePrice (powAbs v P.ultra (inv_pos.mpr hg)) where
  val L T := scaleBot g⁻¹ (P.val (L.map (g • ·)) T)
  ultra := powAbs_ultra _ _ _
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by
    rw [P.val_smul, powAbs_apply, logBot_pow (v.nonneg _) (inv_pos.mpr hg), scaleBot_add]
  mono_kernel hf hi h := by
    apply scaleBot_mono (inv_nonneg.mpr hg.le)
    apply P.mono_kernel _ _ h
    · rw [← Layout.map_prod]
      exact hf.map _
    · exact fun i => (powAbs_le_one ..).mp (hi i)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {X I} _ _ {s L T} hs hL hT := by
    classical
    change scaleBot g⁻¹ (P.val (L.map (g • ·)) (∑ i, T i)) = _
    rw [P.direct (hs.image (g • ·)) _, soft_scale _ _ (inv_pos.mpr hg),
      width_scale _ hg.le, inv_mul_cancel_left₀ hg.ne']
    · intro a ha i j x y hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb i j x y (hr b rfl)
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL

namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : 0 < g)

/-- Use bigger units for both valuation and price. -/
public def scale (p : PriceAt K) {g : ℝ} (hg : 0 < g) : PriceAt K where
  av := powAbs p.av p.ultra (inv_pos.mpr hg)
  price := priceScale p.price hg
  onto x hx := by
    obtain ⟨u, hu⟩ := p.onto _ (Real.rpow_pos_of_pos hx g)
    exact ⟨u, by rw [powAbs_apply, hu, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hg.ne', Real.rpow_one]⟩

public theorem scale_av (x : K) :
    (p.scale hg).av x = p.av x ^ g⁻¹ := powAbs_apply _ p.ultra (inv_pos.mpr hg) x

@[simp] public theorem scale_int : (p.scale hg).int = p.int := by
  ext x
  exact powAbs_le_one _ p.ultra (inv_pos.mpr hg) x

variable {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)

public theorem scale_val : (p.scale hg).price.val L T =
    scaleBot g⁻¹ (p.price.val (L.map (g • ·)) T) := by unfold scale; rfl

public theorem scale_real : (p.scale hg).price.real L T =
    g⁻¹ * p.price.real (L.map (g • ·)) T := by
  rw [FlexPrice.real, scale_val, FlexPrice.real]
  cases p.price.val _ T <;> simp [scaleBot_coe]

end Cone.PriceAt
end OAI.NumberTheory.Beal
