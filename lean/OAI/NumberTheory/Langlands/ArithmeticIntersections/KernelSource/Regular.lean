module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Surface
import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.NumberTheory.Langlands.Profile.LowerTransport
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Regularity by transposition
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open scoped NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} [Arith.Coherent R]

/-- Geometric input for regularity. -/
structure SurfaceLaws (k : KernelSource R G) : Prop extends k.RankLaws where
  slope {f : Profile G} (hf : LowerSemicontinuous f) {w : ℝ} (hw : 0 ≤ w) :
    (k.T w).degree.capacity (k.ker w f) f.moment = 0
  transpose {f : Profile G} (hf : LowerSemicontinuous f) (w v : ℝ) :
    k.surface f w v = k.surface f.dual v w
  surface_right (f : Profile G) (z : TimeGroup G) (w v : ℝ) :
    k.surface (f.right z) w (scale z * v) = scale z * k.surface f w v

namespace SurfaceLaws

variable {k : KernelSource R G} (hk : k.SurfaceLaws) {f : Profile G}

omit [CompactSpace G] in
lemma zoom_lsc (hf : LowerSemicontinuous f) (z : TimeGroup G) :
    LowerSemicontinuous (f.zoom z) := by
  simpa [Profile.lower_eq hf] using (f.zoom z).lowerSemicontinuous_lower

include hk

lemma height_right (f : Profile G) (z : TimeGroup G) (w : ℝ) :
    k.height w (f.right z) = ENNReal.ofReal (scale z) * k.height w f :=
  hk.toRankLaws.height_of_surface_scaled (scale_pos z) (scale_pos z)
    (by rw [Profile.mass_right]) (hk.surface_right f z w)

lemma surface_zoom (hf : LowerSemicontinuous f) (z : TimeGroup G) (w v : ℝ) :
    k.surface (f.zoom z) (scale z⁻¹ * w) v = scale z⁻¹ * k.surface f w v := by
  rw [hk.transpose (zoom_lsc hf z),Profile.dual_zoom,hk.surface_right,hk.transpose hf]

lemma height_zoom (hf : LowerSemicontinuous f) (z : TimeGroup G) (w : ℝ) :
    k.height (scale z⁻¹ * w) (f.zoom z) =
      ENNReal.ofReal (scale z⁻¹) * k.height w f :=
  hk.toRankLaws.height_of_surface_scaled one_pos (scale_pos _) (by
    rw [mul_max_of_nonneg _ _ (scale_pos _).le,mul_sub,mul_zero,one_mul,Profile.mass_zoom,
      scale_inv,div_eq_inv_mul])
    (by intro v; rw [one_mul,hk.surface_zoom hf])

lemma height_smul (hf : LowerSemicontinuous f) (c : ℝ≥0) (w : ℝ) :
    k.height (c * w) (c • f) = (c : ℝ≥0∞)^2 * k.height w f := by
  rcases c.coe_nonneg.eq_or_lt with hc|hc
  · have : c = 0 := by ext; exact hc.symm
    simp [this,hk.height_zero]
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log c),1)
  have hz : scale z = c := Real.exp_log hc
  have he : c • f = (f.zoom z⁻¹).right z := by
    ext x
    have hzx : z * x = x * z := Prod.ext (mul_comm ..) (by simp [z])
    simp [Profile.right_apply,Profile.zoom_apply,← mul_assoc,hzx,hz,mul_comm (f x)]
  have ht := hk.height_zoom hf z⁻¹ w
  rw [inv_inv,hz] at ht
  rw [he,hk.height_right,hz,ht,ENNReal.ofReal_coe_nnreal,pow_two,mul_assoc]

lemma height_left (hf : LowerSemicontinuous f) (z : TimeGroup G) (w : ℝ) :
    k.height w (f.left z) = ENNReal.ofReal (scale z) * k.height w f := by
  let c : ℝ≥0 := ⟨scale z,(scale_pos _).le⟩
  have hc : (c : ℝ) = scale z := rfl
  have he : c • f.zoom z = f.left z := by
    ext
    simp [Profile.zoom_apply,Profile.left_apply,hc,mul_div_cancel₀ _ (scale_ne_zero _)]
  have h1 : scale z * scale z⁻¹ = 1 := by rw [scale_inv,mul_inv_cancel₀ (scale_ne_zero _)]
  have h := hk.height_smul (zoom_lsc hf z) c (scale z⁻¹*w)
  rw [he,hc,← mul_assoc,h1,one_mul,hk.height_zoom hf,← ENNReal.ofReal_coe_nnreal,hc] at h
  rw [h,pow_two,mul_assoc]
  congr 1
  rw [← mul_assoc,← ENNReal.ofReal_mul (scale_pos _).le,h1,ENNReal.ofReal_one,one_mul]

lemma deficit_moment (hf : LowerSemicontinuous f) (w : ℝ) :
    k.deficit f w f.moment = max (w-f.mass) 0 * f.moment := by
  unfold deficit surface
  split
  · rw [hk.slope hf ‹_›,zero_div,sub_zero,mul_comm]
  · rw [sub_zero,mul_comm]

lemma height_lb (hf : LowerSemicontinuous f) (w : ℝ) :
    ENNReal.ofReal ((w - f.mass) * f.moment) ≤ k.height w f :=
  le_trans (ENNReal.ofReal_le_ofReal (by
    rw [hk.deficit_moment hf]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) f.moment_nonneg))
    (hk.deficit_le f w f.moment)

lemma height_add (hf : LowerSemicontinuous f) (w : ℝ) :
    k.height w f = k.surcharge f w + ENNReal.ofReal ((w - f.mass) * f.moment) :=
  (tsub_add_cancel_of_le (hk.height_lb hf w)).symm

variable {x y : ℝ}

lemma surcharge_zero (f : Profile G) (hx : x ≤ f.mass) : k.surcharge f x = 0 := by
  rw [surcharge,hk.height_eq_zero_of_le_mass hx,zero_tsub]

/-- Surcharge limit, using dual profile deficit slices. -/
lemma surcharge_lim (hf : LowerSemicontinuous f) (hx : f.mass ≤ x) :
    Tendsto (fun v => ENNReal.ofReal
      (k.deficit f.dual v x - k.deficit f.dual v f.mass))
      atTop (𝓝 (k.surcharge f x)) := by
  unfold surcharge
  refine (ENNReal.Tendsto.sub (hk.recover_deficit f x) tendsto_const_nhds
    (Or.inr ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [eventually_ge_atTop f.moment] with v hv
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (sub_nonneg.mpr hx) f.moment_nonneg)]
  have ht := hk.deficit_moment (dual_lsc hf) v
  rw [Profile.moment_dual,Profile.mass_dual] at ht
  rw [ht]
  congr 1
  rw [deficit,hk.transpose hf, deficit,Profile.mass_dual,
    max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hv)]
  ring

lemma monotone_surcharge (hf : LowerSemicontinuous f) : Monotone (k.surcharge f) := by
  intro x y hxy
  rcases le_total x f.mass with hx|hx
  · rw [hk.surcharge_zero f hx]
    exact bot_le
  · exact le_of_tendsto_of_tendsto (hk.surcharge_lim hf hx) (hk.surcharge_lim hf (hx.trans hxy))
      (.of_forall fun v => ENNReal.ofReal_le_ofReal
        (sub_le_sub (hk.deficit_monotone f.dual v hxy) le_rfl))

lemma monotone_height (hf : LowerSemicontinuous f) : Monotone (k.height · f) := by
  intro x y hxy
  dsimp
  rw [hk.height_add hf x,hk.height_add hf y]
  exact add_le_add (hk.monotone_surcharge hf hxy) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (sub_le_sub hxy le_rfl) f.moment_nonneg))

lemma concave_surcharge (hf : LowerSemicontinuous f) :
    ConcaveOn ℝ≥0 (Set.Ici f.mass) (k.surcharge f) := by
  have hC : Convex ℝ≥0 (Set.Ici f.mass) := convex_Ici _
  refine ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [ENNReal.smul_def,ENNReal.smul_def,smul_eq_mul,smul_eq_mul]
  refine le_of_tendsto_of_tendsto ((ENNReal.Tendsto.const_mul (hk.surcharge_lim hf hx)
    (Or.inr ENNReal.coe_ne_top)).add (ENNReal.Tendsto.const_mul (hk.surcharge_lim hf hy)
    (Or.inr ENNReal.coe_ne_top))) (hk.surcharge_lim hf (hC hx hy ha hb hab)) (.of_forall fun v => ?_)
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sub_nonneg.mpr (hk.deficit_monotone _ _ hx)))
      (mul_nonneg b.coe_nonneg (sub_nonneg.mpr (hk.deficit_monotone _ _ hy)))]
  apply ENNReal.ofReal_le_ofReal
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,hab',one_mul]
  apply sub_le_sub _ le_rfl
  change _ ≤ k.deficit f.dual v (a*x+b*y)
  unfold deficit
  linarith only [hk.surface_convex f.dual v x y a.coe_nonneg b.coe_nonneg hab']

lemma finite (hf : LowerSemicontinuous f) {w : ℝ} (hw : f.mass < w)
    (h : k.height w f ≠ ⊤) (v : ℝ) : k.height v f ≠ ⊤ := by
  rcases le_or_gt v w with hv|hv
  · exact ne_top_of_le_ne_top h (hk.monotone_height hf hv)
  rw [hk.height_add hf v]
  refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩
  intro he
  have hw' := sub_pos.mpr hw
  have hv' := sub_pos.mpr (hw.trans hv)
  let a : ℝ≥0 := ⟨(w-f.mass)/(v-f.mass), (div_pos hw' hv').le⟩
  have ha : 0 < a := div_pos hw' hv'
  have hu : (a : ℝ) < 1 := (div_lt_one hv').mpr (sub_lt_sub_right hv _)
  let b : ℝ≥0 := ⟨1-a, (sub_pos.mpr hu).le⟩
  have hab : a + b = 1 := by ext; exact add_sub_cancel (a:ℝ) 1
  have heq : a • v + b • f.mass = w := by
    change a*v + (1-(a:ℝ))*f.mass = _
    linarith only [show (a : ℝ)*(v-f.mass) = w-f.mass from div_mul_cancel₀ _ hv'.ne']
  have hc := (hk.concave_surcharge hf).2 (hw.trans hv).le (le_refl f.mass)
    ha.le bot_le hab
  rw [heq,he,ENNReal.smul_def,smul_eq_mul,ENNReal.mul_top (by simpa using ha.ne'),top_add] at hc
  exact h (by rw [hk.height_add hf w,top_unique hc,top_add])

theorem regular : k.RegularLaws where
  slope := hk.slope
  height_lb := hk.height_lb
  height_right := hk.height_right
  height_left := hk.height_left
  height_smul := hk.height_smul
  monotone_height := hk.monotone_height
  monotone_surcharge := hk.monotone_surcharge
  concave_surcharge := hk.concave_surcharge
  finite := hk.finite

end SurfaceLaws

lemma RankLaws.surfaceLaws {P : PrimePlaces R} {s : Sample P G}
    {k : KernelSource R G} (hk : k.RankLaws)
    (hs : k.SectionLaws s) (hp : k.PairLaws k s)
    (h : ∀ {f : Profile G}, LowerSemicontinuous f → ∀ {w : ℝ}, 0 ≤ w →
      (k.T w).degree.capacity (k.ker w f) f.moment = 0) :
    k.SurfaceLaws where
  toRankLaws := hk
  slope := h
  transpose := hp.transpose
  surface_right f z w v := by
    unfold surface
    split
    · rename_i hw
      rw [← hs.act_ker hw, hs.capacity_act (hs.core_ker hw f),mul_div_assoc]
    · rw [mul_zero]

end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
