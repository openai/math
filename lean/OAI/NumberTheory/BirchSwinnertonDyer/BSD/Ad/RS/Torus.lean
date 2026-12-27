module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Covering.AddCircle

/-! # Square torus -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory

/-- Square torus, with the sup metric on the two coordinates,
and Haar area of total mass 1 (`volume`). -/
abbrev Torus := UnitAddCircle × UnitAddCircle

namespace Torus

def proj (z : ℂ) : Torus := (z.re,z.im)

variable {z w : ℂ}

@[simp] lemma fst_proj (z : ℂ) : (proj z).1 = z.re := rfl
@[simp] lemma snd_proj (z : ℂ) : (proj z).2 = z.im := rfl

@[simp] lemma proj_zero : proj 0 = 0 := by ext <;> simp
lemma proj_add (z w : ℂ) : proj (z + w) = proj z + proj w := by ext <;> simp
lemma proj_neg (z : ℂ) : proj (-z) = - proj z := by ext <;> simp
lemma proj_sub (z w : ℂ) : proj (z - w) = proj z - proj w := by ext <;> simp

def projHom : ℂ →+ Torus := ⟨⟨proj,proj_zero⟩,proj_add⟩

def square (a b : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioc a (a+1) ∧ z.im ∈ Ioc b (b+1)}

lemma measurable_square (a b : ℝ) : MeasurableSet (square a b) := by
  unfold square; measurability


lemma proj_bij (a b : ℝ) : BijOn proj (square a b) univ := by
  refine ⟨mapsTo_univ ..,?_,?_⟩
  · intro z hz w hw he
    have hr : (⟨z.re,hz.1⟩ : Ioc a (a+1)) = ⟨w.re,hw.1⟩ :=
      (AddCircle.equivIoc 1 a).symm.injective (congrArg Prod.fst he)
    have hi : (⟨z.im,hz.2⟩ : Ioc b (b+1)) = ⟨w.im,hw.2⟩ :=
      (AddCircle.equivIoc 1 b).symm.injective (congrArg Prod.snd he)
    exact Complex.ext (congrArg Subtype.val hr) (congrArg Subtype.val hi)
  · rintro ⟨x,y⟩ _
    exact ⟨⟨AddCircle.equivIoc 1 a x,AddCircle.equivIoc 1 b y⟩, ⟨Subtype.property _,Subtype.property _⟩,
      Prod.ext ((AddCircle.equivIoc 1 a).symm_apply_apply x)
        ((AddCircle.equivIoc 1 b).symm_apply_apply y)⟩

lemma surjective_proj : Function.Surjective proj :=
  fun x ↦ by obtain ⟨z,_,rfl⟩ := (proj_bij 0 0).surjOn (mem_univ x); exact ⟨z,rfl⟩


lemma descends_proj : Surface.Descends proj where
  surj := surjective_proj
  loc := by
    intro z
    obtain ⟨p,hp,ep⟩ := AddCircle.isLocalHomeomorph_coe 1 z.re
    obtain ⟨q,hq,eq⟩ := AddCircle.isLocalHomeomorph_coe 1 z.im
    exact ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans (p.prod q),
      ⟨trivial,hp,hq⟩, funext fun w ↦ Prod.ext (congrFun ep w.re) (congrFun eq w.im)⟩
  fiber {z w} he := by
    refine ⟨(w - z + ·), holAt_const.fun_add holAt_id, by simp, ?_⟩
    exact Eventually.of_forall fun u ↦ by simp [proj_add,proj_sub,he]

instance : Surface Torus := descends_proj.push

lemma ét_proj (z : ℂ) : ÉtAt proj z := descends_proj.ét_push z

@[fun_prop] lemma continuous_proj : Continuous proj :=
  continuous_iff_continuousAt.mpr fun z ↦ (ét_proj z).continuousAt

lemma ét_add (t x : Torus) : ÉtAt (t + ·) x := by
  obtain ⟨z,rfl⟩ := surjective_proj t
  obtain ⟨w,rfl⟩ := surjective_proj x
  rw [← (ét_proj w).étAt_comp_iff]
  have he : ÉtAt (z + ·) w := by
    rw [étAt_complex]
    exact ⟨analyticAt_const.add analyticAt_id, by simp⟩
  exact ((ét_proj _).comp he).congr (Eventually.of_forall (proj_add z))

def box : Set ℂ := {z | |z.re| < 1/2 ∧ |z.im| < 1/2}

@[simp] lemma mem_box : z ∈ box ↔ |z.re| < 1/2 ∧ |z.im| < 1/2 := Iff.rfl

lemma open_box : IsOpen box := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
  (isOpen_lt Complex.continuous_im.abs continuous_const)

lemma box_subset : box ⊆ square (- (1/2)) (- (1/2)) := by
  intro z hz
  obtain ⟨⟨_,_⟩,_,_⟩ := (show (- (1/2) < z.re ∧ z.re < 1/2) ∧
    (- (1/2) < z.im ∧ z.im < 1/2) from ⟨abs_lt.mp hz.1,abs_lt.mp hz.2⟩)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma ball_subset_box : ball 0 (1/2) ⊆ box := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  exact ⟨(Complex.abs_re_le_norm z).trans_lt hz, (Complex.abs_im_le_norm z).trans_lt hz⟩

@[simp] lemma zero_mem_box : 0 ∈ box := by simp

def chart (t : Torus) : Chart Torus :=
  ÉtOn.patch (f:=fun z ↦ t + proj z) (fun z _ ↦ (ét_add t _).comp (ét_proj z)) open_box
    (fun _ hz _ hw he ↦ (proj_bij ..).injOn (box_subset hz) (box_subset hw) (add_left_cancel he))

@[simp] lemma chart_source (t : Torus) : (chart t).source = box := rfl

@[simp] lemma chart_apply (t : Torus) (z : ℂ) : chart t z = t + proj z := rfl

lemma norm_proj (hr : |z.re| ≤ 1/2) (hi : |z.im| ≤ 1/2) :
    ‖proj z‖ = max |z.re| |z.im| := by
  rw [Prod.norm_def,fst_proj,snd_proj]
  exact congrArg₂ max
    ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hr))
    ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hi))

lemma norm_proj_le (z : ℂ) : ‖proj z‖ ≤ ‖z‖ := by
  have h (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
    by_cases hx : |x| ≤ |(1:ℝ)| / 2
    · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hx).le
    · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (not_le.mp hx).le
  rw [Prod.norm_def,fst_proj,snd_proj]
  exact max_le ((h _).trans (Complex.abs_re_le_norm z)) ((h _).trans (Complex.abs_im_le_norm z))

lemma lipschitz_proj : LipschitzWith 1 proj := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm_sub,← proj_sub,dist_eq_norm_sub, NNReal.coe_one,one_mul]
  exact norm_proj_le _

lemma lipschitz_chart (t : Torus) : LipschitzWith 1 (chart t) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [chart_apply,chart_apply,dist_add_left]
  exact lipschitz_proj.dist_le_mul _ _


lemma chart_dist (t : Torus) (hr : |z.re - w.re| ≤ 1/2) (hi : |z.im - w.im| ≤ 1/2) :
    dist (chart t z) (chart t w) = max |z.re - w.re| |z.im - w.im| := by
  rw [chart_apply,chart_apply,dist_add_left,dist_eq_norm_sub, ← proj_sub]
  exact norm_proj hr hi

@[simp] lemma chart_target (t : Torus) : (chart t).target = ball t (1/2) := by
  rw [← Patch.image_source,chart_source]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [chart_apply, mem_ball, dist_eq_norm_sub, add_sub_cancel_left,
      norm_proj hz.1.le hz.2.le]
    exact max_lt hz.1 hz.2
  · intro hx
    obtain ⟨z,⟨⟨hr₁,hr₂⟩,hi₁,hi₂⟩,he⟩ :=
      (proj_bij (- (1/2)) (- (1/2))).surjOn (mem_univ (x - t))
    rw [mem_ball,dist_eq_norm_sub,← he,
      norm_proj (abs_le.mpr ⟨hr₁.le, by linarith⟩) (abs_le.mpr ⟨hi₁.le, by linarith⟩)] at hx
    exact ⟨z,max_lt_iff.mp hx,by simp [he]⟩

lemma chart_anti (t : Torus)
    (hr : |z.re - w.re| ≤ 1/2) (hi : |z.im - w.im| ≤ 1/2) :
    dist z w ≤ 2 * dist (chart t z) (chart t w) := by
  rw [chart_dist t hr hi, dist_eq_norm_sub,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (le_max_left ..) (le_max_right ..))

lemma lipschitz_chart_symm (t : Torus) :
    LipschitzOnWith 2 (chart t).symm (closedBall t (1/4)) := by
  have h {x} (hx : x ∈ closedBall t (1/4)) :
      chart t ((chart t).symm x) = x ∧
        |((chart t).symm x).re| ≤ 1/4 ∧ |((chart t).symm x).im| ≤ 1/4 := by
    have ht : x ∈ (chart t).target := by
      rw [chart_target]
      exact closedBall_subset_ball (by norm_num) hx
    have hz := (chart t).map_target ht
    rw [chart_source,mem_box] at hz
    have he := (chart t).right_inv ht
    refine ⟨he,max_le_iff.mp ?_⟩
    rw [← norm_proj hz.1.le hz.2.le]
    rw [← he] at hx
    simpa [dist_eq_norm_sub] using hx
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨ex,hxr,hxi⟩ := h hx
  obtain ⟨ey,hyr,hyi⟩ := h hy
  convert chart_anti t (z:=(chart t).symm x) (w:=(chart t).symm y)
    ((abs_sub ..).trans (by linarith)) ((abs_sub ..).trans (by linarith)) using 1
  rw [ex, ey, NNReal.coe_ofNat]


instance : GoodMetric Torus :=
  goodMetric_of_cover fun t ↦ ⟨chart t, by simp,
    (lipschitz_chart_symm t).lipAt (closedBall_mem_nhds _ (by norm_num)), (lipschitz_chart t).lipAt⟩

lemma volume_univ : volume (univ : Set Torus) = 1 := by
  rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod, UnitAddCircle.measure_univ, mul_one]

lemma probability : IsProbabilityMeasure (volume : Measure Torus) := ⟨volume_univ⟩

lemma mp_proj (a b : ℝ) : MeasurePreserving proj (volume.restrict (square a b)) volume := by
  have h := (UnitAddCircle.measurePreserving_mk a).prod (UnitAddCircle.measurePreserving_mk b)
  rw [Measure.prod_restrict] at h
  exact h.comp (Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_Ioc.prod measurableSet_Ioc))

instance : Measure.IsAddHaarMeasure (volume : Measure Torus) := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma mp_chart_square (t : Torus) (a b : ℝ) :
    MeasurePreserving (chart t) (volume.restrict (square a b)) volume :=
  (measurePreserving_add_left volume t).comp (mp_proj a b)

lemma mp_chart (t : Torus) :
    MeasurePreserving (chart t) (volume.restrict (chart t).source) (volume.restrict (chart t).target) := by
  have h := (mp_chart_square t (- (1/2)) (- (1/2))).restrict_preimage
    (chart t).open_target.measurableSet
  rw [Measure.restrict_restrict (h.measurable (chart t).open_target.measurableSet)] at h
  convert h using 2
  ext z
  constructor
  · intro hz
    exact ⟨(chart t).map_source hz,box_subset hz⟩
  · rintro ⟨ht,hz⟩
    obtain ⟨w,hw,he⟩ := (chart t).bijOn.surjOn ht
    have : w = z := (proj_bij ..).injOn (box_subset hw) hz (add_left_cancel he)
    exact this ▸ hw

end Torus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
