module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.PaintCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Perron

/-! # Solving for harmonic paint; slopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Config

variable {X : Type} [MetricSpace X] [Surface X]
    [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config X ι) (d e : ι → ℝ)


lemma isPaint : H.IsPaint d (H.paint d) := by
  apply Classical.epsilon_spec
  exact H.exists_paint d

lemma paint_continuous : Continuous (H.paint d) := (H.isPaint d).continuous
lemma paint_harm : HarmOn (H.paint d) H.free := (H.isPaint d).harm
lemma paint_disk (i) {x} (hx : x ∈ (H.hole i).disk) : H.paint d x = d i :=
  (H.isPaint d).disk i x hx

lemma paint_seam (x) : NiceAt (H.paint d) x ∧
    ∃ u, HarmAt u x ∧ (∀ᶠ y in 𝓝 x, y ∈ H.outside → H.paint d y = u y) := by
  exact (H.isPaint d).seam x

lemma paint_nice (x) : NiceAt (H.paint d) x := (H.paint_seam d x).1

lemma paint_lipschitz [GoodMetric X] : ∃ C, LipschitzWith C (H.paint d) :=
  lipschitz_compactSpace fun x ↦ (H.paint_nice d x).lipAt


variable {f : X → ℝ}

lemma le_paint_outside (hc : ContinuousOn f H.outside) (hf : SubOn f H.free)
    (h : ∀ i, ∀ x ∈ (H.hole i).edge, f x ≤ d i) :
    ∀ x ∈ H.outside, f x ≤ H.paint d x := by
  have hs := hf.sub (H.paint_harm d)
  intro y hy
  refine sub_nonpos.mp (H.exterior_max (hc.sub (H.paint_continuous d).continuousOn) hs ?_ y hy)
  intro i x hi
  rw [Pi.sub_apply, H.paint_disk d i ((H.hole i).edge_subset hi)]
  exact sub_nonpos.mpr (h i x hi)

lemma le_paint (hc : Continuous f) (hf : SubOn f H.free)
    (h : ∀ i, ∀ x ∈ (H.hole i).disk, f x ≤ d i) :
    f ≤ H.paint d := by
  exact (H.isPaint d).compare hc hf h

lemma paint_mono : Monotone H.paint :=
  fun d e h ↦ H.le_paint e (H.paint_continuous d) (H.paint_harm d).subOn
    fun i _ hi ↦ (H.paint_disk d i hi).trans_le (h i)

lemma paint_eq (hc : Continuous f) (hf : HarmOn f H.free)
    (h : ∀ i, ∀ x ∈ (H.hole i).disk, f x = d i) :
    H.paint d = f :=
  have hf' : H.IsPaint d f := ⟨hc,hf,h⟩
  le_antisymm
    (hf'.compare (H.paint_continuous d) (H.paint_harm d).subOn
      (fun i _ hi ↦ (H.paint_disk d i hi).le))
    (H.le_paint d hc hf.subOn fun i _ hi ↦ (h i _ hi).le)

@[simp] lemma paint_const (c : ℝ) : H.paint (fun _ ↦ c) = fun _ ↦ c :=
  H.paint_eq _ continuous_const harmOn_const fun _ _ _ ↦ rfl

@[simp] lemma paint_zero : H.paint 0 = 0 := H.paint_const 0

lemma paint_add : H.paint (d+e) = H.paint d + H.paint e :=
  H.paint_eq _ ((H.paint_continuous d).add (H.paint_continuous e))
    ((H.paint_harm d).add (H.paint_harm e))
    (fun i _ hi ↦ congrArg₂ _ (H.paint_disk d i hi) (H.paint_disk e i hi))

lemma paint_smul (c : ℝ) : H.paint (c • d) = c • H.paint d :=
  H.paint_eq _ ((H.paint_continuous d).const_smul _) ((H.paint_harm d).smul _)
    fun i _ hi ↦ congrArg _ (H.paint_disk d i hi)

lemma paint_neg : H.paint (-d) = -H.paint d := by simpa using H.paint_smul d (-1)

lemma paint_sub : H.paint (d-e) = H.paint d - H.paint e := by
  rw [sub_eq_add_neg,H.paint_add,H.paint_neg,← sub_eq_add_neg]

lemma paint_nonneg {d : ι → ℝ} (h : 0 ≤ d) : 0 ≤ H.paint d := by
  simpa using H.paint_mono h

def paintLinear : (ι → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun := H.paint
  map_add' := H.paint_add
  map_smul' c d := H.paint_smul d c

open Real (circleAverage)

lemma average_paint_zero (i : ι) :
    circleAverage (H.paint d ∘ (H.hole i).map) 0 1 = d i := by
  rw [Real.circleAverage_congr_sphere (f₂:=fun _ ↦ d i),Real.circleAverage_const]
  rw [abs_one]
  exact fun _ hz ↦ H.paint_disk d i (mem_image_of_mem _ (sphere_subset_closedBall hz))

/-- Annular paint formula, requiring room only around a single hole. -/
lemma average_paint_of {t : ℝ} (ht : 0 ≤ t) (i : ι)
    (h : closedBall 0 (Real.exp t) ⊆ (H.hole i).map.source)
    (hfree : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < Real.exp t → (H.hole i).map z ∈ H.free) :
    circleAverage (H.paint d ∘ (H.hole i).map) 0 (Real.exp t) =
      d i + t * H.slope d i := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [H.average_paint_zero]
  let f := H.paint d ∘ (H.hole i).map
  let B := (circleAverage f 0 (Real.exp t) - d i)/t
  have hb : circleAverage f 0 (Real.exp t) = d i + B * t := by
    unfold B
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  suffices H.slope d i = B by rwa [this,mul_comm]
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hf : HarmOn f {z | dist z 0 ∈ Ioo (Real.exp 0) (Real.exp t)} := by
    intro z hz
    simp at hz
    exact (H.paint_harm d _ (hfree z hz.1 hz.2)).comp
      ((H.hole i).map.holAt (h (mem_closedBall_zero_iff.mpr hz.2.le)))
  have hc : ContinuousOn f {z | dist z 0 ∈ Icc (Real.exp 0) (Real.exp t)} :=
    (H.paint_continuous d).comp_continuousOn
      ((H.hole i).map.continuousOn.mono (fun _ hz ↦ h hz.2))
  rw [hf.annulus hc (by simp [f,H.average_paint_zero]) hb (Ioo_subset_Icc_self hs),
    add_sub_cancel_left, mul_div_cancel_right₀ _ hs.1.ne']

lemma average_paint {t : ℝ} (ht : 0 ≤ t) (h : H.Room (Real.exp t)) (i : ι) :
    circleAverage (H.paint d ∘ (H.hole i).map) 0 (Real.exp t) =
      d i + t * H.slope d i :=
  H.average_paint_of d ht i (h.domain i) fun _ h1 ht ↦ h.free ht.le h1 i


lemma integrable_paint {t : ℝ} (h : H.Room (Real.exp t)) (i : ι) :
    CircleIntegrable (H.paint d ∘ (H.hole i).map) 0 (Real.exp t) :=
  ContinuousOn.circleIntegrable (Real.exp_pos _).le ((H.paint_continuous d).comp_continuousOn
    ((H.hole i).map.continuousOn.mono (sphere_subset_closedBall.trans (h.domain i))))

lemma slope_add : H.slope (d+e) = H.slope d + H.slope e := by
  funext i
  obtain ⟨t,ht,h⟩ := H.exists_room_exp
  have he := H.average_paint (d+e) ht.le h i
  rw [H.paint_add] at he
  change circleAverage (H.paint d ∘ _ + H.paint e ∘ _) 0 _ = _ at he
  rw [Real.circleAverage_add (H.integrable_paint d h i)
    (H.integrable_paint e h i),
    H.average_paint d ht.le h i,H.average_paint e ht.le h i,Pi.add_apply] at he
  rw [Pi.add_apply]
  apply mul_left_cancel₀ ht.ne'
  linarith

lemma slope_smul (c : ℝ) : H.slope (c • d) = c • H.slope d := by
  funext i
  obtain ⟨t,ht,h⟩ := H.exists_room_exp
  have he := H.average_paint (c • d) ht.le h i
  rw [H.paint_smul] at he
  change circleAverage (c • (H.paint d ∘ _)) 0 _ = _ at he
  rw [Real.circleAverage_smul (a:=c) (f:=H.paint d ∘ (H.hole i).map),
    H.average_paint d ht.le h i] at he
  simp only [Pi.smul_apply, smul_eq_mul] at he ⊢
  apply mul_left_cancel₀ ht.ne'
  linarith

def slopeLinear : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := H.slope
  map_add' := H.slope_add
  map_smul' c d := H.slope_smul d c

lemma slope_neg : H.slope (-d) = -H.slope d := H.slopeLinear.map_neg d

lemma slope_sub : H.slope (d-e) = H.slope d - H.slope e := H.slopeLinear.map_sub d e

@[simp] lemma slope_const (c : ℝ) : H.slope (fun _ ↦ c) = 0 := by
  funext i
  obtain ⟨t,ht,h⟩ := H.exists_room_exp
  simpa [Function.comp_def,Real.circleAverage_const,ht.ne'] using (H.average_paint (fun _ ↦ c) ht.le h i).symm

@[simp] lemma slope_zero : H.slope 0 = 0 := H.slope_const 0

variable {d e}

lemma slope_mono (hde : d ≤ e) {i} (he : d i = e i) : H.slope d i ≤ H.slope e i := by
  obtain ⟨t,ht,h⟩ := H.exists_room_exp
  have hb := Real.circleAverage_mono (H.integrable_paint d h i) (H.integrable_paint e h i)
    (fun _ _ ↦ H.paint_mono hde _)
  rwa [H.average_paint d ht.le h i,H.average_paint e ht.le h i,he,add_le_add_iff_left,
    mul_le_mul_iff_right₀ ht] at hb

lemma slope_nonneg (hd : 0 ≤ d) {i} (he : d i = 0) : 0 ≤ H.slope d i := by
  simpa using H.slope_mono hd he.symm

lemma continuous_slope : Continuous H.slope := H.slopeLinear.continuous_of_finiteDimensional


lemma continuous_P : Continuous H.P := by
  let := Fintype.ofFinite ι
  unfold P
  simp_rw [finsum_eq_sum_of_fintype]
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).mul
    ((continuous_apply i).comp H.continuous_slope)))

@[simp] lemma P_const (c : ℝ) : H.P (fun _ ↦ c) = 0 := by simp [P]

@[simp] lemma P_zero : H.P 0 = 0 := H.P_const 0

variable (d)

lemma P_neg : H.P (-d) = H.P d := by simp [P,H.slope_neg]

lemma P_smul (c : ℝ) : H.P (c • d) = c^2 * H.P d := by
  let := Fintype.ofFinite ι
  rw [P,P,H.slope_smul, mul_left_comm (c^2),finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum _ _ (c^2)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end Config
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
