module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Scalar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.FluxProof

/-! # Paint and energy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Config

variable {X : Type} [MetricSpace X] [Surface X] [GoodMetric X]
    [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config X ι) (d e : ι → ℝ)


section
variable [MeasurableSpace X] [BorelSpace X] {v : X → ℝ}

/-- Integration by parts with the paint of d. -/
lemma flux (hv : ∀ x, NiceAt v x)
    (he : ∀ i, ∀ x ∈ (H.hole i).disk, v x = e i) :
    ((dir ℝ).mass (H.paint d + v)).real univ -
      ((dir ℝ).mass (H.paint d)).real univ - ((dir ℝ).mass v).real univ =
      -(2*π) * ∑ᶠ i, e i * H.slope d i := by
  exact H.flux_proof d e hv he

lemma P_eq_dir : H.P d = ((dir ℝ).mass (H.paint d)).real univ := by
  have h := H.flux d (-d) (H.paint_nice (-d)) (fun _ _ ↦ H.paint_disk _ _)
  rw [H.paint_neg, add_neg_cancel,
    dir_eq_of_dist_eq (f:= -H.paint d) (g:= H.paint d) (by simp)] at h
  rw [show (dir ℝ).mass (0:X → ℝ) = 0 from dir_const 0] at h
  simp [finsum_neg_distrib] at h
  unfold P
  linarith

lemma P_add_dir (hv : ∀ x, NiceAt v x)
    (he : ∀ i, ∀ x ∈ (H.hole i).disk, v x = d i) :
    H.P d + ((dir ℝ).mass (v - H.paint d)).real univ = ((dir ℝ).mass v).real univ := by
  have h := H.flux d 0 (v:=v-H.paint d) (fun x ↦ (hv x).sub (H.paint_nice d x))
    (fun i x hi ↦ by rw [Pi.sub_apply,he i x hi,H.paint_disk d i hi]; simp)
  simp [← H.P_eq_dir] at h
  linarith

lemma P_le_dir (hv : ∀ x, NiceAt v x)
    (he : ∀ i, ∀ x ∈ (H.hole i).disk, v x = d i) :
    H.P d ≤ ((dir ℝ).mass v).real univ := by
  rw [← H.P_add_dir d hv he]
  exact le_add_of_nonneg_right measureReal_nonneg

end

lemma P_nonneg : 0 ≤ H.P d := by
  borelize X
  rw [H.P_eq_dir]
  exact measureReal_nonneg

lemma P_add :
    H.P (d+e) - H.P d - H.P e = -(2*π) * ∑ᶠ i, e i * H.slope d i := by
  borelize X
  rw [H.P_eq_dir,H.P_eq_dir,H.P_eq_dir,H.paint_add]
  exact H.flux d e (H.paint_nice e) (fun _ _ ↦ H.paint_disk _ _)


lemma slope_symm :
    ∑ᶠ i, d i * H.slope e i = ∑ᶠ i, e i * H.slope d i := by
  apply mul_left_cancel₀ (show -(2*π) ≠ 0 from neg_ne_zero.mpr (by positivity))
  rw [← H.P_add, ← H.P_add, add_comm]
  ring

lemma sum_slope : ∑ᶠ i, H.slope d i = 0 := by
  simpa using H.slope_symm (fun _ ↦ 1) d

lemma P_sub :
    H.P (d-e) - H.P d - H.P e = 2*π * ∑ᶠ i, e i * H.slope d i := by
  simpa [P_neg,sub_eq_add_neg,finsum_neg_distrib] using H.P_add d (-e)

lemma P_add_sub :
    H.P (d+e) + H.P (d-e) = 2 * (H.P d + H.P e) := by
  linarith [H.P_add d e,H.P_sub d e]

lemma P_add_const (c : ℝ) :
    H.P (fun i ↦ d i + c) = H.P d := by
  change H.P (d + (fun _ ↦ c)) = _
  have h := H.P_add (fun _ ↦ c) d
  rw [add_comm] at h
  simpa [sub_eq_zero] using h

end Config

/-! ## Painting holes with small error -/

private lemma angle : ∃ θ : ℂ → ℝ, LipschitzWith 2 θ ∧
    (∀ z, ‖z‖ ≤ 1 → θ z = π/2) ∧ (∀ z, 2 < ‖z‖ → θ z = 0) := by
  refine ⟨fun z ↦ max 0 (π/2 - 2*max 0 (‖z‖ - 1)), ?_, ?_, ?_⟩
  · simp only [two_mul]
    have h := (LipschitzWith.const 0).max ((lipschitzWith_one_norm (E:=ℂ)).sub (LipschitzWith.const 1))
    simpa [one_add_one_eq_two] using
      (LipschitzWith.const 0).max ((LipschitzWith.const (π/2)).sub (h.add h))
  · intro z hz
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hz),mul_zero,sub_zero,max_eq_right (by positivity)]
  · intro z hz
    exact max_eq_left (by linarith [le_max_right 0 (‖z‖-1), Real.pi_le_four])

variable {X : Type} [MetricSpace X] [Surface X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma patch (c : Chart X) (hc : closedBall 0 2 ⊆ c.source)
    {f : X → ℝ} (hf : ∀ x, NiceAt f x)
    (d b : ℝ) (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → |f (c z) - d| ≤ b) :
    ∃ g, (∀ x, NiceAt g x) ∧ EqOn g f (c '' closedBall 0 2)ᶜ ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → g (c z) = d) ∧
      ((dir ℝ).mass g).real univ ≤ ((dir ℝ).mass f).real univ + 100*b^2 := by
  obtain ⟨θ,hθ,h1,h2⟩ := angle
  have hconf : c.Confined θ (fun _ ↦ 0) (closedBall 0 2) :=
    ⟨hc, isCompact_closedBall .., fun z hz ↦ h2 z (by simpa using hz.2)⟩
  let φ := c.paste θ (fun _ ↦ 0)
  have hφ := hconf.nice (fun _ _ ↦ hθ.lipAt.niceAt) (fun _ ↦ niceAt_const)
  let s := c '' closedBall 0 2
  have hs : MeasurableSet s := hconf.image.measurableSet
  have hm : (dir ℝ).mass φ s ≤ 100 := by
    rw [(dir ℝ).patch _ _ measurableSet_closedBall hc, (dir ℝ).congr measurableSet_closedBall
      (fun _ hz ↦ c.paste_comp_eventually θ _ (hc hz))]
    refine (dir_mass_bound_lip measurableSet_closedBall (fun _ _ ↦ univ_mem) hθ.lipschitzOnWith).trans ?_
    have hp : (NNReal.pi:ℝ≥0∞) ≤ 4 := by
      rw [← ENNReal.coe_ofNat,ENNReal.coe_le_coe,← NNReal.coe_le_coe,NNReal.coe_ofNat]
      exact Real.pi_le_four
    rw [Complex.volume_closedBall]
    refine (mul_le_mul_right (mul_le_mul_right hp _) _).trans ?_
    norm_num
  let g x := Real.cos (φ x) * (f x-d) + d
  have hg x : NiceAt g x :=
    ((hφ x).cos.mul ((hf x).sub niceAt_const)).add niceAt_const
  have he : EqOn g f sᶜ := by
    intro x hx
    have h : φ x = 0 := hconf.eq hx
    simp [g,h]
  refine ⟨g,hg,he,?_,?_⟩
  · intro z hz
    have h : φ (c z) = π/2 :=
      (c.paste_apply θ _ (hc (by simpa using (show ‖z‖ ≤ 2 by linarith)))).trans (h1 z hz)
    simp [g,h]
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (by positivity)),
    ENNReal.ofReal_add measureReal_nonneg (by positivity),
    measureReal_def, ENNReal.ofReal_toReal (dir_mass_lt_top isCompact_univ (fun _ _ ↦ hg _)).ne,
    measureReal_def, ENNReal.ofReal_toReal (dir_mass_lt_top isCompact_univ (fun _ _ ↦ hf _)).ne,
    ← measure_add_measure_compl hs, ← measure_add_measure_compl hs,
    dir_congr hs.compl (fun _ _ ↦ hg _) (fun _ _ ↦ hf _) he,add_right_comm _ _ (ENNReal.ofReal _)]
  refine add_le_add ?_ le_rfl
  have h := dir_cos_bound (f:=fun x ↦ f x-d) (θ:=φ) hs
    (fun _ _ ↦ (hf _).sub niceAt_const) (fun _ _ ↦ hφ _) (D:=b) (by
      rintro _ ⟨z,hz,rfl⟩
      exact hb z (by simpa using hz))
  rw [dir_eq_of_dist_eq (f:=fun x ↦ f x - d) (g:=f) (by simp),
    dir_eq_of_dist_eq (f:=fun x ↦ Real.cos (φ x) * (f x-d)) (g:=g) (by simp [g])] at h
  refine le_self_add.trans (h.trans (add_le_add le_rfl ?_))
  rw [mul_comm 100,ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hm _


lemma Config.P_estimate [ConnectedSpace X] [GoodMetric X]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config X ι) (hr : H.Room 2)
    (d b : ι → ℝ) {f : X → ℝ} (hf : ∀ x, NiceAt f x)
    (hb : ∀ i, ∀ z : ℂ, ‖z‖ ≤ 2 → |f ((H.hole i).map z) - d i| ≤ b i) :
    H.P d ≤ ((dir ℝ).mass f).real univ + 100 * ∑ᶠ i, b i ^ 2 := by
  classical
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  suffices h : ∀ s : Finset ι, ∃ g, (∀ x, NiceAt g x) ∧
      (∀ i ∈ s, ∀ x ∈ (H.hole i).disk, g x = d i) ∧
      (∀ i ∉ s, EqOn g f ((H.hole i).map '' closedBall 0 2)) ∧
      ((dir ℝ).mass g).real univ ≤ ((dir ℝ).mass f).real univ + 100 * ∑ i ∈ s, b i ^ 2 by
    obtain ⟨g,hg,hgd,_,hm⟩ := h Finset.univ
    exact (H.P_le_dir d hg (fun i ↦ hgd i (Finset.mem_univ i))).trans hm
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp,fun _ _ _ _ ↦ rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hgd,he,hm⟩ := ih
    obtain ⟨g',hg',he',hgd',hm'⟩ := patch _ (hr.domain i) hg (d i) (b i) (by
      intro z hz
      rw [he i hi (mem_image_of_mem _ (by simpa using hz))]
      exact hb i z hz)
    refine ⟨g',hg',?_,?_,?_⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨z,hz,rfl⟩ := hx
        exact hgd' z (by simpa using hz)
      · refine (he' ?_).trans (hgd j hj x hx)
        rintro ⟨z,hz,rfl⟩
        exact hr.ne_other (by norm_num) (mem_closedBall_zero_iff.mp hz) (ne_of_mem_of_not_mem hj hi).symm hx
    · intro j hj x hx
      simp only [Finset.mem_insert,not_or] at hj
      exact (he' (disjoint_left.mp (hr.disjoint hj.1) hx)).trans (he j hj.2 hx)
    · rw [Finset.sum_insert hi]
      linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
