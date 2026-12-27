module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Laplacian criterion on planar charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


open InnerProductSpace
open scoped Laplacian ContDiff
open Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- directional partial in the plane -/
def Dv (v : ℂ) (f : ℂ → E) (z : ℂ) := fderiv ℝ f z v

section
variable {f g : ℂ → E} {z : ℂ}


lemma Dv_congr (he : f =ᶠ[𝓝 z] g) (v) : Dv v f z = Dv v g z := by
  rw [Dv,Dv,he.fderiv_eq]

lemma Dv_contDiffAt {m n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) (v) (h : m+1 ≤ n) :
    ContDiffAt ℝ m (Dv v f) z :=
  (hf.fderiv_right h).clm_apply contDiffAt_const

lemma Dv_Dv (hf : ContDiffAt ℝ 2 f z) (v w) :
    Dv v (Dv w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd := ((hf.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  unfold Dv
  rw [(hd.clm_apply (hasFDerivAt_const w z)).fderiv]
  simp

lemma laplacian_Dv (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = Dv 1 (Dv 1 f) z + Dv I (Dv I f) z := by
  rw [Dv_Dv hf,Dv_Dv hf,laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

lemma Dv_comp₂ {p : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f (p z)) (hp : ContDiffAt ℝ 2 p z)
    (v) :
    Dv v (Dv v (f ∘ p)) z =
      fderiv ℝ f (p z) (Dv v (Dv v p) z) +
      fderiv ℝ (fderiv ℝ f) (p z) (Dv v p z) (Dv v p z) := by
  have he : Dv v (f ∘ p) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ f (p w) (Dv v p w) := by
    filter_upwards [hp.eventually (by decide),hp.continuousAt.eventually (hf.eventually (by decide))]
      with w hp hf
    rw [Dv,fderiv_comp _ (hf.differentiableAt (by decide)) (hp.differentiableAt (by decide))]
    rfl
  rw [Dv_congr he]
  have hd := ((hf.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hdp := ((Dv_contDiffAt hp v (m:=1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h := ((hd.comp z (hp.differentiableAt (by decide)).hasFDerivAt).clm_apply hdp).fderiv
  simp only [Function.comp_apply] at h
  rw [Dv,h]
  simp [Dv]

lemma Dv_analytic {p : ℂ → ℂ} (hp : AnalyticAt ℂ p z) (v) :
    Dv v p z = v * deriv p z := by
  rw [Dv,(hp.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end
variable {f : ℂ → ℝ} {z : ℂ}

private lemma rotate (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    L a a + L (I*a) (I*a) = ‖a‖^2 * (L 1 1 + L I I) := by
  have he : a = a.re • (1:ℂ) + a.im • I := by apply Complex.ext <;> simp
  have he' : I*a = (-a.im) • (1:ℂ) + a.re • I := by apply Complex.ext <;> simp
  conv_lhs =>
    lhs; rw [he]
  rw [he',← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul]
  ring

lemma laplacian_comp {p : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f (p z)) (hp : AnalyticAt ℂ p z) :
    Δ (f ∘ p) z = ‖deriv p z‖^2 * Δ f (p z) := by
  have hc := hp.harmonicAt.1
  rw [laplacian_Dv (hf.comp z hc),Dv_comp₂ hf hc,Dv_comp₂ hf hc,
    add_add_add_comm,← map_add,← laplacian_Dv hc,hp.harmonicAt.2.eq_of_nhds,
    Pi.zero_apply,map_zero,zero_add,Dv_analytic hp,Dv_analytic hp,one_mul,rotate, laplacian_Dv hf,
    Dv_Dv hf,Dv_Dv hf]

lemma HarmAt.harmonicAt (hf : HarmAt f z) : HarmonicAt f z := by
  obtain ⟨u,hu,he⟩ := hf.exists_analytic
  exact (harmonicAt_congr_nhds he).mpr hu.harmonicAt_re

lemma HarmAt.contDiffAt (hf : HarmAt f z) : ContDiffAt ℝ 2 f z := hf.harmonicAt.1

lemma HarmAt.laplacian (hf : HarmAt f z) : Δ f z = 0 := hf.harmonicAt.2.eq_of_nhds

lemma HarmAt.niceAt {X : Type} [TopologicalSpace X] [Surface X]
    {f : X → ℝ} {x : X} (hf : HarmAt f x) : NiceAt f x := by
  intro p w
  rw [← p.right_inv w] at hf
  have hp := p.holAt (p.map_target w)
  exact ((hf.comp hp).contDiffAt.of_le (by decide : (1:ℕ∞ω) ≤ 2)).lipAt

lemma Dv_hasDeriv {f : ℂ → E} {p : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hf : DifferentiableAt ℝ f (p t)) (hp : HasDerivAt p v t) :
    HasDerivAt (f ∘ p) (Dv v f (p t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t hp

lemma Dv₂_nonpos (hf : ContDiffAt ℝ 2 f z) (hm : IsLocalMax f z) (v) :
    Dv v (Dv v f) z ≤ 0 := by
  by_contra! hpos
  let p (t : ℝ) := z+t • v
  have h0 : p 0 = z := by simp [p]
  rw [← h0] at hf hm hpos
  have hp (t) : HasDerivAt p v t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const v).const_add z)
  have hl := (Dv_hasDeriv ((Dv_contDiffAt hf v (m:=1) le_rfl).differentiableAt one_ne_zero)
    (hp 0)).tendsto_slope_zero_right
  have hd : ∀ᶠ t in 𝓝[>] 0, 0 < Dv v f (p t) := by
    have he : Dv v f (p 0) = 0 := by simp [Dv,hm.fderiv_eq_zero]
    filter_upwards [hl.eventually (lt_mem_nhds hpos),self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    rw [smul_eq_mul,zero_add,Function.comp_apply,Function.comp_apply,he,sub_zero] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (f ∘ p) (Dv v f (p t)) t ∧ f (p t) ≤ f (p 0) := by
    filter_upwards [(hp 0).continuousAt.eventually (hf.eventually (by decide)),
      (hp 0).continuousAt.eventually hm] with t ht he using
      ⟨Dv_hasDeriv (ht.differentiableAt (by decide)) (hp t),he⟩
  obtain ⟨δ,(hδ : 0 < δ),h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd.and (ha.filter_mono nhdsWithin_le_nhds))
  obtain ⟨b,hb,hb'⟩ := exists_between hδ
  have hc (t) (ht : t ∈ Icc 0 b) : HasDerivAt (f ∘ p) (Dv v f (p t)) t := by
    rcases ht.1.eq_or_lt with rfl|ht'
    · exact ha.self_of_nhds.1
    · exact (h ⟨ht',ht.2.trans_lt hb'⟩).2.1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ (fun t ↦ Dv v f (p t)) hb
    (fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt) (fun t ht ↦ hc t (Ioo_subset_Icc_self ht))
  apply (h ⟨ht.1,ht.2.trans hb'⟩).1.not_ge
  rw [he,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h ⟨hb,hb'⟩).2.2) hb.le

lemma laplacian_nonpos (hf : ContDiffAt ℝ 2 f z) (hm : IsLocalMax f z) :
    Δ f z ≤ 0 := by
  rw [laplacian_Dv hf]
  exact add_nonpos (Dv₂_nonpos hf hm _) (Dv₂_nonpos hf hm _)

lemma Dv_sq (v z c : ℂ) :
    Dv v (fun w ↦ ‖w-c‖^2) z = 2 * inner ℝ (z-c) v := by
  have h := ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).norm_sq.fderiv
  simp only [id_eq] at h
  rw [Dv,h]
  simp
  ring

lemma Dv₂_sq (v z c : ℂ) :
    Dv v (Dv v (fun w ↦ ‖w-c‖^2)) z = 2 * ‖v‖^2 := by
  rw [show Dv v _ = fun w ↦ 2 * inner ℝ (w-c) v from funext (fun w ↦ Dv_sq v w c)]
  have h := ((((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).inner ℝ (hasFDerivAt_const v z)).const_mul 2).fderiv
  simp only [id_eq] at h
  rw [Dv,h]
  simp

lemma laplacian_sq (z c : ℂ) :
    Δ (fun w ↦ ‖w-c‖^2) z = 4 := by
  rw [laplacian_Dv, Dv₂_sq, Dv₂_sq]
  · norm_num
  · exact (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ

lemma le_average_of_laplacian {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall c r))
    (hd : ∀ z ∈ ball c r, ContDiffAt ℝ 2 f z)
    (h : ∀ z ∈ ball c r, 0 ≤ Δ f z) :
    f c ≤ Real.circleAverage f c r := by
  have hg := hc.mono sphere_subset_closedBall
  let u z := (Poisson.extend c r f z).re
  rw [← Poisson.center hg hr]
  change _ ≤ u c
  by_contra! hlt
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (sub_pos.mpr hlt) (pow_pos hr 2))
  rw [lt_div_iff₀ (pow_pos hr 2)] at hε'
  let g := (f-u) + ε • fun z ↦ ‖z-c‖^2
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall ..).exists_isMaxOn
    ⟨c,mem_closedBall_self hr.le⟩
    (show ContinuousOn g _ from (hc.sub (Poisson.continuousOn_real hg)).add (by fun_prop))
  have hz' : z ∈ ball c r := by
    refine (mem_closedBall.mp hz).lt_of_ne fun he ↦ ?_
    have e : u z = f z := Poisson.edge f he
    have hm := hm (mem_closedBall_self hr.le)
    simp [g,e,← dist_eq_norm,he] at hm
    linarith
  have hu : HarmAt u z := Poisson.harmonic hg z hz'
  have h1 : ContDiffAt ℝ 2 (f-u) z := (hd z hz').sub hu.contDiffAt
  have hs : ContDiffAt ℝ 2 (fun w ↦ ‖w-c‖^2) z :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have h2 : ContDiffAt ℝ 2 (ε • fun w ↦ ‖w-c‖^2) z := contDiffAt_const.smul hs
  have hl : Δ (f-u + ε • fun w ↦ ‖w-c‖^2) z ≤ 0 := laplacian_nonpos (h1.add h2)
    (hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hz') ball_subset_closedBall))
  rw [h1.laplacian_add h2,(hd z hz').laplacian_sub hu.contDiffAt,hu.laplacian,
    laplacian_smul _ hs,smul_eq_mul,laplacian_sq] at hl
  linarith [h z hz']

lemma subAt_of_laplacian (hd : ContDiffAt ℝ 2 f z) (h : ∀ᶠ w in 𝓝 z, 0 ≤ Δ f w) :
    SubAt f z := by
  filter_upwards [(h.and (hd.eventually (by decide))).eventually_nhds]
    with x he
  refine ⟨he.self_of_nhds.2.continuousAt,?_⟩
  rintro p c hp rfl
  have ha : ∀ᶠ w in 𝓝 c, ContDiffAt ℝ 2 (f ∘ p) w ∧ 0 ≤ Δ (f ∘ p) w := by
    filter_upwards [hp.continuousAt.eventually he,hp.eventually] with w h hp
    have ha := holAt_complex.mp hp
    refine ⟨h.2.comp w ha.harmonicAt.1, ?_⟩
    rw [laplacian_comp h.2 ha]
    exact mul_nonneg (sq_nonneg _) h.1
  filter_upwards [self_mem_nhdsWithin, eventually_disk ha] with r hr h
  exact le_average_of_laplacian (f:=f ∘ p) hr
    (fun w hw ↦ (h w hw).1.continuousAt.continuousWithinAt)
    (fun w hw ↦ (h w (ball_subset_closedBall hw)).1)
    (fun w hw ↦ (h w (ball_subset_closedBall hw)).2)

lemma subOn_of_laplacian {s} (hs : IsOpen s)
    (hd : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    (h : ∀ z ∈ s, 0 ≤ Δ f z) :
    SubOn f s :=
  fun z hz ↦ subAt_of_laplacian (hd z hz) (mem_of_superset (hs.mem_nhds hz) (fun _ ↦ h _))

lemma harmAt_iff : HarmAt f z ↔ HarmonicAt f z := by
  refine ⟨HarmAt.harmonicAt,fun h ↦ ⟨subAt_of_laplacian h.1 ?_,subAt_of_laplacian h.1.neg ?_⟩⟩
  · exact h.2.mono fun _ he ↦ he.ge
  · rw [laplacian_neg]
    exact h.2.mono fun w he ↦ by rw [Pi.neg_apply,he]; simp

section
variable {X Y : Type} [TopologicalSpace X] [Surface X] [TopologicalSpace Y] [Surface Y]
  {F : Y → ℝ} {p : X → Y} {x : X}

lemma ÉtAt.subAt_comp_iff (hp : ÉtAt p x) : SubAt (F ∘ p) x ↔ SubAt F (p x) := by
  refine ⟨?_,fun h ↦ h.comp hp.holAt⟩
  obtain ⟨c,hx,rfl⟩ := hp
  intro h
  rw [← c.left_inv hx] at h
  exact (h.comp (c.symm.holAt (c.map_source hx))).congr
    ((c.right_eventually (c.map_source hx)).mono fun _ ↦ congrArg F)

lemma ÉtAt.harmAt_comp_iff (hp : ÉtAt p x) : HarmAt (F ∘ p) x ↔ HarmAt F (p x) :=
  and_congr hp.subAt_comp_iff (hp.subAt_comp_iff (F:= -F))

lemma subAt_of_plots {y : Y} (h : ∀ᶠ y' in 𝓝 y, ∀ (p : ℂ → Y) z,
    HolAt p z → p z = y' → ContDiffAt ℝ 2 (F ∘ p) z ∧ 0 ≤ Δ (F ∘ p) z) :
    SubAt F y := by
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero y
  rw [← (c.étAt hz).subAt_comp_iff]
  apply subAt_of_laplacian (h.self_of_nhds c 0 (c.holAt hz) rfl).1
  filter_upwards [(c.holAt hz).eventually,(c.continuousAt hz).eventually h] with z hc hz
  exact (hz c z hc rfl).2

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
