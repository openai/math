module

public import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit
public import OAI.Analysis.Harmonic.CircleMeasure


@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel Real Filter Topology Metric Set
open InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

abbrev disk := closedBall (0 : ℂ) 1
abbrev inside := ball (0 : ℂ) 1

structure SubharmonicData (f : ℂ → ℝ) : Prop where
  usc : UpperSemicontinuousOn f disk
  dsh (z) : z ∈ inside → 0 < f z → ∃ s ∈ 𝓝 z, SubharmonicLimit f s

variable {f g : ℂ → ℝ}

lemma SubharmonicData.compare (h : SubharmonicData f) (cg : ContinuousOn g disk)
    (hg : HarmonicOnNhd g inside) (gn : ∀ z ∈ disk, 0 ≤ g z)
    (le : ∀ z ∈ sphere (0 : ℂ) 1, f z ≤ g z)
    (x) (hx : x ∈ disk) : f x ≤ g x := by
  by_contra! ht
  obtain ⟨ε, p, e⟩ := exists_between (sub_pos.mpr ht)
  let F z := f z + (ε * ‖z‖^2 - g z)
  have usc : UpperSemicontinuousOn F disk :=
    h.usc.add (ContinuousOn.upperSemicontinuousOn (by fun_prop))
  obtain ⟨z, hz, m⟩ := usc.exists_isMaxOn ⟨x,hx⟩ (isCompact_closedBall ..)
  have bad : g z < f z := by
    have : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa [disk] using hz)
    have : F x ≤ F z := m hx
    dsimp [F] at this; nlinarith
  have zi : z ∈ inside := lt_of_le_of_ne hz (fun a => bad.not_ge (le z a))
  obtain ⟨s,hs,d⟩ := h.dsh z zi ((gn z hz).trans_lt bad)
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (isOpen_ball.mem_nhds zi))
  let G w := (g w + (F z + ε * (‖z‖^2 - r^2))) - (2*ε)*⟪z,w⟫
  have hh : HarmonicOnNhd G (closedBall z r) := fun w hw =>
    ((hg w (sub hw).2).add (harmonicAt_const _)).sub

      (HarmonicAt.const_smul (c := 2*ε)
        (analyticAt_id.harmonicAt.comp_CLM (innerSL ℝ z)))
  have a : f z ≤ G z := by
    refine (d.mono (sub.trans inter_subset_left)).le_harmonic (isCompact_closedBall ..)
      hh.continuousOn (hh.mono interior_subset) ?_ z (mem_closedBall_self rp.le)
    rw [frontier_closedBall _ rp.ne']
    intro w hw
    have m' : F w ≤ F z :=
      m (ball_subset_closedBall (sub (sphere_subset_closedBall hw)).2)
    dsimp only [G,F] at m' ⊢
    rw [← hw, dist_comm, dist_eq_norm, norm_sub_sq_real]
    linarith only [m']
  dsimp only [G,F] at a
  rw [real_inner_self_eq_norm_sq] at a
  linarith only [a, mul_pos p (sq_pos_of_pos rp)]

def inflation (x : ℂ) := ((1 - ‖x‖)^2)⁻¹

lemma SubharmonicData.bound (h : SubharmonicData f) (cg : ContinuousOn g (sphere (0 : ℂ) 1))
    (gn : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ g z)
    (le : ∀ z ∈ sphere (0 : ℂ) 1, f z ≤ g z) {x} (hx : x ∈ inside) :
    f x ≤ inflation x * ∫ z : Circle, g z ∂OAI.Analysis.Harmonic.circleMeasure := by
  have hh := OAI.Analysis.Harmonic.poisson.harmonicContOnCl cg
  have c := hh.continuousOn
  rw [closure_ball _ one_ne_zero] at c
  apply (h.compare c hh.harmonicOnNhd ((SubharmonicLimit.const 0).le_poisson one_pos cg gn)
    (fun z hz => (le z hz).trans_eq (OAI.Analysis.Harmonic.poisson.of_sphere hz).symm) x
    (ball_subset_closedBall hx)).trans
  rw [OAI.Analysis.Harmonic.poisson.of_ball hx, OAI.Analysis.Harmonic.avg_eq_integral_one, ← integral_const_mul]
  have rx : ‖x‖ < 1 := by simpa [inside] using hx
  have a (z : Circle) : poissonKernel 0 x z ∈ Icc 0 (inflation x) := by
    rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe]
    refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) rx.le _))
      (sq_nonneg _), ?_⟩
    rw [inflation, ← one_div]
    exact div_le_div₀ zero_le_one (by nlinarith)
      (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith)
        (by simpa using norm_sub_norm_le (z : ℂ) x) _)

  exact integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (a z).1 (gn z z.2))
    (Integrable.const_mul ((show Continuous (fun z : Circle => g z) from cg.domRestrict).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) _)
    (.of_forall fun z => mul_le_mul_of_nonneg_right (a z).2 (gn z z.2))

structure CircleQuotient where
  turn : Circle → Circle
  quotient : IsQuotientMap turn
  measure : MeasurePreserving turn OAI.Analysis.Harmonic.circleMeasure OAI.Analysis.Harmonic.circleMeasure

lemma compare_limit {ι : Type*} (U : Ultrafilter ι) (h : CircleQuotient)
    (f : ι → ℂ → ℝ) (sh : ∀ i, SubharmonicData (f i)) {x} (hx : x ∈ inside) {a}
    (point : Tendsto (fun i => f i x) U (𝓝 a))
    {g : Circle → ℝ} (cg : Continuous g) (gn : ∀ z, 0 ≤ g z)
    (bound : ∀ (θ : ι → Circle) z, Tendsto θ U (𝓝 z) →
      Tendsto (fun i => f i (h.turn (θ i))) U (𝓝 (g z))) :
    a ≤ inflation x * ∫ z, g z ∂OAI.Analysis.Harmonic.circleMeasure := by
  let g' w := limUnder (U : Filter ι) fun i => f i w
  have eq z : g' (h.turn z) = g z := (bound _ z tendsto_const_nhds).limUnder_eq
  have C : Continuous (fun w : Circle => g' w) := h.quotient.continuous_iff.mpr
    (cg.congr fun z => (eq z).symm)
  have mn : (∫ w : Circle, g' w ∂OAI.Analysis.Harmonic.circleMeasure) = ∫ z, g z ∂OAI.Analysis.Harmonic.circleMeasure :=
    calc
      _ = ∫ w : Circle, g' w ∂(circleMeasure.map h.turn) := by rw [h.measure.map_eq]
      _ = _ := by rw [integral_map h.measure.measurable.aemeasurable
        C.aestronglyMeasurable]; simp_rw [eq]
  rw [← mn]

  conv_rhs => arg 2; rw [← add_zero (∫ w : Circle, g' w ∂OAI.Analysis.Harmonic.circleMeasure)]
  apply ge_of_tendsto ((tendsto_const_nhds.add
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with ε (hp : 0 < ε)
  apply le_of_tendsto point
  have e : ∀ᶠ i in (U : Filter ι), ∀ z, f i (h.turn z) ≤ g z + ε := by
    classical
    let θ i := Classical.epsilon fun z => g z + ε < f i (h.turn z)
    let z := limUnder (U : Filter ι) θ
    have t : Tendsto θ U (𝓝 z) := (U.map θ).le_nhds_lim
    filter_upwards [(bound θ z t).eventually_lt
      (((cg.tendsto z).comp t).add_const ε) (by linarith)] with i hi w
    exact le_of_not_gt fun hw => hi.not_gt (Classical.epsilon_spec (show ∃ z, g z + ε < f i (h.turn z) from ⟨w,hw⟩))
  filter_upwards [e] with i hi
  apply ((sh i).bound (g := fun w => g' w + ε) ?_ ?_ ?_ hx).trans
  · rw [integral_add (C.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp
  · exact continuousOn_iff_continuous_domRestrict.mpr (C.add continuous_const)
  · intro w hw
    obtain ⟨z,hz⟩ := h.quotient.surjective ⟨w,hw⟩
    simpa [← eq, hz] using add_nonneg (gn z) hp.le
  · intro w hw
    obtain ⟨z,hz⟩ := h.quotient.surjective ⟨w,hw⟩
    simpa [← eq, hz] using hi z

end OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
