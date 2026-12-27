module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# A finite Blaschke + Harnack bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

variable {f g : ℂ → ℂ} {z : ℂ}

/-- Ratio with removable singularities filled in, for analytic functions
when the numerator vanishes at least as much as the denominator (of finite order). -/
def ratio (f g : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[≠] z) (f / g)

theorem ratio_spec (af : AnalyticAt ℂ f z) (ag : AnalyticAt ℂ g z)
    (hle : analyticOrderAt g z ≤ analyticOrderAt f z) (hne : analyticOrderAt g z ≠ ⊤) :
    AnalyticAt ℂ (ratio f g) z ∧ f =ᶠ[𝓝 z] ratio f g * g := by
  have hn := (_root_.ENat.natCast_toNat hne).symm
  obtain ⟨u, au, hu⟩ := (natCast_le_analyticOrderAt af).mp (hn.ge.trans hle)
  obtain ⟨v, av, hv0, hv⟩ := ag.analyticOrderAt_eq_natCast.mp hn
  simp only [smul_eq_mul] at hu hv
  have ar := au.div av hv0
  have he : ratio f g =ᶠ[𝓝 z] u / v := by
    filter_upwards [(hu.and hv).eventually_nhds, ar.eventually_analyticAt] with x hx ax
    apply Tendsto.limUnder_eq
    apply ax.continuousAt.continuousWithinAt.tendsto.congr'
    have : ∀ᶠ y in 𝓝[≠] x, y ≠ z := by
      by_cases ex : x = z
      · exact ex ▸ self_mem_nhdsWithin
      · exact (eventually_ne_nhds ex).filter_mono nhdsWithin_le_nhds
    filter_upwards [hx.filter_mono nhdsWithin_le_nhds, this] with y hy hyz
    simp only [Pi.div_apply, hy.1, hy.2]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hyz))).symm
  refine ⟨ar.congr he.symm, ?_⟩
  filter_upwards [he, hu, hv, av.continuousAt.eventually_ne hv0] with x he hu hv h
  simp only [Pi.mul_apply, he, Pi.div_apply, hu, hv]
  field_simp

namespace Disk

open Metric ComplexConjugate

variable {R : ℝ} {x : ℂ}

private theorem atom (hx : x ∈ ball 0 R) :
    ∃ b : ℂ → ℂ, (∀ z ∈ sphere 0 R, ‖b z‖ = 1) ∧
      ∀ z ∈ closedBall 0 R, AnalyticAt ℂ b z ∧
        analyticOrderAt b z = if z = x then 1 else 0 := by
  let u := fun z => (R : ℂ) / ((R : ℂ)^2 - conj x * z)
  refine ⟨(fun z => z - x) * u, fun z hz => ?_, fun z hz => ?_⟩
  · have : (z - x) * u z = (canonicalFactor R x z)⁻¹ := by
      simp only [u, canonicalFactor_apply, inv_div]
      ring
    rw [Pi.mul_apply, this, norm_inv, norm_canonicalFactor_eval_circle_eq_one hx hz, inv_one]
  rw [mem_ball_zero_iff] at hx
  have hR := (norm_nonneg _).trans_lt hx
  have hn : (R : ℂ)^2 - conj x * z ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_apply_ne norm
    rw [norm_pow, norm_real, Real.norm_of_nonneg hR.le, norm_mul, norm_conj, sq]
    exact (mul_lt_mul_of_pos_right hx hR |>.trans_le' <|
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)).ne'
  have au : AnalyticAt ℂ u z := by unfold u; fun_prop (disch := assumption)
  have am : AnalyticAt ℂ (fun z => z - x) z := by fun_prop
  refine ⟨am.mul au, ?_⟩
  rw [analyticOrderAt_mul am au]
  have un : u z ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hR.ne') hn
  rw [analyticOrderAt_eq_zero.mpr (.inr un), add_zero]
  split_ifs with e
  · subst z
    simp
  · exact analyticOrderAt_eq_zero.mpr (.inr (sub_ne_zero.mpr e))

private theorem product {Z : Set ℂ} (hZ : Z.Finite) (hs : Z ⊆ ball 0 R) (n : ℂ → ℕ) :
    ∃ b : ℂ → ℂ, (∀ z ∈ sphere 0 R, ‖b z‖ = 1) ∧
      ∀ z ∈ closedBall 0 R, AnalyticAt ℂ b z ∧
        analyticOrderAt b z = Z.indicator (fun z => (n z : ℕ∞)) z := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty =>
    refine ⟨fun _ => 1, by simp, fun z _ => ⟨analyticAt_const, ?_⟩⟩
    simp [analyticOrderAt_eq_zero]
  | @insert x Z hx _ ih =>
    obtain ⟨b, bs, ba⟩ := ih ((subset_insert ..).trans hs)
    obtain ⟨a, as', aa⟩ := atom (hs (mem_insert x Z))
    refine ⟨a ^ n x * b, fun z hz => ?_, fun z hz => ?_⟩
    · simp [as' z hz, bs z hz]
    obtain ⟨ab, ob⟩ := ba z hz
    obtain ⟨aa, oa⟩ := aa z hz
    refine ⟨(aa.pow _).mul ab, ?_⟩
    rw [analyticOrderAt_mul (aa.pow _) ab, analyticOrderAt_pow aa, oa, ob]
    split_ifs with e
    · subst z; simp [hx]
    · by_cases ez : z ∈ Z <;> simp [ez, mem_insert_iff, e]

/-- Finite Blaschke decomposition on the disk. -/
theorem factor (af : AnalyticOnNhd ℂ f (closedBall 0 R)) (hx : x ∈ closedBall 0 R)
    (hf : f x ≠ 0) :
    ∃ b u : ℂ → ℂ, AnalyticOnNhd ℂ b (closedBall 0 R) ∧ AnalyticOnNhd ℂ u (closedBall 0 R) ∧
      EqOn f (u * b) (closedBall 0 R) ∧ (∀ z ∈ sphere 0 R, ‖b z‖ = 1) ∧
      (∀ z ∈ ball 0 R, u z ≠ 0) := by
  have hc := (convex_closedBall ..).isConnected ⟨x, hx⟩
  let Z := {z ∈ ball 0 R | f z = 0}
  have hZ : Z.Finite :=
    ((isCompact_closedBall ..).finite_sdiff_of_mem_codiscreteWithin
      (af.preimage_zero_mem_codiscreteWithin hf hx hc)).subset
        fun _ hz => ⟨ball_subset_closedBall hz.1, not_not.mpr hz.2⟩
  obtain ⟨b, hs, hb⟩ := product hZ (fun _ hz => hz.1) (analyticOrderNatAt f)
  have fin (z) (hz : z ∈ closedBall 0 R) : analyticOrderAt f z ≠ ⊤ :=
    af.analyticOrderAt_ne_top_of_isPreconnected hc.2 hx hz
      (by rw [analyticOrderAt_eq_zero.mpr (.inr hf)]; simp)
  have o (z) (hz : z ∈ ball 0 R) : analyticOrderAt b z = analyticOrderAt f z := by
    have h := ball_subset_closedBall hz
    rw [(hb z h).2]
    by_cases e : f z = 0
    · rw [indicator_of_mem (show z ∈ Z from ⟨hz, e⟩)]
      exact _root_.ENat.natCast_toNat (fin z h)
    · rw [indicator_of_notMem (fun (h : z ∈ Z) => e h.2),
        analyticOrderAt_eq_zero.mpr (.inr e)]
  have le (z) (hz : z ∈ closedBall 0 R) : analyticOrderAt b z ≤ analyticOrderAt f z := by
    by_cases e : z ∈ ball 0 R
    · exact (o z e).le
    · rw [(hb z hz).2, indicator_of_notMem (fun (h : z ∈ Z) => e h.1)]
      exact zero_le
  have s (z) (hz : z ∈ closedBall 0 R) :=
    ratio_spec (af z hz) (hb z hz).1 (le z hz) (ne_top_of_le_ne_top (fin z hz) (le z hz))
  refine ⟨b, ratio f b, fun z hz => (hb z hz).1, fun z hz => (s z hz).1,
    fun z hz => (s z hz).2.self_of_nhds, hs, fun z hz => ?_⟩
  have h := ball_subset_closedBall hz
  have e := analyticOrderAt_congr (s z h).2
  rw [analyticOrderAt_mul (s z h).1 (hb z h).1, o z hz] at e
  have eo := ENat.add_left_injective_of_ne_top (fin z h) (e.symm.trans (zero_add _).symm)
  exact (analyticOrderAt_eq_zero.mp eo).resolve_left (not_not.mpr (s z h).1)

open InnerProductSpace Real

variable {d r : ℝ}

private theorem harnack {v : ℂ → ℝ} (hv : HarmonicOnNhd v (closedBall 0 r))
    (hv0 : ∀ y ∈ sphere 0 r, 0 ≤ v y) (hd : d < r) (hx : ‖x‖ ≤ d) (hz : ‖z‖ ≤ d) :
    v z ≤ ((r + d) / (r - d))^2 * v x := by
  have d0 := (norm_nonneg _).trans hx
  have r0 := d0.trans_lt hd
  have xb := mem_ball_zero_iff.mpr (hx.trans_lt hd)
  have zb := mem_ball_zero_iff.mpr (hz.trans_lt hd)
  have ca {w : ℂ} (h : w ∈ ball 0 r) :
      ContinuousOn (re ∘ herglotzRieszKernel 0 w • v) (sphere 0 r) := by
    apply ContinuousOn.smul _ (hv.continuousOn.mono sphere_subset_closedBall)
    apply continuous_re.comp_continuousOn
    rw [herglotzRieszKernel_fun_def]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro y hy
    simp only [sub_zero]
    apply sub_ne_zero.mpr
    rintro rfl
    exact (mem_ball.mp h).ne (mem_sphere.mp hy)
  rw [← hv.circleAverage_re_herglotzRieszKernel_smul zb,
    ← hv.circleAverage_re_herglotzRieszKernel_smul xb,
    ← smul_eq_mul, ← circleAverage_fun_smul]
  apply circleAverage_mono ((ca zb).circleIntegrable r0.le)
  · exact ((ca xb).const_smul (((r + d) / (r - d))^2)).circleIntegrable r0.le
  rw [abs_of_pos r0]
  intro y hy
  simp only [Pi.mul_apply, smul_eq_mul, Function.comp_apply, ← mul_assoc, herglotzRieszKernel_def]
  apply mul_le_mul_of_nonneg_right _ (hv0 y hy)
  refine (re_herglotzRieszKernel_le hy zb).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_re_herglotzRieszKernel hy xb) (sq_nonneg _))
  simp only [sub_zero]
  have := sub_pos.mpr hd
  apply le_trans (b := (r + d) / (r - d))
  · gcongr
  calc
    _ = ((r + d) / (r - d))^2 * ((r - d) / (r + d)) := by field_simp
    _ ≤ _ := by gcongr; linarith

variable {M δ : ℝ}

private theorem max_principle (af : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hs : ∀ y ∈ sphere 0 R, ‖f y‖ ≤ M) (hz : z ∈ closedBall 0 R) : ‖f z‖ ≤ M := by
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall ?_ ?_ (subset_closure hz)
  · apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact af.differentiableOn
  · exact fun y hy => hs y (frontier_closedBall_subset_sphere hy)

theorem bound (hd : d < r) (hr : r < R)
    (af : AnalyticOnNhd ℂ f (closedBall 0 R))
    (ag : AnalyticOnNhd ℂ g (closedBall 0 R))
    (h : ∀ y ∈ sphere 0 R, ‖f y‖ ≤ M ∧ ‖f y * g y‖ ≤ M)
    (hx : ‖x‖ ≤ d) (hp : 0 < δ) (hl : δ ≤ ‖f x‖)
    (hz : ‖z‖ ≤ d) :
    ‖g z‖ ≤ (M / δ) ^ (((r + d) / (r - d))^2) := by
  have xb := mem_closedBall_zero_iff.mpr (hx.trans (hd.trans hr).le)
  obtain ⟨b, u, ab, au, he, hs, hn⟩ := factor af xb (norm_pos_iff.mp (hp.trans_le hl))
  have hb := max_principle ab (fun y hy => (hs y hy).le) xb
  rw [he xb, Pi.mul_apply, norm_mul] at hl
  have hxu := hl.trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  have hu (y) (hy : y ∈ sphere 0 R) : ‖u y‖ ≤ M ∧ ‖u y * g y‖ ≤ M := by
    simpa only [he (sphere_subset_closedBall hy), Pi.mul_apply, norm_mul, hs y hy, mul_one]
      using h y hy
  have hu' (y) (hy : y ∈ closedBall 0 R) :=
    max_principle au (fun y hy => (hu y hy).1) hy
  have m0 := hp.trans_le (hxu.trans (hu' x xb))
  have sub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hr
  let v := fun y => Real.log M - Real.log ‖u y‖
  have harm : HarmonicOnNhd v (closedBall 0 r) :=
    fun y hy => (harmonicAt_const (Real.log M)).sub
      ((au _ (ball_subset_closedBall (sub hy))).harmonicAt_log_norm (hn y (sub hy)))
  have v0 (y) (hy : y ∈ sphere 0 r) : 0 ≤ v y := by
    have hy' := sub (sphere_subset_closedBall hy)
    exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (hn y hy'))
      (hu' y (ball_subset_closedBall hy')))
  have hk := harnack harm v0 hd hx hz
  have zb := sub (mem_closedBall_zero_iff.mpr (hz.trans hd.le))
  have hg := max_principle (au.mul ag) (fun y hy => (hu y hy).2)
    (ball_subset_closedBall zb)
  rw [norm_mul] at hg
  have uz := norm_pos_iff.mpr (hn z zb)
  apply le_trans (le_div_iff₀' uz |>.mpr hg)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_div m0.ne' uz.ne', Real.log_div m0.ne' hp.ne']
  apply hk.trans
  dsimp only [v]; gcongr

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
