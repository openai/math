module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Ibis.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Quill: disk recovery
-/

@[expose] public noncomputable section

/-!
## Disk inside translated chart
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Chart Set Function Filter
open scoped Topology

private def back := invFunOn phi {t | 0 < t.re}

private lemma back_ok {z} (hz : z ∈ region 0) :
    0 < (back z).re ∧ phi (back z) = z := invFunOn_pos hz

private lemma back_an : AnalyticOnNhd ℂ back (region 0) := by
  have ho := isOpen_region (a := 0) le_rfl
  refine DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_) ho
  obtain ⟨hp,he⟩ := back_ok hz
  have hd := (analyticAt_phi hp).differentiableAt.hasDerivAt
  have h1 : 1 ≤ ‖deriv phi (back z)‖ := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd).norm ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_half 0).mem_nhds (x := back z) hp)] with t (ht : t ≠ back z) ht'
    rw [slope_def_field, norm_div, ← dist_eq_norm, ← dist_eq_norm, one_le_div (dist_pos.mpr ht)]
    exact le_dist_phi ht' hp
  refine (HasDerivAt.of_local_left_inverse ?_ hd
    (norm_pos_iff.mp (zero_lt_one.trans_le h1))
    ((ho.eventually_mem hz).mono fun _ hw => (back_ok hw).2)).differentiableAt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x := 𝓝 z)))
  filter_upwards [ho.mem_nhds hz] with w hw
  simpa only [(back_ok hw).2,he,id_eq] using le_dist_phi (back_ok hw).1 hp

private def cay (t : ℂ) := (t-1)/(t+1)

private lemma cay_ok {t : ℂ} (ht : 0 < t.re) :
    AnalyticAt ℂ cay t ∧ ‖cay t‖ < 1 ∧ Chart.g 1 (cay t) = phi t := by
  have he : t+1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  refine ⟨(analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) he, ?_, ?_⟩
  · rw [cay, norm_div, div_lt_one (by positivity), ← sq_lt_sq₀ (by positivity) (by positivity),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    linarith
  · have h : (1+cay t)/(1-cay t) = t := by
      rw [cay]
      field_simp
      ring_nf
    simp [Chart.g,h]

theorem insert_disk {x c r : ℂ} (h : WithinPlot x c r) :
    ∃ (g : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ Hol g ∧
      (∀ w, ‖w‖ < 1 → ‖g w‖ ≤ ρ) ∧
      (∀ w, ‖w‖ < 1 → affine c r w = traj x true (g w)) := by
  let g := cay ∘ (back ∘ affine (c-x) r)
  let K := Metric.closedBall (0 : ℂ) 1
  have mem {w} (hw : ‖w‖ < 1) : w ∈ K := by simpa [K] using hw.le
  have key (w) (hw : w ∈ K) :
      AnalyticAt ℂ g w ∧ ‖g w‖ < 1 ∧ affine c r w = traj x true (g w) := by
    have hm : affine (c-x) r w ∈ region 0 := by
      apply h
      rw [Metric.mem_closedBall,dist_eq_norm,affine,add_sub_cancel_left,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [K] using hw)
    obtain ⟨ha,hb,he⟩ := cay_ok (back_ok hm).1
    have haf : AnalyticAt ℂ (affine (c-x) r) w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    refine ⟨(ha.comp (back_an _ hm)).comp haf,hb,?_⟩
    change _ = x + Chart.g 1 _
    rw [show g w = cay (back (affine (c-x) r w)) from rfl, he,(back_ok hm).2]
    unfold affine; ring
  have han : AnalyticOnNhd ℂ g K := fun _ hw => (key _ hw).1
  obtain ⟨w,hw,hM⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0,mem (by simp)⟩ han.continuousOn.norm
  obtain ⟨ρ,hρ,hl⟩ := exists_between (key _ hw).2.1
  exact ⟨g,ρ,(norm_nonneg _).trans_lt hρ,hl,fun _ ht => han _ (mem ht),
    fun _ ht => (hM (mem ht)).trans hρ.le, fun _ ht => (key _ (mem ht)).2.2⟩

end BSD.P6.Motion.Ibis

/-!
## Recovering disk jets at precision N
-/

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

private lemma decay {ρ : ℝ} (hρ : 0 < ρ) (hl : ρ < 1) :
    ∃ C : ℝ, ∀ (N : ℕ) (x : ℝ),
      Real.exp x * ρ^(N^2) * (1-ρ)⁻¹ ≤ Real.exp (x+C-N) := by
  let d := -Real.log ρ
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hρ hl)
  refine ⟨d⁻¹ + (1-ρ)⁻¹,fun N x => ?_⟩
  have he : ρ^(N^2) = Real.exp ((N:ℝ)^2 * (-d)) := by
    rw [← Nat.cast_pow, Real.exp_nat_mul, show -d = Real.log ρ by exact neg_neg _, Real.exp_log hρ]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [← mul_le_mul_iff_right₀ hd]
  nlinarith [mul_inv_cancel₀ hd.ne', sq_nonneg (d*(N:ℝ)-1/2)]

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

variable [CostLinear ℝ C]

/-- Geometrically recover jets in weight. -/
theorem recover {φ ψ g : ℂ → ℂ} (hp : Hol φ) (hq : Hol ψ) (hg : Hol g)
    {ρ : ℝ} (hρ : 0 < ρ) (hl : ρ < 1) (hsmall : ∀ w, ‖w‖ < 1 → ‖g w‖ ≤ ρ)
    (he : ∀ w, ‖w‖ < 1 → ψ w = φ (g w))
    {I : Type*} {u a b r w : I → ℝ} {N d : I → ℕ}
    (hN : Moderate u (fun i => N i)) (hd : Moderate u (fun i => d i))
    (ha : Moderate u a) (hb : Moderate u b)
    (hr : Poly u r) (hedge : ∀ i t, t ∈ Set.Icc (a i) (b i) →
      ∀ z, ‖z‖ < 1 → ‖edge φ t z‖ ≤ Real.exp (r i))
    {F : I → Series W W} (hf : PMWeight u a b w F) (s t : ∀ i, JetIx (d i)) :
    Weight u (fun i => w i - N i) (fun i =>
      (show W ⟶ W from quill ψ _ (F i) (s i) (t i)) -
        ∑ k, ∑ l, feed g (s i) (t i) k l •
          (show W ⟶ W from quill φ (N i ^ 2) (F i) k l)) := by
  obtain ⟨C₀,hC⟩ := decay hρ hl
  obtain ⟨P,hP⟩ := hp.halfBound
  obtain ⟨Q,hQ⟩ := hq.halfBound
  refine (Colors.bound (fun i => Colors.sub
    ((colors hq hQ (s i) (t i) (a i) (b i) (hf.isEntire i)).mono (le_max_left _ _))
    ((Colors.sum fun k : JetIx (N i ^ 2) => Colors.sum fun l =>
      (colors hp hP k l _ _ (hf.isEntire i)).smul
        (feed_unit hg (fun z hz => (hsmall z hz).trans hl.le) (s i) (t i) k l)).mono (le_max_right _ _)))
    hf ?_ (r := fun i => r i + C₀ - N i) (by growth_bound) ?_).of_le_add
      (hr.add (Poly.const u C₀)) (fun i => by linarith)
  · simp [JetIx,price]
    growth_bound
  · intro i x hx
    exact (rune_error (hp.edge _) (hedge i x hx) hg hl hsmall (hq.edge _)
      (by intro z hz; rw [edge,edge,he z hz]) _ (s i) (t i)).trans (hC (N i) (r i))

end BSD.P6.Motion.Ibis

end OAI.NumberTheory.BirchSwinnertonDyer
