module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.LocalLog

/-!
Centered cell recovers rank and the local logarithm up to its constant term.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open FP

variable {α : Type} {T : Target} {C : ℝ} {h : ℕ → ℝ} {θ : ℕ → α}
variable (g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss)

/-- Primitive increment from the center c. -/
def inc (t : ℕ × α) (c : Gauss) (r : ℚ) (w : ℂ) :=
  (r:ℂ) * primitive (span t.1) (clear g t c r) w

def rank (t : ℕ × α) : ℤ :=
  round (echo g t 0 (1/t.1) 0).re

def shift (t : ℕ × α) (z : Gauss) : ℂ :=
  let r := 1 / t.1 + |z.re| + |z.im|
  inc g t 0 r (embed z / r)

variable {g}

section
variable [Code α] {β : Type} [Code β] {t : β → ℕ × α}

@[fun_prop] lemma fc_inc {c : β → Gauss} {r : β → ℚ} {w : β → ℂ}
    (hg : F g) (ht : F t) (hc : F c) (hr : F r) (hw : FC w) :
    FC (fun x => inc g (t x) (c x) (r x) (w x)) := by
  unfold inc primitive
  with_reducible_and_instances fun_prop

@[fun_prop] lemma f_rank (hg : F g) (ht : F t) :
    F (fun x => rank g (t x)) := by
  unfold rank
  with_reducible_and_instances fun_prop

@[fun_prop] lemma fc_shift {z : β → Gauss} (hg : F g) (ht : F t) (hz : F z) :
    FC (fun x => shift g (t x) (z x)) := by
  dsimp only [shift]
  with_reducible_and_instances fun_prop

end

def Log (T : Target) (f : ℂ → ℂ) : Prop :=
  Normalized T f ∧ ∀ᶠ z in 𝓝[≠] 0, T.Q z = T.m 0 / z + deriv f z

lemma exists_log (T : Target) : ∃ f, Log T f := by
  obtain ⟨f,h1,h2,h3,h4⟩ := T.local_log 0
  simp only [sub_zero] at h3 h4
  exact ⟨f, ⟨h1,h2,h3⟩, h4⟩

variable {f : ℂ → ℂ}

/-- A fixed small disk works for centered cells of all radii down to 1/b. -/
private lemma central (hf : Log T f) (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      AnalyticOnNhd ℂ f (closedBall 0 R) ∧
      ∀ᶠ b : ℕ in atTop, ∀ r : ℝ, 1/(b:ℝ) ≤ r → r ≤ R →
        Cell T C b 0 r (fun z => deriv f (r*z)) (fun _ : Fin 1 => 0)
          (fun _ => (T.m 0:ℂ)/r) := by
  obtain ⟨D,hD,h⟩ := Metric.mem_nhds_iff.mp
    (hf.1.1.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp
      ((T.eventually_poles 0).and hf.2)))
  have ha : AnalyticOnNhd ℂ f (closedBall 0 (D/2)) :=
    fun _ hz => (h (closedBall_subset_ball (by linarith) hz)).1
  obtain ⟨M,hM⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn ha.deriv.continuousOn
  refine ⟨min 1 (min C (D/4)), by positivity, min_le_left ..,
    ha.mono (closedBall_subset_closedBall (min_le_of_right_le
      (min_le_of_right_le (by linarith)))), ?_⟩
  filter_upwards [grows 2, grows M, grows |T.m 0|] with b hb hM' hm r hr hr'
  obtain ⟨hr1,hrC,hrD⟩ := show r ≤ 1 ∧ r ≤ C ∧ r ≤ D/4 by simpa using hr'
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb]
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
  have hr0 := (one_div_pos.mpr hb0).trans_le hr
  have nr : ‖(r:ℂ)‖ = r := by simpa using abs_of_pos hr0
  obtain ⟨ho1,ho2⟩ := outer_bounds hb
  have small (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (outer b)) :
      (r:ℂ)*z ∈ closedBall (0:ℂ) (D/2) := by
    rw [mem_closedBall,dist_zero_right,norm_mul,nr]
    have hz : ‖z‖ ≤ 2 := le_trans (by simpa using hz) ho2
    exact (mul_le_mul_of_nonneg_left hz hr0.le).trans (by linarith only [hrD])
  have unit (z : ℂ) (hz : ‖z‖ = 1) : ‖(r:ℂ)*z‖ = r := by rw [norm_mul,nr,hz,mul_one]
  constructor
  · rw [abs_of_pos hr0]
    exact hr1.trans hb1
  · intro z hz
    exact (ha.deriv _ (small z hz)).comp (analyticAt_const.mul analyticAt_id)
  · intro z hz
    exact (hM _ (small z hz)).trans (hM'.trans (le_self_pow₀ hb1 (by decide)))
  · intro _
    rw [norm_zero]
    exact inv_nonneg.mpr (one_pos.trans ho1).le
  · simp only [Fin.sum_univ_one, norm_div, nr, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (b:ℝ) / (1/b) := by gcongr
      _ = (b:ℝ)^2 := by field
      _ ≤ _ := by gcongr; decide
  · intro z hz
    rw [zero_add]
    have hmem : (r:ℂ)*z ∈ ball (0:ℂ) D := by
      rw [mem_ball,dist_zero_right,unit z hz]
      linarith only [hrD,hD]
    rw [((h hmem).2 (show (r:ℂ)*z ≠ 0 by rw [← norm_ne_zero_iff,unit z hz]; exact hr0.ne')).2]
    rw [Fin.sum_univ_one, sub_zero]
    ring
  · intro z hz
    rw [zero_add]
    generalize hu : (r:ℂ) * z = u
    have nu : ‖u‖ = r := hu ▸ unit z hz
    constructor
    · exact neg_le.mp ((neg_le_abs _).trans
        ((Complex.abs_re_le_norm u).trans (nu.le.trans hrC)))
    · exact (Complex.abs_im_le_norm u).trans (nu.le.trans hrC)
    · linarith only [nu,hr1,one_le_pow₀ hb1 (n := 3)]
    · intro p hp
      by_cases e : p = 0
      · simpa [e,nu] using hr
      by_contra! hc
      have hp' : dist p 0 < D :=
        (dist_triangle p u 0).trans_lt (by
          rw [dist_zero_right,nu,dist_comm p u]
          linarith only [hc,hr,hrD,hD])
      exact ((h hp').2 e).1 hp

lemma centered (hf : Log T f) (hC : 0 < C) (hp : Pace h)
    (hg : ∀ᶠ b : ℕ in atTop, Reliable g (b, θ b) T C (h b)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ b : ℕ in atTop, rank g (b, θ b) = T.A.rank ∧
      ∀ z : Gauss, ‖embed z‖ ≤ ρ →
        ‖shift g (b, θ b) z - (f (embed z) - f 0)‖ ≤ loss b (h b) 10 := by
  obtain ⟨R,hR,hR1,ha,he⟩ := central hf hC
  have hr : 0 < R/3 := by positivity
  refine ⟨R/3,hr,?_⟩
  filter_upwards [he, hg, shrinking hr 1, grows 2,
    (loss_tendsto hp 10).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with b he hg hb hb2 hl
  have hb0 : (0:ℝ) < b := by linarith only [hb2]
  have hex (r : ℚ) (h₀ : 1/(b:ℝ) ≤ r) (h₁ : (r:ℝ) ≤ R) :=
    hg (c := 0) (r := r) ((map_zero embed).symm ▸ he r h₀ h₁ :
      Cell T C b (embed 0) _ (fun z => deriv f (((r:ℝ):ℂ)*z)) (fun _ : Fin 1 => 0)
        (fun _ => (T.m 0:ℂ)/((r:ℝ):ℂ)))
  constructor
  · let r : ℚ := 1/b
    have rr : (r:ℝ) = 1/b := by simp [r]
    have nr : (r:ℂ) ≠ 0 := by exact_mod_cast (rr.symm ▸ (one_div_pos.mpr hb0)).ne'
    have ks : 0 < span b := by unfold span; norm_cast at hb0; positivity
    have he := (hex r rr.ge (rr.le.trans (by linarith only [hb,hR]))).2 0 ks
    rw [Fin.sum_univ_one,pow_zero,mul_one,Complex.ofReal_ratCast,
      mul_div_cancel₀ _ nr] at he
    have hh := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (he.trans_lt hl))
    rw [Complex.sub_re,Complex.ofReal_re,T.spectrum.center.1] at hh
    rw [rank, round_eq_iff, Int.cast_natCast]
    exact ⟨by linarith only [hh], by linarith only [hh]⟩
  · intro z hz
    let r : ℚ := 1/b + |z.re| + |z.im|
    have rr : (r:ℝ) = 1/b + |(embed z).re| + |(embed z).im| := by simp [r]
    have lo : 1/(b:ℝ) ≤ r := by
      rw [rr, add_assoc]; apply le_add_of_nonneg_right; positivity
    have hi : (r:ℝ) ≤ R := by
      linarith only [rr,hz,hb,Complex.abs_re_le_norm (embed z),Complex.abs_im_le_norm (embed z)]
    have r0 := (one_div_pos.mpr hb0).trans_le lo
    have nr : ‖(r:ℂ)‖ = (r:ℝ) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg r0.le]
    have hw : ‖embed z / (r:ℂ)‖ ≤ 1 := by
      rw [norm_div,nr,div_le_one r0]
      linarith only [rr,one_div_pos.mpr hb0,Complex.norm_le_abs_re_add_abs_im (embed z)]
    have hd (z' : ℂ) (hz' : ‖z'‖ ≤ 1) :
        HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ (deriv f (((r:ℝ):ℂ)*z'))) (0+(r:ℂ)*z') := by
      rw [zero_add, Complex.ofReal_ratCast]
      apply hasFDeriv_mul (ha _ _).differentiableAt.hasDerivAt
      rw [mem_closedBall,dist_zero_right,norm_mul,nr]
      exact (mul_le_of_le_one_right r0.le hz').trans hi
    have h := primitive_bound (ContinuousLinearMap.id ℝ ℂ) (fun _ => le_rfl)
      hd (hex r lo hi).1 hw
    rw [zero_add,mul_div_cancel₀ _ (by exact_mod_cast r0.ne'),nr] at h
    exact h.trans (mul_le_of_le_one_left loss_nonneg (hi.trans hR1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
