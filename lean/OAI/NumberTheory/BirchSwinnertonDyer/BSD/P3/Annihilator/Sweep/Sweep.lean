module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep.Bracket
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The sweep

Split the truncated signal; send its two pieces across |u| ≤ 2L.
Power by unit-width truncation estimates, local linking by smooth bracketing,
end pole separation for L large, eventual coverage of every sufficiently short arc.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep

open P1 P2 P4 Stars Recovery Signal Filter Real smoothTransition Set
open scoped ContDiff Topology

private structure Pair (F : Level) (B : ℝ) where
  w : Window
  v : ℝ → Window
  ink_cut (γ : F.G) (L) : ink γ w - ink γ (v L) = (seam γ).cut L
  r : ℝ
  width : 2*r < B
  pos (t) : 0 < w t → |t| ≤ r
  neg {L} (hl : r ≤ L) (t) : v L t ≠ 0 → |t| ≤ L+1
  z : ℝ
  δ : ℝ
  η : ℝ
  dpos : 0 < δ
  le : δ ≤ B
  epos : 0 < η
  match_on {L} (hl : r ≤ L) (t) (ht : t ∈ Icc z (z+δ)) : η ≤ w t ∧ v L t = 0

private lemma pair (F : Level) {A B : ℝ} (ha : 0 < A) (hb : 2*A < B)
    (tail : ∀ t, A ≤ |t| → signal F t < 0) : Nonempty (Pair F B) := by
  let f (t) := exp (-(t/2)) * signal F t
  have hf : ContDiff ℝ ∞ f := ContDiff.mul (by fun_prop) ((signal_decay F 1).smooth ())
  obtain ⟨z,hz⟩ : ∃ t, 0 < f t := by
    by_contra! h
    have e : 0 < ∫ t, f t := by simpa [f,div_eq_mul_inv,mul_comm] using signal_positive F
    exact e.not_ge (MeasureTheory.integral_nonpos h)
  obtain ⟨η,hη,he⟩ := exists_between hz
  obtain ⟨c,hc,hr⟩ : ∃ c > 0, 2*(A+c) < B := ⟨(B-2*A)/4, by linarith, by linarith⟩
  let k := Window.plateau (-A) A c
  have hk (t) (ht : 0 < f t) : k t = 1 :=
    Window.plateau_one hc (abs_le.mp (le_of_not_gt fun e => ht.not_gt
      (mul_neg_of_pos_of_neg (exp_pos _) (tail t e.le))))
  let g (t) := k t * (η + (f t - η) * smoothTransition (f t/η))
  have heq (t) (ht : η ≤ f t) : g t = f t := by
    unfold g
    rw [one_of_one_le ((one_le_div hη).mpr ht), hk t (hη.trans_le ht)]
    ring
  have hg (t) : max 0 (f t) ≤ g t := by
    rcases le_or_gt (f t) 0 with ht|ht
    · unfold g
      rw [max_eq_left ht,
        zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hη.le), mul_zero, add_zero]
      exact mul_nonneg (k.nonneg _) hη.le
    rw [max_eq_right ht.le]
    rcases le_or_gt η (f t) with he|he
    · rw [heq t he]
    unfold g
    rw [hk t ht, one_mul]
    have hh := mul_le_mul_of_nonpos_left (smoothTransition.le_one (f t/η))
      (sub_nonpos.mpr he.le)
    linarith
  let w : Window := ⟨g, fun t ↦ (le_max_left ..).trans (hg t),
    k.smooth.mul (contDiff_const.add ((hf.sub contDiff_const).mul
      (smoothTransition.contDiff.comp (hf.div_const _)))),
    k.compact.mul_right⟩
  have hw (t) (ht : 0 < w t) : |t| ≤ A+c := by
    have hk : 0 < k t := (k.nonneg t).lt_of_ne' (left_ne_zero_of_mul ht.ne')
    obtain ⟨lo,hi⟩ := (Window.plateau_pos hc).mp hk
    exact abs_le.mpr ⟨by linarith, hi.le⟩
  let v (L) : Window := {
    toFun := fun t => w t - cutoff L t * f t
    nonneg' := fun t => sub_nonneg.mpr (calc
      _ ≤ cutoff L t * w t := mul_le_mul_of_nonneg_left ((le_max_right ..).trans (hg t))
          (cutoff.nonneg ..)
      _ ≤ _ := mul_le_of_le_one_left (w.nonneg _) (cutoff.le_one ..))
    smooth' := w.smooth.sub (((cutoff.decay L).smooth ()).mul hf)
    compact' := w.compact.sub ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ ht => abs_le.mp (cutoff.support ht).le)).mul_right)
  }
  obtain ⟨d,hd,hz⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hf.continuous.tendsto z).eventually (le_mem_nhds he))
  refine ⟨⟨w,v,?_,_,hr,hw,?_,z,min d B,η,lt_min hd (by linarith),min_le_right ..,hη,?_⟩⟩
  · intro γ L
    ext u
    change ink γ w u - ink γ (v L) u = _
    rw [ink_apply, ink_apply, Seam.cut_apply, seam_apply]
    split
    · rw [Spoke.single_eq ‹_›, Spoke.single_eq ‹_›]
      exact sub_sub_cancel ..
    · rw [Spoke.single_ne ‹_›, Spoke.single_ne ‹_›, sub_self, mul_zero]
  · intro L hL t ht
    rcases (w.nonneg t).eq_or_lt with e|h
    · apply le_of_lt (cutoff.support ?_)
      intro h
      exact ht (by change w t - cutoff L t * f t = 0; rw [← e,h,zero_mul,sub_self])
    · linarith [hw t h]
  · intro L hL t ht
    have h : η ≤ f t := hz (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2,min_le_left d B])
    have e : w t = f t := heq _ h
    refine ⟨h.trans_eq e.symm, ?_⟩
    change w t - cutoff L t * f t = _
    rw [cutoff.one ((hw _ (by linarith)).trans hL),one_mul,e,sub_self]

theorem sweeps (F : Level) {A B : ℝ} (ha : 0 < A) (hb : 2*A < B)
    (tail : ∀ t, A ≤ |t| → signal F t < 0) : HasSpines F B := by
  obtain ⟨q⟩ := pair F ha hb tail
  refine ⟨q.δ,q.dpos,q.le,fun γ b => ?_⟩
  have h : ∀ᶠ L in atTop, ∃ s : Spine γ b B, s.l = -(2*L) ∧ s.r = 2*L ∧
      s.p = (send L · q.w) ∧ s.m = (send L · (q.v L)) := by
    filter_upwards [eventually_ge_atTop q.r, eventually_gt_atTop 1, strength γ b] with L hr hl h
    simp_rw [← q.ink_cut γ, ← move_ink] at h
    refine ⟨⟨_,_,by linarith,_,_,?_,fun u hu => (h u (abs_le.mpr hu)).1,
      fun u hu => link _ _ _ _ _ _ (h u (abs_le.mpr hu)).2,?_⟩, rfl,rfl,rfl,rfl⟩
    · intro u _
      refine Spoke.short_single (a := u-q.r) (b := u+q.r) (by linarith [q.width]) ?_
      intro t ht
      rw [send_apply] at ht
      have ht := abs_le.mp (q.pos _ (pos_of_mul_pos_right ht (exp_pos _).le))
      exact ⟨by linarith,by linarith⟩
    · intro t
      simp_rw [send_apply]
      by_contra! ht
      have h₁ := abs_le.mp (q.neg hr _ (right_ne_zero_of_mul ht.1))
      have h₂ := abs_le.mp (q.neg hr _ (right_ne_zero_of_mul ht.2))
      linarith
  obtain ⟨s,hs⟩ := h.choice
  refine ⟨map s atTop, inferInstance, fun w ⟨a,c,hac,hw⟩ => eventually_map.mpr ?_⟩
  obtain ⟨M,hM⟩ := w.upper_bound
  obtain ⟨g,hg⟩ := F.surjective_res γ
  let u := a-q.z
  filter_upwards [hs,eventually_ge_atTop q.r, eventually_ge_atTop |u|,
    (tendsto_exp_atTop.atTop_mul_const q.epos).eventually (eventually_ge_atTop M)]
    with L e hr hu hm
  have int {t} (ht : 0 < w t) : t-u ∈ Icc q.z (q.z+q.δ) := by
    have hw := hw g t (by rwa [Spoke.single_eq hg])
    dsimp [u]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [abs_le] at hu
  refine ⟨u, ?_, fun t => ?_, fun t => ?_⟩
  · rw [e.1,e.2.1]
    exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt (w t) 0 with h|h
    · exact h.trans (((s L).p u).nonneg _)
    rw [e.2.2.1, send_apply]
    exact (hM t).trans (hm.trans (mul_le_mul (exp_le_exp.mpr (by linarith))
      (q.match_on hr _ (int h)).1 q.epos.le (exp_pos _).le))
  · rcases (w.nonneg t).eq_or_lt with h|h
    · exact .inl h.symm
    rw [e.2.2.2, send_apply,(q.match_on hr _ (int h)).2,mul_zero]
    exact .inr rfl

open NumberField

theorem broad (F : Level) : ∃ B > (0:ℝ), HasSpines F B :=
  let ⟨A,h,t⟩ := signal_tail F
  ⟨2*A+1, by positivity, sweeps F h (by linarith) t⟩

theorem narrow (F : Level) (h : F.degree = 2) (hd : |discr F| = 3) :
    HasSpines F (Real.log 3) := by
  refine sweeps F (A := 0.54) (by norm_num) ?_ (signal_sharp F h hd)
  rw [lt_log_iff_exp_lt (by norm_num), show (2:ℝ)*0.54 = 1-(-0.08) by norm_num,
    exp_sub, div_lt_iff₀ (exp_pos _)]
  linarith [exp_one_lt_d9, add_one_le_exp (-0.08)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep
