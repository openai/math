module

public import OAI.NumberTheory.Langlands.Cyc.Sample
public import OAI.NumberTheory.Langlands.Cyc.Evaluate

/-!
Quantitative continuity of evaluation and contact.
-/

public section
namespace OAI.NumberTheory.Langlands.Cyc

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {a z t : K p} {q : ℝ}

private lemma prod_le {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ 1) (i : ι) :
    ∏ j, f j ≤ f i := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_of_le_one_right (hf _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => hf _) (fun _ _ => h _)

theorem eval_E_close (ha : Good a) (hz : Disk z) (ht : Disk t)
    {N : ℕ} {r : ℝ} (hr : Real.exp (-v a)^(N+1) ≤ r) (h : dist z t ≤ r ^ (p^N)) :
    ‖ev ha.disk (E z) - ev ha.disk (E t)‖ ≤ r := by
  have r0 := (pow_nonneg (Real.exp_pos _).le _).trans hr
  rw [ev_E, ev_E]
  refine (le_max_right (‖(p : Fiber ha.disk)‖^(N+1)) _).trans ?_
  rw [SharpChart.max_norm_sub _ (epsilon ha), fiber_norm_p ha]
  refine max_le hr ?_
  rw [← Nat.cast_pow]
  refine le_trans (Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (le_trans ?_ h) (by positivity)) ?_
  · refine le_trans (prod_le _ (fun _ => norm_nonneg _) (fun _ => unitBall.norm_le_one _) 0) ?_
    rw [Fin.val_zero, pow_zero, one_mul, add_sub_add_left_eq_sub]
    change ‖(clip z).val - (clip t).val‖ ≤ _
    rw [hz.clip_val, ht.clip_val, dist_eq_norm]
  · exact (Real.pow_rpow_inv_natCast r0 (NeZero.ne _)).le

theorem contact_of_E (ha : Good a) (hz : Disk z)
    (h : ‖ev ha.disk (E z) - ev ha.disk (E a)‖ ≤ Real.exp (-q)) :
    Contact q z a := by
  rw [contact_iff_norm hz ha.disk, norm_ev_B ha]
  have hp : NeZero (p-1) := ⟨(nat_psub p).ne'⟩
  refine le_trans (prod_le _ (fun _ => norm_nonneg _) ?_ 0) ?_
  · intro j
    rw [← map_pow, ← map_sub]
    exact ((chart ha.disk).eval _).prop
  · simpa using h

open Filter Topology

lemma Disk.eventually (h : Disk z) : ∀ᶠ y in 𝓝 z, Disk y :=
  (continuous_norm.continuousAt).eventually (gt_mem_nhds h.norm_lt)

lemma continuousAt_eval_E (ha : Good a) (hz : Disk z) :
    ContinuousAt (fun y => ev ha.disk (E y)) z := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨r, hr, hr'⟩ := exists_between hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr ((Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos ha.vpos)))
  have hNr : Real.exp (-v a) ^ (N+1) ≤ r :=
    (pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.vpos.le)) (Nat.le_succ N)).trans hN.le
  filter_upwards [hz.eventually, Metric.closedBall_mem_nhds z (pow_pos hr (p^N))] with y hy d
  rw [dist_eq_norm]
  exact (eval_E_close ha hy hz hNr d).trans_lt hr'

lemma Disk.eventually_contact (ha : Disk a) (q : ℝ) : ∀ᶠ z in 𝓝 a, Contact q z a := by
  by_cases h : a = 0
  · subst a
    filter_upwards [ha.eventually,
      Metric.closedBall_mem_nhds 0 ((scale p).rad_pos q)] with z hz d
    by_cases hz0 : z = 0
    · exact hz0 ▸ Contact.refl _ _
    have g : Good z := ⟨hz, hz0⟩
    refine (g.tall_iff.mpr ((scale p).rad_anti.le_iff_ge.mp ?_)).center
    simpa [g.rad] using Metric.mem_closedBall.mp d
  have g : Good a := ⟨ha, h⟩
  filter_upwards [ha.eventually,
    Metric.tendsto_nhds.mp (continuousAt_eval_E g ha) _ (Real.exp_pos (-q))] with z hz d
  exact contact_of_E g hz (by simpa [dist_eq_norm] using d.le)

theorem exists_near_contact (p : ℕ) [Fact p.Prime] (C : ℝ) :
    ∃ R > (1 : ℝ), ∀ {a z : K p}, Good a → Near (R * v a) z a → Contact (C * v a) z a := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨R, hR⟩ := exists_gt (max 1 (((p : ℝ)-1) * (p^N * C)))
  obtain ⟨hR1, hRp⟩ := max_lt_iff.mp hR
  refine ⟨R, hR1, ?_⟩
  intro a z ha h
  have g := h.good ha (lt_mul_of_one_lt_left ha.vpos hR1)
  refine contact_of_E ha g.disk (eval_E_close ha g.disk ha.disk (N := N) ?_ (h.trans ?_))
  · rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (hN.le.trans (by norm_cast; omega)) ha.vpos.le
  · rw [BLine.Scale.rad, ← Real.exp_nat_mul, Real.exp_le_exp]
    apply (div_le_iff₀ (psub p)).mpr
    change _ ≤ _ * ((p : ℝ)-1)
    rw [Nat.cast_pow, mul_neg, neg_mul, neg_le_neg_iff, ← mul_assoc,
      mul_comm _ ((p : ℝ)-1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hRp.le ha.vpos.le

end OAI.NumberTheory.Langlands.Cyc
