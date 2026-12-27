module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.LocalLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Ray

/-!
Calibrate at right, integrate horizontal return journey.
The height 5/b avoids even possible poles on the positive real ray.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open FP

def axis (b j : ℕ) : Gauss := ⟨j/b, 5/b⟩

private lemma axisRe (b j : ℕ) : (embed (axis b j)).re = j/(b:ℝ) := by
  simp [axis]

private lemma axisIm (b j : ℕ) : (embed (axis b j)).im = 5/(b:ℝ) := by
  simp [axis]

private lemma axis_succ (b j : ℕ) : embed (axis b (j+1)) = embed (axis b j) + 1/(b:ℂ) := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, axisRe, axisIm]
  · simp [add_div]
  · simp

private lemma axis_start {b : ℕ} (hb : (0:ℝ) < b) :
    ‖embed (axis b 0)‖ = 5/(b:ℝ) := by
  have : embed (axis b 0) = ((5/(b:ℝ):ℝ):ℂ) * Complex.I := by
    apply Complex.ext <;> simp only [axisRe, axisIm] <;> simp
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg (by positivity)

variable {T : Target} {C : ℝ}

private lemma channel (T : Target) :
    ∀ᶠ b : ℕ in atTop, ∀ j, ∀ p ∈ T.poles, 3/(b:ℝ) ≤ dist (embed (axis b j)) p := by
  have he : ∀ᶠ b : ℕ in atTop, ∀ p ∈ closedBall 0 20 ∩ T.poles,
      0 < p.im → 8/(b:ℝ) ≤ p.im := by
    rw [eventually_all_finite (T.spectrum.finite 20)]
    intro p _
    by_cases hp : 0 < p.im
    · filter_upwards [shrinking hp 8] with b hb using fun _ => hb
    · exact .of_forall fun _ h => (hp h).elim
  filter_upwards [he, grows 2, shrinking (δ := 1) one_pos 8] with b he hb hb' j p hp
  have hb0 : (0:ℝ) < b := by linarith only [hb]
  have re : p.re ≤ 1/2 := le_of_not_gt fun h => Set.disjoint_left.mp T.spectrum.avoids hp h
  by_contra! h
  rw [dist_eq_norm_sub] at h
  have r := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  have i := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  rw [Complex.sub_re, axisRe] at r
  rw [Complex.sub_im, axisIm] at i
  have hi : 0 < p.im ∧ p.im < 8/(b:ℝ) := by
    have : 0 < (b:ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv] at i ⊢
    constructor <;> linarith only [this,i]
  have hp' : p ∈ closedBall (0:ℂ) 20 := by
    rw [mem_closedBall, dist_zero_right]
    have hr : |p.re| ≤ 1 := by
      rw [abs_le]
      have : 0 ≤ (j:ℝ)/(b:ℝ) := by positivity
      simp only [div_eq_mul_inv] at r hb' this
      constructor <;> linarith only [this,re,r,hb']
    apply (Complex.norm_le_abs_re_add_abs_im p).trans
    rw [abs_of_pos hi.1]
    linarith only [hr,hi,hb']
  exact (he p ⟨hp',hp⟩ hi.1).not_gt hi.2

private lemma corridor (T : Target) (hC : 0 < C) :
    ∀ᶠ b : ℕ in atTop, ∀ j < b^4, ∀ w : ℂ, ‖w‖ ≤ 2 →
      Near T C b (embed (axis b j) + 1/(b:ℂ) * w) := by
  filter_upwards [channel T, shrinking hC 7, shrinking (δ := 1) one_pos 7, grows 2]
    with b h hC' h1 hb j hj w hw
  have hb0 : (0:ℝ) < b := by linarith only [hb]
  have ip : 0 < (b:ℝ)⁻¹ := by positivity
  have j0 : 0 ≤ j/(b:ℝ) := by positivity
  have dw : ‖1/(b:ℂ) * w‖ ≤ 2/(b:ℝ) := by
    rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
  constructor
  · rw [Complex.add_re,axisRe]
    simp only [div_eq_mul_inv] at hC' dw j0 ⊢
    linarith only [hC',ip,j0,(abs_le.mp ((Complex.abs_re_le_norm _).trans dw)).1]
  · rw [Complex.add_im,axisIm,abs_le]
    simp only [div_eq_mul_inv] at hC' dw ⊢
    constructor <;> linarith only [hC',ip,abs_le.mp ((Complex.abs_im_le_norm _).trans dw)]
  · refine (norm_add_le _ _).trans ((add_le_add (Complex.norm_le_abs_re_add_abs_im _) dw).trans ?_)
    rw [axisRe,axisIm,abs_of_nonneg j0,abs_of_pos (by positivity)]
    have hj' : j/(b:ℝ) ≤ (b:ℝ)^3 := by
      rw [div_le_iff₀ hb0, ← pow_succ]
      exact_mod_cast hj.le
    have : (1:ℝ) ≤ (b:ℝ)^3 := one_le_pow₀ (by linarith only [hb])
    simp only [div_eq_mul_inv] at hj' h1 ⊢
    linarith only [h1,this,hj']
  · intro p hp
    have H := (h j p hp).trans (dist_triangle _ (embed (axis b j) + 1/(b:ℂ)*w) p)
    rw [dist_self_add_right] at H
    simp only [div_eq_mul_inv] at dw H ⊢
    linarith only [H,dw]

private lemma legal (T : Target) (C : ℝ) :
    ∀ᶠ b : ℕ in atTop, ∀ z : ℂ, Near T C b z → z ∉ T.poles ∧ ‖T.Q z‖ ≤ (b:ℝ)^20 := by
  obtain ⟨M,hM,h⟩ := T.Q_bound
  filter_upwards [grows 4, grows M] with b hb hb' z hz
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb]
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
  have hd := one_div_pos.mpr hb0
  constructor
  · intro hp
    exact (hd.trans_le (hz.clear z hp)).ne' (dist_self z)
  have hm : 1+‖z‖ ≤ (b:ℝ)^4 := by
    calc
      _ ≤ 4 * (b:ℝ)^3 := by linarith only [hz.norm,one_le_pow₀ (n := 3) hb1]
      _ ≤ _ := by rw [pow_succ' (n := 3)]; gcongr
  calc
    ‖T.Q z‖ ≤ _ := h z _ hd ((div_le_one hb0).mpr hb1) hz.clear
    _ ≤ (b:ℝ) * ((b:ℝ)^4)^3 / (1/(b:ℝ))^2 := by gcongr
    _ = (b:ℝ)^15 := by field
    _ ≤ _ := by gcongr; decide

variable {α : Type} {h : ℕ → ℝ} {θ : ℕ → α} {g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss}

private lemma along (hC : 0 < C)
    (hg : ∀ᶠ b : ℕ in atTop, Reliable g (b, θ b) T C (h b)) :
    ∀ᶠ b : ℕ in atTop, ∀ j < b^4,
      ‖(inc g (b, θ b) (axis b j) (1/b) 1).re -
        (T.v (embed (axis b (j+1))) - T.v (embed (axis b j)))‖ ≤ loss b (h b) 10 := by
  filter_upwards [hg, corridor T hC, legal T C, grows 2] with b hg hc hl hb j hj
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb]
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
  let r : ℚ := 1/b
  have rc : (r:ℂ) = 1/(b:ℂ) := by simp [r]
  have rn : ‖(r:ℂ)‖ ≤ 1 := by
    rw [rc, norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_one hb0).mpr hb1
  let u (z) := embed (axis b j) + (r:ℂ)*z
  have hu (z) (hz : ‖z‖ ≤ 2) : Near T C b (u z) := by
    unfold u; rw [rc]; exact hc j hj z hz
  have hd (z) (hz : z ∈ closedBall (0:ℂ) (outer b)) : Near T C b (u z) :=
    hu z (le_trans (by simpa using hz) (outer_bounds hb).2)
  have cell : Cell T C b (embed (axis b j)) r (T.Q ∘ u) (fun _ : Fin 0 => 0) (fun _ => 0) := by
    constructor
    · rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_ratCast]
      exact rn.trans hb1
    · intro z hz
      have : AnalyticAt ℂ u z := by unfold u; fun_prop
      exact (T.spectrum.analytic _ (hl _ (hd z hz)).1).comp this
    · exact fun z hz => (hl _ (hd z hz)).2
    · intro i; exact Fin.elim0 i
    · simp
    · simp [u]
    · intro z hz
      rw [Complex.ofReal_ratCast]
      exact hu z (hz.le.trans (by norm_num))
  rw [axis_succ,← rc]
  have h := primitive_bound Complex.reCLM
    (fun z => Complex.abs_re_le_norm z)
    (c := embed (axis b j)) (r := (r:ℂ)) (g := T.Q ∘ u)
    (fun z hz => T.hasFDerivAt (hl _ (hu z (hz.trans (by norm_num)))).1)
    (hg cell).1 (w := 1) (by simp)
  rw [mul_one] at h
  exact h.trans (mul_le_of_le_one_left loss_nonneg rn)

private lemma endpoint (T : Target) (hp : Pace h) :
    ∀ᶠ b : ℕ in atTop, |T.v (embed (axis b (b^4)))| ≤ loss b (h b) 1 := by
  obtain ⟨M,hM⟩ := T.v_bound
  filter_upwards [grows M,grows 2,hp.upper] with b hm hb hu
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb]
  have hb0 : (0:ℝ) < b := one_pos.trans_le hb1
  have hr : (embed (axis b (b^4))).re = (b:ℝ)^3 := by
    rw [axisRe,Nat.cast_pow]
    field
  refine (hM _ (by rw [hr]; exact one_le_pow₀ hb1)).trans ?_
  rw [hr,loss,pow_one]
  gcongr
  nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (b:ℝ))]

private def travel (g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss) (t : ℕ × α) : ℝ :=
  -∑ j ∈ Finset.range (t.1^4), (inc g t (axis t.1 j) (1/t.1) 1).re

private lemma telescope (hC : 0 < C) (hp : Pace h)
    (hg : ∀ᶠ b : ℕ in atTop, Reliable g (b, θ b) T C (h b)) :
    ∀ᶠ b : ℕ in atTop,
      |travel g (b,θ b) - T.v (embed (axis b 0))| ≤ loss b (h b) 15 := by
  filter_upwards [along hC hg, endpoint T hp, grows 2] with b he hend hb
  let s (j) := T.v (embed (axis b j))
  have hh : |-travel g (b, θ b) - (s (b^4) - s 0)| ≤ loss b (h b) 14 := by
    simp only [travel, neg_neg]
    rw [← Finset.sum_range_sub, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    refine (norm_sum_le_of_le _ (n := fun _ => loss b (h b) 10)
      (fun j hj => he j (Finset.mem_range.mp hj))).trans ?_
    simp [loss_add_left]
  have hend : |s (b^4)| ≤ _ := hend
  have hb' := loss_add (x := h b) (d := 14) (d' := 1) (k := 15) hb (by decide)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh, abs_le.mp hend,hb']

private def reply (g : ((ℕ × α) × Gauss × ℚ × ℕ) → Gauss) (t : ℕ × α) (z : Gauss) : ℂ :=
  let vol := travel g t - (rank g t : ℝ)*Real.log (5/(t.1:ℝ)) - (shift g t (axis t.1 0)).re
  (vol:ℂ) + shift g t z

private lemma ac_reply [Code α] (hg : F g) :
    AC (fun x : (ℕ × α) × Gauss => reply g x.1 x.2) := by
  dsimp only [reply, travel, axis]
  with_reducible_and_instances fun_prop

private lemma reply_bound {f : ℂ → ℂ} (hf : Log T f) (hC : 0 < C) (hp : Pace h)
    (hg : ∀ᶠ b : ℕ in atTop, Reliable g (b, θ b) T C (h b)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ b : ℕ in atTop, rank g (b, θ b) = T.A.rank ∧
      ∀ z : Gauss, ‖embed z‖ ≤ ρ →
        ‖reply g (b, θ b) z - f (embed z)‖ ≤ loss b (h b) 17 := by
  obtain ⟨R,hR,hre⟩ := Metric.mem_nhds_iff.mp hf.1.2.2
  obtain ⟨ρ,hρ,he⟩ := centered hf hC hp hg
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [he, telescope hC hp hg, shrinking hρ 5,
    shrinking (show 0 < R/2 by positivity) 5, grows 2] with b he ht hbρ hbR hb
  obtain ⟨hr,hs⟩ := he
  refine ⟨hr,fun z hz => ?_⟩
  let u := axis b 0
  have hu : ‖embed u‖ = 5/(b:ℝ) := axis_start (by linarith only [hb])
  have huR : embed u ∈ ball (0:ℂ) R := by
    rw [mem_ball, dist_zero_right, hu]
    linarith only [hbR,hR]
  let v := (T.A.rank:ℝ)*Real.log (5/(b:ℝ))
  have heq : (f (embed u)).re = T.v (embed u) - v := by
    have e : (f (embed u)).re = _ := hre huR
    rwa [hu,T.spectrum.center.1] at e
  let vol := travel g (b, θ b) - v - (shift g (b, θ b) u).re
  have hv : ‖(vol:ℂ) - f 0‖ ≤ loss b (h b) 16 := by
    have ehd := (Complex.abs_re_le_norm _).trans (hs u (hu.le.trans hbρ))
    rw [Complex.sub_re,Complex.sub_re,heq,hf.1.2.1,Complex.ofReal_re] at ehd
    rw [hf.1.2.1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have :
        vol - T.v 0 = (travel g (b, θ b) - T.v (embed u)) -
          ((shift g (b, θ b) u).re - (T.v (embed u) - v - T.v 0)) := by unfold vol; ring
    rw [this]
    exact (abs_sub _ _).trans ((add_le_add ht ehd).trans (loss_add hb (by decide)))
  simp only [reply, hr, Int.cast_natCast]
  change ‖(vol:ℂ) + _ - _‖ ≤ _
  rw [show (vol:ℂ) + shift g (b, θ b) z - f (embed z) =
    ((vol:ℂ) - f 0) + (shift g (b, θ b) z - (f (embed z) - f 0)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hv (hs z hz)).trans (loss_add hb (by decide)))

theorem center : CenterResult := by
  choose f hf using exists_log
  refine ⟨f,fun T => (hf T).1,?_⟩
  intro α _ a ha
  obtain ⟨g,hg,he⟩ := recorder a ha
  obtain ⟨r,hr,hr'⟩ := ac_reply hg
  refine ⟨rank g,fun x => r (x,x.1.1^4),f_rank hg F.ident,
    by with_reducible_and_instances fun_prop,?_⟩
  intro T C θ h hC hp ha
  obtain ⟨ρ,hρ,he⟩ := reply_bound (hf T) hC hp (he T C θ h hp ha)
  refine ⟨ρ,18,hρ,?_⟩
  filter_upwards [he,grows 2,loss_ulp hp] with b hb hb2 hu
  refine ⟨hb.1,fun z hz => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (reply g (b, θ b) z) _).trans
    ((add_le_add ((hr' ((b, θ b), z) _).trans hu) (hb.2 z hz)).trans
      (loss_add (k := 18) hb2 (by decide)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
