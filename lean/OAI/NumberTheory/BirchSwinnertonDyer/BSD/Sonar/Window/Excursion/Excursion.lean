module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Banker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Return.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Phase


set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Excursion

open BSDSpec Abelian BSDSpec.Sonar Windows Cut Return
open Real Filter MeasureTheory Set
open scoped Topology

/-! ## Transfer to short intervals -/

private lemma select {f : ℝ → ℂ} {C a b : ℝ}
    (p : Pays (tile a) 2 f C)
    (le : b ≤ a+1) (gap : C^2 < b-a)
    {P : ℝ → Prop} (ae : ∀ᵐ y ∂volume, P y) :
    ∃ y ∈ Ioc a b, P y ∧ ‖f y‖ ≤ 1 := by
  have q := p.substrip le_rfl le
  by_contra! k
  have len : b-a = ∫ _y, (1:ℝ) ∂strip a b := by
    simp [strip, show 0 ≤ b-a by nlinarith]
  have : IsFiniteMeasure (strip a b) := by unfold strip; infer_instance
  refine gap.not_ge (len.le.trans ((integral_mono_ae (integrable_const _) q.imoment ?_).trans q.moment))
  filter_upwards [strip_mem a b, ae_restrict_of_ae ae] with y hy py
  exact one_le_pow₀ (k y hy py).le

variable {m : ℂ → ℝ} {t : ℝ} {h : Shoal m t}

/-- In an interval long compared with the squared L² tail, a bounded-cost
return of the truncated sum transfers to the phase series itself
somewhere. Can impose additional a.e. conditions there. -/
private lemma transfer {C : ℝ} {n : ℕ} {L D a b : ℝ}
    (pay : ∀ t, Pays (tile t) 2 (fun y => Z m (phase y) - truncated h n y) C)
    (cost : ∀ y, ‖truncated h n (y+L) - truncated h n y‖ ≤ D)
    (le : b ≤ a+1) (gap : (2*C)^2 < b-a)
    {P : ℝ → Prop} (ae : ∀ᵐ y ∂volume, P y) :
    ∃ y ∈ Ioc a b, P y ∧ |Z m (phase (y+L)) - Z m (phase y)| ≤ 1+D := by
  let f y : ℂ := Z m (phase y) - truncated h n y
  change ∀ t, Pays (tile t) 2 f C at pay
  rw [two_mul] at gap
  obtain ⟨y,yI,py,p⟩ := select (((pay _).comp (tile_shift a L)).add (pay a).neg)
    le gap ae
  refine ⟨y,yI,py,?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  have := (norm_add_le _ _).trans (add_le_add p (cost y))
  exact (le_of_eq (by congr 1; unfold f; ring)).trans this

/-! ## Near zero versus translated -/

variable {R F : ℝ → ℝ} {d : ℝ}

/-- Spike bounds for S on either side of zero;
compared to R at late times. -/
private lemma profile (b : Banker h F) (hd : 0 < d)
    (ray : ∀ᵐ y ∂volume, 0 < y →
      h.ocean y = Z m (phase y) + d * log (1 - exp (-y)))
    (rf : Tendsto (R - F) atTop (𝓝 0)) :
    ∃ B Y : ℝ, ∀ L x : ℝ, Y+1 ≤ L → 0 ≤ x → ∀ᵐ y ∂volume,
      |y| ≤ exp (-x) →
      |R (y+L) - Z m (phase (y+L))| ≤ B ∧
      (y < 0 → d*x - B ≤ -Z m (phase y)) ∧
      (0 < y → d*x - B ≤ Z m (phase y)) := by
  obtain ⟨M,e⟩ := b.bdd 1
  have late : Tendsto (fun y => (R y - F y) + d * log (1 - exp (-y))) atTop (𝓝 0) := by
    simpa using rf.add
      (((tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero).log
        (by simp : (1:ℝ) - 0 ≠ 0)).const_mul d)
  obtain ⟨Y, l⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and ((Metric.tendsto_nhds.mp late) 1 one_pos))
  refine ⟨max M 1, Y, fun L x hL hx => ?_⟩
  have eq : ∀ᵐ y ∂volume, 0 < y →
      Z m (phase y) = F y - d * log (1 - exp (-y)) := by
    filter_upwards [b.render, ray] with y p q hy
    exact eq_sub_of_add_eq ((q hy).symm.trans (p hy))
  have short := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have now : ∀ᵐ y ∂volume, 0 < y → y ≤ exp (-x) →
      d*x - max M 1 ≤ Z m (phase y) := by
    filter_upwards [eq] with y ey yp ys
    have v := e y ⟨yp.le, ys.trans short⟩
    have w : log (1-exp (-y)) ≤ -x := by
      rw [log_le_iff_le_exp (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))]
      linarith [add_one_le_exp (-y)]
    rw [ey yp]
    rw [Real.norm_eq_abs] at v
    linarith [le_max_left M 1, neg_le_abs (F y), mul_le_mul_of_nonneg_left w hd.le]
  filter_upwards [now,
    (Measure.measurePreserving_neg _).quasiMeasurePreserving.ae now,
    (measurePreserving_add_right _ L).quasiMeasurePreserving.ae eq] with y plus neg end_ hy
  rw [phase_neg, Z_odd] at neg
  refine ⟨?_, fun yn => neg (by simpa) ((neg_le_abs y).trans hy),
    fun yp => plus yp ((le_abs_self y).trans hy)⟩
  obtain ⟨p,q⟩ := l (y+L) (by linarith [neg_le_abs y])
  rw [end_ p, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [dist_zero_right] at q
  exact q.le.trans (le_max_right _ _)

/-! ## Parameter choice and conclusion -/

private def horizon (t : ℝ) (n : ℕ) : ℝ :=
  n - (2*t+2)*log (n+1)

private lemma pace (t : ℝ) {u : ℝ} (hu : u < 1) :
    Tendsto (fun n => horizon t n - u*n) atTop atTop := by
  let x (n : ℕ) : ℝ := n+1
  have tx : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n => (1-u) - (2*t+2)*(log (x n)/x n)) atTop (𝓝 (1-u)) := by
    simpa only [mul_zero, sub_zero, Function.comp_apply, id_eq] using tendsto_const_nhds (x := 1-u) |>.sub
      (((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tx).const_mul (2*t+2))
  have k := h.pos_mul_atTop (sub_pos.mpr hu) tx
  convert tendsto_atTop_add_const_right _ (u-1) k using 1
  ext n; unfold horizon x
  field_simp
  ring

private lemma gap (C t : ℝ) :
    ∀ᶠ n : ℕ in atTop, (2*(C*((n+1:ℝ)^t*exp (-(n:ℝ)/2))))^2 <
      exp (-horizon t n)/2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(2*C)^2))] with n hn
  have pos : 0 < (n:ℝ)+1 := by positivity
  have sq : exp (-(n:ℝ)/2)^2 = exp (-(n:ℝ)) := by rw [← exp_nat_mul]; push_cast; ring_nf
  have sq' : ((n+1:ℝ)^t)^2 = (n+1:ℝ)^(2*t) := by rw [pow_two, ← rpow_add pos, two_mul]
  have le : 2*(2*C)^2 < ((n:ℝ)+1)^2 := by nlinarith
  rw [mul_pow, mul_pow, mul_pow, sq', sq, horizon, neg_sub, sub_eq_add_neg, exp_add,
    mul_comm (2*t+2), ← rpow_def_of_pos pos, rpow_add pos, rpow_two]
  convert mul_lt_mul_of_pos_right le (show 0 < (n+1:ℝ)^(2*t) * exp (-(n:ℝ)) / 2 from by positivity)
    using 1 <;> first | rfl | ring

theorem excursions {K : Type} [Field K] [NumberField K] {A : Points K}
    (b : Banker h F) (hd : 0 < (gammaDegree A : ℝ))
    (k : Taut m t)
    (hint : ∀ z : ℂ, z.re = 0 → m z ≠ 0 → 1 ≤ |m z|)
    (ray : ∀ᵐ y ∂volume, 0 < y →
      h.ocean y = Z m (phase y) + gammaDegree A * log (1 - exp (-y)))
    (rf : Tendsto (error A - F) atTop (𝓝 0)) :
    Excursions A := by
  intro δ hδ δ1 Y
  let d : ℝ := gammaDegree A
  change 0 < d at hd
  obtain ⟨B,M,pr⟩ := profile b hd ray rf
  have p := sub_pos.mpr δ1
  obtain ⟨v,v1,vδ⟩ := exists_between (show 1 < 1/(1-δ) by rw [lt_div_iff₀ p]; linarith)
  have xt : Tendsto (horizon t) atTop atTop := by simpa using pace t zero_lt_one
  have htend := tendsto_exp_atTop.comp xt
  have ht := h.nonneg
  obtain ⟨C,_,c⟩ := h.fast
  obtain ⟨D,ret⟩ := recurrent h k hint v1
  refine (eventually_const (f := (atTop : Filter ℕ))).mp ?_
  filter_upwards [ret, gap C t,
    (tendsto_exp_neg_atTop_nhds_zero.comp xt).eventually (gt_mem_nhds (half_pos hδ)),
    htend.eventually (eventually_ge_atTop (M+1)),
    htend.eventually (eventually_ge_atTop (Y+2)),
    htend.eventually (eventually_ge_atTop 3),
    xt.eventually (eventually_ge_atTop 0),
    ((pace t ((lt_div_iff₀ p).mp vδ)).const_mul_atTop hd).eventually
      (eventually_ge_atTop (2*B+1+1)),
    (tendsto_const_nhds (x := D) |>.div_atTop tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds one_pos)] with n back g s nM nY n3 x0 big small
  dsimp only [Function.comp_apply] at nM nY n3
  change D / n ≤ 1 at small
  obtain ⟨L,lo,hi,cost⟩ := back (exp (horizon t n)) (exp_pos _)
    (exp_le_exp.mpr (sub_le_self _ (mul_nonneg (by positivity)
      (log_nonneg (by simp)))))
  let r := exp (-horizon t n)
  change r < δ/2 at s
  have rp : 0 < r := exp_pos _
  specialize pr L (horizon t n) (nM.trans lo) x0
  change _ < r/2 at g
  -- Comparison with log-log throughout the short interval.
  have target (y : ℝ) (yl : -r < y) (yh : y ≤ r) :
      (1-δ)*d*log (log (y+L)) ≤ d*horizon t n - (2*B+1+D/n) := by
    have j : 1 < y+L := by linarith
    have l : log (log (y+L)) ≤ v*n :=
      (log_le_iff_le_exp (log_pos j)).mpr
        ((log_le_log (by linarith) (by linarith : y+L ≤ 2*L)).trans hi)
    apply (mul_le_mul_of_nonneg_left l (by positivity)).trans
    linarith only [big,small]
  -- Transfer on each side.
  obtain ⟨y,⟨yl,yh⟩,py,ry⟩ := transfer (a := -r) (b := -r/2)
    (fun y => c y n) cost (by linarith) (by linarith only [g]) pr
  obtain ⟨z,⟨zl,zh⟩,pz,rz⟩ := transfer (a := r/2) (b := r)
    (fun y => c y n) cost (by linarith) (by linarith only [g]) pr
  refine ⟨y+L,z+L,by linarith,by linarith,by linarith,?_,?_⟩
  · obtain ⟨q,nr,_⟩ := py (by change |y| ≤ r; rw [abs_le]; constructor <;> linarith)
    apply (target y yl (by linarith)).trans
    linarith only [(abs_le.mp q).2, (abs_le.mp ry).2, nr (by linarith)]
  · obtain ⟨q,_,nr⟩ := pz (by rw [abs_of_pos (show 0 < z by linarith)]; exact zh)
    apply (target z (by linarith) zh).trans
    linarith only [(abs_le.mp q).1, (abs_le.mp rz).1, nr (by linarith)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Excursion
