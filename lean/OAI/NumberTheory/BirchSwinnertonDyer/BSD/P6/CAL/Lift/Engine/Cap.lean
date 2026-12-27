module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Stokes

/-!
# Horizontal averages at cusps and truncation bounds.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

variable {ι : Type*} {P : ι → ℍ → ℂ} {f g h : ℍ → ℂ} {t c x : ℝ}

theorem buy (hc : 0 < c) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x^n * Real.exp (-c*x) ≤ C := by
  refine ⟨n.factorial / c^n, by positivity, fun x hx => ?_⟩
  rw [le_div_iff₀ (pow_pos hc _), neg_mul, Real.exp_neg,
    mul_right_comm, ← mul_pow, mul_comm x c,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp _),
    ← div_le_iff₀ (show (0:ℝ) < n.factorial by positivity)]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

theorem rad_cont : Continuous radius :=
  continuous_coe.norm.add (continuous_im.inv₀ fun z => z.im_ne_zero)

theorem rad_nn (z) : 0 ≤ radius z := by unfold radius; have := z.im_pos; positivity

theorem soft_compact (hp : Soft P) {s : Set ℍ} (hs : IsCompact s) :
    ∃ C, ∀ i, ∀ z ∈ s, ‖P i z‖ ≤ C := by
  obtain ⟨R,h⟩ := hp.growth
  obtain ⟨M,b⟩ := hs.exists_bound_of_continuousOn rad_cont.continuousOn
  exact ⟨R M, fun i z hz => (le_abs_self _).trans ((h (i,z)).trans (R.mono (b z hz)))⟩

theorem rad_sl (γ : SL(2,ℤ)) : Poly radius (fun z => radius (γ • z)) :=
  Controlled.poly_radius_smul (γ.mapGL ℝ)

theorem soft_slash (hp : Soft P) (k : ℤ) (γ : SL(2,ℤ)) : Soft (fun i => P i ∣[k] γ) := by
  refine ⟨fun i => slash_cont (hp.continuous i) _ _,?_⟩
  simp only [slash_apply,norm_mul,norm_zpow]
  refine Poly.mul ?_ ((Controlled.poly_denom_zpow (γ.mapGL ℝ) (-k)).comp Prod.snd)
  exact ((rad_sl γ).comp Prod.snd).trans
    (hp.growth.comp (fun w : ι × ℍ => (w.1,γ • w.2)))

theorem rad_cap (hx : x ∈ Icc left right) (ht : 1 ≤ t) :
    2 + radius (pt x t) ≤ 5*t := by
  have t0 : 0 < t := by linarith
  have x1 : |x| ≤ 1/2 := abs_le.mpr hx
  rw [radius,pt_im _ t0,coe_pt _ t0]
  have := norm_add_le (x : ℂ) (ii * (t : ℂ))
  simp [abs_of_pos t0] at this
  linarith [inv_le_one_of_one_le₀ ht]

theorem swift_cap (hf : Continuous f) (hs : Swift f) (n : ℕ) :
    ∃ C : ℝ, ∀ t, 1 ≤ t → ∀ x ∈ Icc left right, t^n * ‖f (pt x t)‖ ≤ C := by
  obtain ⟨c,hc,h⟩ := hs
  obtain ⟨M,hM,H⟩ := h.exists_pos
  obtain ⟨a,ha⟩ := eventually_atTop.mp (eventually_comap.mp H.bound)
  obtain ⟨K,-,k⟩ := buy hc n
  obtain ⟨B,b⟩ := (tile_compact a).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (M*K) (a^n * B), fun t ht x hx => ?_⟩
  have t0 : 0 < t := by linarith
  rcases le_total a t with h|h
  · apply le_max_of_le_left
    have h' := ha t h (pt x t) (pt_im _ t0)
    rw [pt_im _ t0, Real.norm_of_nonneg (Real.exp_pos _).le] at h'
    refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (k t t0.le) hM.le
  · apply le_max_of_le_right
    have a0 := t0.trans_le h
    gcongr
    apply b
    rw [tile_mem_iff,pt_im _ t0,pt_re _ t0]
    exact ⟨hx,(arch_le_one hx).trans ht,h⟩

theorem swift_pair (hp : Soft P) (hf : Continuous f) (hs : Swift f) :
    ∃ C : ℝ, ∀ i t, 1 ≤ t → ‖band t (fun z => f z * P i z)‖ ≤ C/t := by
  obtain ⟨R,h⟩ := hp.growth
  obtain ⟨n,k⟩ := R.power
  obtain ⟨M,b⟩ := swift_cap hf hs (n+1)
  refine ⟨5^n * M, fun i t ht => band_bound (fun x hx => ?_)⟩
  have r := rad_nn (pt x t)
  have h1 : ‖P i (pt x t)‖ ≤ R (radius (pt x t)) := by
    simpa [abs_of_nonneg r] using h (i,pt x t)
  have h2 : ‖P i (pt x t)‖ ≤ (5*t)^n :=
    (h1.trans (k _ r)).trans (pow_le_pow_left₀ (by positivity) (rad_cap hx ht) _)
  have t0 : 0 < t := by linarith
  rw [norm_mul,le_div_iff₀ t0]
  calc
    _ ≤ ‖f (pt x t)‖ * (5*t)^n * t := by gcongr
    _ = 5^n * (t^(n+1) * ‖f (pt x t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (b t ht x hx) (by positivity)

theorem cap_error (hp : Soft P) (hf : Continuous f) (hg : Continuous g)
    (hs : Swift (fun z => f z - g z))
    (m : ℤ) (hv : ∀ γ : SL(2,ℤ), γ ∉ grp → Swift (f ∣[m] γ))
    (k : ℤ) :
    ∃ C, 0 ≤ C ∧ ∀ i t, 1 ≤ t →
      ‖band t (chorus k (fun z => f z * P i z)) - band t (fun z => g z * P i z)‖ ≤ C/t := by
  classical
  obtain ⟨M,hM⟩ := swift_pair hp (hf.sub hg) hs
  let Q := Finset.univ.erase keySlot
  have he (q) (hq : q ∈ Q) :
      ∃ C : ℝ, ∀ i t, 1 ≤ t → ‖band t ((f * P i) ∣[k] shard q)‖ ≤ C/t := by
    have s := hv _ (shard_notMem (Finset.mem_erase.mp hq).1)
    obtain ⟨C,b⟩ := swift_pair (soft_slash hp (k-m) (shard q)) (slash_cont hf _ _) s
    refine ⟨C,fun i t ht => ?_⟩
    rw [show k = m + (k-m) by omega, ModularForm.mul_slash_SL2]
    exact b i t ht
  choose! C b using he
  refine ⟨max (M + ∑ q ∈ Q, C q) 0, le_max_right .., fun i t ht => ?_⟩
  have t0 : 0 < t := by linarith
  have gi := hp.continuous i
  have e (q) : Continuous ((f * P i) ∣[k] shard q) := slash_cont (hf.mul gi) _ _

  apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) t0.le)
  change ‖band t (fun z => ∑ q, ((f * P i) ∣[k] shard q) z) - _‖ ≤ _
  rw [band_sum (fun q _ => e q) t0, ← Finset.add_sum_erase _ _ (Finset.mem_univ keySlot),
    shard_key, SlashAction.slash_one, add_sub_right_comm, add_div]
  apply (norm_add_le ..).trans
  apply add_le_add
  · change ‖band t (fun z => f z * P i z) - _‖ ≤ _
    rw [← band_sub (hf.fun_mul gi) (hg.fun_mul gi) t0]
    simp only [← sub_mul]
    exact hM i t ht
  · rw [Finset.sum_div]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun q hq => b q hq i t ht))

theorem echo_cont (m) : Continuous (echo m) := by
  unfold echo Function.Periodic.qParam
  exact (by fun_prop : Continuous _).inv₀ (fun z => pow_ne_zero _ (Complex.exp_ne_zero _))

theorem pp_cont : Continuous principal :=
  (continuous_const.mul (echo_cont _)).sub (continuous_const.mul (echo_cont _))

theorem pp_band (hf : Continuous f) (ht : 0 < t) :
    band t (fun z => principal z * f z) =
    7 * band t (fun z => echo 5 z * f z) - 3 * band t (fun z => echo 13 z * f z) := by
  simp only [principal,sub_mul,mul_assoc]
  rw [band_sub _ _ ht,band_mul,band_mul]
  all_goals exact continuous_const.mul ((echo_cont _).mul hf)

variable {d : ℂ}

theorem pp_error (hs : Shadow d f h) (hp : Soft P) (k : ℤ) :
    ∃ C, 0 ≤ C ∧ ∀ i t, 1 ≤ t →
      ‖band t (chorus k (fun z => h z * P i z)) - band t (fun z => principal z * P i z)‖ ≤ C/t := by
  refine cap_error hp hs.continuous pp_cont hs.swift 0 (fun γ hγ => ?_) k
  rw [funext (slash_zero h γ)]
  exact hs.cap _ hγ

theorem pp_quiet (hs : Shadow d f h) (hp : Safe P) (k : ℤ) :
    ∃ C, 0 ≤ C ∧ ∀ i t, 1 ≤ t →
      ‖band t (chorus k (fun z => h z * P i z))‖ ≤ C/t := by
  obtain ⟨M,-,H⟩ := pp_error hs hp.toSoft k
  obtain ⟨A,b⟩ := hp.quiet 5 (Or.inl rfl)
  obtain ⟨D,e⟩ := hp.quiet 13 (Or.inr rfl)
  refine ⟨max (M + (7*A + 3*D)) 0, le_max_right .., fun i t ht => ?_⟩
  have t0 : 0 < t := by linarith
  apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) t0.le)
  rw [add_div]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (H i t ht) ?_)
  rw [pp_band (hp.continuous i) t0,le_div_iff₀ t0]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le ..) t0.le).trans ?_
  norm_num [norm_mul]
  linarith [b i t ht,e i t ht]

variable {a b C : ℝ}

theorem ceiling {F : ℝ → ℂ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (h : ∀ t ∈ Ioc a b, ‖F t‖ ≤ C / t^2) :
    ‖∫ t in a..b, F t‖ ≤ C/a := by
  have k : ∀ t ∈ uIcc a b, 0 < t := by
    rw [uIcc_of_le hab]; exact fun t ht => ha.trans_le ht.1
  have l : IntervalIntegrable (fun t => C/t^2) volume a b :=
    (continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
      pow_ne_zero _ (k t ht).ne')).intervalIntegrable
  refine (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall h) l).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C/t) _ l]
  · rw [neg_div,neg_div]
    linarith [div_nonneg hC (ha.trans_le hab).le]
  intro t ht
  simpa using! (hasDerivAt_const t (-C)).div (hasDerivAt_id' t) (k t ht).ne'

theorem div_bound {w : ℂ} (ht : 1 ≤ t) (hC : 0 ≤ C) (h : ‖w‖ ≤ C/t) :
    ‖w / (t : ℂ)^2‖ ≤ C/t^2 := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact div_le_div_of_nonneg_right (h.trans (div_le_self hC ht)) (sq_nonneg _)

theorem uniform_reg {s : Set ι} (hs : Shadow d f h) (hp : Safe (fun i : s => P i)) :
    TendstoUniformlyOn (fun T i => trunc T (fun z => h z * P i z))
      (fun i => reg (fun z => h z * P i z)) atTop s := by
  suffices H : UniformCauchySeqOn (fun T i => trunc T (fun z => h z * P i z)) atTop s from
    H.tendstoUniformlyOn_of_tendsto (fun i hi => (H.cauchy_map hi).le_nhds_lim)
  obtain ⟨C,hC,H⟩ := pp_quiet hs hp 0
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have l : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨N,b⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (l.eventually (gt_mem_nhds hε)))
  refine ⟨N,fun x hx y hy i hi => ?_⟩
  wlog hyx : y ≤ x generalizing x y
  · rw [dist_comm]
    exact this y hy x hx (le_of_not_ge hyx)
  let j : s := ⟨i,hi⟩
  obtain ⟨by1,hy'⟩ := b y hy
  have ct : Continuous (P i) := hp.continuous j
  rw [dist_eq_norm, trunc_diff (hs.continuous.fun_mul ct) by1 hyx]
  refine (ceiling (by linarith) hyx hC (fun t ht => ?_)).trans_lt hy'
  have ht1 := by1.trans ht.1.le
  exact div_bound ht1 hC (H j t ht1)

theorem reg_tendsto (hs : Shadow d f h) (hg : Safe (fun _ : Unit => g)) :
    Tendsto (fun T => trunc T (fun z => h z * g z)) atTop
      (𝓝 (reg (fun z => h z * g z))) :=
  (uniform_reg (P := fun _ : Unit => g) (s := univ) hs (hg.comp (·.val))).tendsto_at (mem_univ ())

theorem spine_int (hf : Continuous f) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => band t f / (t : ℂ)^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  have ht' := ha.trans_le ht.1
  refine ((band_cts hf ht').div (by fun_prop) ?_).continuousWithinAt
  exact pow_ne_zero _ (by exact_mod_cast ht'.ne')

theorem soft_weight (hp : Soft P) (hh : Continuous h) {s : Set ℍ} (hs : IsCompact s) :
    ∃ C, ∀ i, ∀ z ∈ s, ‖h z * P i z‖ ≤ C := by
  obtain ⟨A,p⟩ := soft_compact hp hs
  obtain ⟨B,b⟩ := hs.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨B * A,fun i z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (b _ hz) (p i z hz) (norm_nonneg _) ((norm_nonneg _).trans (b _ hz))

theorem residual (hs : Shadow d f h) (hp : Soft P)
    (r : ι → ℝ → ℂ)
    (hc : ∀ i, ContinuousOn (r i) (Ici 1))
    (he : ∃ C, ∀ i t, 1 ≤ t → ‖band t (fun z => principal z * P i z) - r i t‖ ≤ C) :
    ∃ C, ∀ i T, 1 ≤ T →
      ‖trunc T (fun z => h z * P i z) - ∫ t in (1:ℝ)..T, r i t / (t:ℂ)^2‖ ≤ C := by
  obtain ⟨D,E⟩ := he
  obtain ⟨B,H⟩ := soft_weight hp hs.continuous (islands_compact 1)
  obtain ⟨A,hA,K⟩ := pp_error hs hp 0
  let M := max (A + D) 0
  refine ⟨B * (bucket 1).real univ + M,fun i T hT => ?_⟩
  have ct := hs.continuous.fun_mul (hp.continuous i)
  rw [← sub_add_cancel (trunc T _) (trunc 1 _), trunc_diff ct le_rfl hT,
    add_comm,add_sub_assoc]
  apply (norm_add_le ..).trans
  apply add_le_add
  · exact norm_integral_le_of_norm_le_const ((ae_islands 1).mono (fun z hz => H i z hz))

  · rw [← intervalIntegral.integral_sub (spine_int (chorus_cont ct _) zero_lt_one hT),
        ← div_one M]
    · refine ceiling zero_lt_one hT (le_max_right ..) (fun t ht => ?_)
      rw [← sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine le_max_of_le_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add ?_ (E i t ht.1.le)))
      exact (K i t ht.1.le).trans (div_le_self hA ht.1.le)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      refine ((hc i).mono Icc_subset_Ici_self).div (by fun_prop) (fun t ht => ?_)
      have := (zero_lt_one.trans_le ht.1).ne'
      exact pow_ne_zero _ (by exact_mod_cast this)

theorem safe_bound (hs : Shadow d f h) (hp : Safe P) :
    ∃ C, ∀ i, ‖reg (fun z => h z * P i z)‖ ≤ C := by
  obtain ⟨B,H⟩ := soft_weight hp.toSoft hs.continuous (islands_compact 1)
  obtain ⟨A,hA,K⟩ := pp_quiet hs hp 0
  refine ⟨A/1 + B * (bucket 1).real univ,fun i => ?_⟩
  refine le_of_tendsto ((reg_tendsto hs (hp.comp (fun _ => i))).norm) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  refine (norm_le_norm_sub_add _ (trunc 1 (fun z => h z * P i z))).trans (add_le_add ?_
    (norm_integral_le_of_norm_le_const ((ae_islands 1).mono (fun z hz => H i z hz))))

  rw [trunc_diff (hs.continuous.fun_mul (hp.continuous i)) le_rfl hT]
  exact ceiling zero_lt_one hT hA (fun t ht => div_bound ht.1.le hA (K i t ht.1.le))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
