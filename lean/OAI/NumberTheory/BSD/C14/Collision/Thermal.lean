module
public import OAI.NumberTheory.ShaFiniteness.Edge.Tiny

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge

namespace OAI.NumberTheory.ShaFiniteness.Edge.Bnd

variable {X : Type*} [Flags X] [LawTheory X] {x y z : X} {r d : ℝ}

/-- Thermal bounds respect contraction of all calls. -/
theorem of_call_le {x' y' : X} (h : Bnd x y r d)
    (k : ∀ s, call x' y' s ≤ call x y s) : Bnd x' y' r d :=
  (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u =>
    mul_le_mul_of_nonneg_left (k _) (exp_pos u).le)

theorem mono_right (h : Bnd x y r d) (hle : z ≤ y) : Bnd x z r d :=
  h.of_call_le fun _ => gap_mono_left hle _

/-- Convexity along simultaneous flag geodesics. -/
theorem on_chord {x' y' : X} (h : Bnd x y r d) (k : Bnd x' y' r d) (u : unitInterval) :
    Bnd (chord x x' u) (chord y y' u) r d := by
  have t := (h.bill.scale (sub_nonneg.mpr u.2.2)).add (k.bill.scale u.2.1)
  rw [← add_mul, sub_add_cancel, one_mul] at t
  refine (bill_iff h.pos).mpr (t.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun s => ?_)
  have hc := mul_le_mul_of_nonneg_left
    (call_chord_le x x' y y' u (r*s+d) (r*s+d)) (exp_pos s).le
  rw [← add_mul, sub_add_cancel, one_mul] at hc
  unfold tent
  linear_combination hc

/-- Lower semicontinuity, using pointwise lower barriers on calls. -/
theorem limit_calls {a b : ℕ → X} (h : ∀ n, Bnd (a n) (b n) r d)
    (k : ∀ s, ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (call x y s)) ∧
      ∀ n, f n ≤ call (a n) (b n) s) :
    Bnd x y r d := by
  have le (s : ℝ) : ENNReal.ofReal (tent x y r d s) ≤
      liminf (fun n => ENNReal.ofReal (tent (a n) (b n) r d s)) atTop := by
    obtain ⟨f, hf, kf⟩ := k (r*s+d)
    rw [tent, ← (ENNReal.tendsto_ofReal (hf.const_mul (exp s))).liminf_eq]
    exact liminf_le_liminf (.of_forall fun n =>
      ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left (kf n) (exp_pos s).le)
  have le' : (∫⁻ s, ENNReal.ofReal (tent x y r d s)) ≤ ENNReal.ofReal r := by
    refine (lintegral_mono le).trans ((lintegral_liminf_le
      (fun _ => (tent_meas ..).ennreal_ofReal)).trans ?_)
    refine liminf_le_of_le (h := fun q hq => ?_)
    obtain ⟨n, hn⟩ := hq.exists
    exact hn.trans (by
      rw [← ofReal_integral_eq_lintegral_ofReal (h n).bill.int
        (.of_forall <| tent_nonneg _ _ _ _)]
      exact ENNReal.ofReal_le_ofReal (h n).bill.bound)
  have hi : Integrable (tent x y r d) :=
    ⟨(tent_meas ..).aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (.of_forall <| tent_nonneg _ _ _ _)).mpr
       (le'.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall <| tent_nonneg _ _ _ _),
    ENNReal.ofReal_le_ofReal_iff (h 0).pos.le] at le'
  exact (bill_iff (h 0).pos).mpr ⟨hi, le'⟩

theorem limit {a b : ℕ → X} (h : ∀ n, Bnd (a n) (b n) r d)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) : Bnd x y r d :=
  limit_calls h fun _ => ⟨_, (continuous_call.tendsto _).comp
    (ha.prodMk_nhds <| hb.prodMk_nhds tendsto_const_nhds), fun _ => le_rfl⟩

private theorem young_exponential (a H : ℝ) :
    exp a ≤ 1 + (exp H / 2) * a^2 + (exp (-H) / 2) * exp (2*a) := by
  have g := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add, add_neg_cancel, exp_zero] at g
  have q : 2 * a * exp a ≤ exp H * a^2 + exp (-H) * (exp a)^2 := by
    rw [← mul_le_mul_iff_right₀ (exp_pos H), mul_add,
      ← mul_assoc _ (exp (-H)), ← exp_add, add_neg_cancel, exp_zero]
    linarith [sq_nonneg (exp H * a - exp a)]
  rw [two_mul, exp_add]
  linarith

/-- Near switches cheap even at tiny temperature, provided an a priori
higher exponential moment and exponentially small distance. -/
theorem switch (hn : rate X = 1) (hr : 0 < r)
    (b : Bnd x y (r/2) d) (hd : dist x y ^ 2 ≤ r^2 * exp (-(d/(r/2)))) :
    Bnd x y r r := by
  let μ := displ x y
  have whole : μ.real Set.univ = 1 := (displ_mass x y).trans hn
  have one : Bill μ (fun _ => 1) 1 :=
    ⟨integrable_const _, by rw [integral_const, whole, one_smul]⟩
  have sq : Bill μ (fun a => a^2) (r^2*exp (-(d/(r/2)))) :=
    ⟨displ_sq x y, by unfold μ; rw [ displ_area]; exact (area_le ..).trans hd⟩
  let H := d/(r/2)
  have b' := (one.add (sq.scale (show 0 ≤ exp H / 2 * (r⁻¹)^2 by positivity))).add
    (Bill.scale b.moment (show 0 ≤ exp (-H) / 2 by positivity))
  refine ⟨hr, (b'.mono (g := fun a => exp (r⁻¹*a)) (by fun_prop) (fun _ => by positivity)
    (fun a => ?_)).weaken ?_⟩
  · exact (young_exponential (r⁻¹*a) H).trans_eq (by
      rw [show 2*(r⁻¹*a) = (r/2)⁻¹*a by ring]
      ring)
  · rw [div_self hr.ne']
    apply le_trans _ (Real.add_one_le_exp 1)
    change 1 + _ * (_ * exp (-H)) + _ * exp H ≤ _
    rw [Real.exp_neg]
    apply le_of_eq
    field_simp
    ring

theorem displ_bounded {s : ℝ} (hx : x ≤ shift y s) (hy : y ≤ shift x s) :
    ∀ᵐ t ∂displ x y, |t| ≤ s := by
  have h := displ_le hx
  rw [← displ_rev] at h
  filter_upwards [ae_of_ae_map (by fun_prop) h, displ_le hy] with t ht ht'
  exact abs_le.mpr ⟨by change -t ≤ s at ht; linarith, ht'⟩

private theorem taylor_le {ε t : ℝ} (he : ε ≤ 1) (ht : |t| ≤ ε) :
    exp t ≤ 1 + t + ((1+ε)/2)*t^2 := by
  have h := abs_le.mp (Real.exp_bound (ht.trans he) (by decide : 0 < 3)) |>.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have a : |t|^3 ≤ t^2 * ε := by
    rw [pow_succ, sq_abs]
    gcongr
  linarith [show 0 ≤ |t|^3 by positivity]

/-- Thermal budget nearly variance/(twice temperature)
when capped uniformly small relative to temperature. -/
theorem small (hn : rate X = 1) (hl : len x = len y) (hr : 0 < r)
    {ε : ℝ} (he0 : 0 ≤ ε) (he : ε ≤ 1)
    (hx : x ≤ shift y (ε*r)) (hy : y ≤ shift x (ε*r)) :
    Bnd x y r ((1+ε)*dist x y ^ 2 / (2*r)) := by
  let b := (1+ε)/2 * (r⁻¹)^2
  let μ := displ x y
  have one : Bill μ (fun _ => 1) 1 :=
    ⟨integrable_const _, by rw [integral_const, show μ.real Set.univ = 1 from
      (displ_mass x y).trans hn, one_smul]⟩
  have lin : Bill μ (fun t => t) 0 := ⟨displ_int _ _, by simp [μ,displ_mean,hl]⟩
  have sq : Bill μ (fun t => t^2) (dist x y ^ 2) :=
    ⟨displ_sq _ _, le_of_eq (displ_second (bt_tight _) (bt_tight _))⟩
  have bg := (one.add (lin.scale (show 0 ≤ r⁻¹ by positivity))).add
    (sq.scale (show 0 ≤ b by unfold b; positivity))
  have le : ∀ᵐ t ∂μ, exp (r⁻¹*t) ≤ 1 + r⁻¹*t + b * t^2 := by
    filter_upwards [displ_bounded hx hy] with t ht
    have : |r⁻¹*t| ≤ ε := by
      rw [← div_eq_inv_mul, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact ht
    exact (taylor_le he this).trans_eq (by rw [mul_pow, ←mul_assoc])
  refine ⟨hr, ⟨bg.int.mono' (by fun_prop) (by simpa using le), ?_⟩⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    bg.int le).trans (bg.bound.trans (le_trans ?_ (add_one_le_exp _)))
  apply le_of_eq
  unfold b
  field_simp
  ring

/-- Coarse subgaussian bound from a signed cap. -/
theorem cap (hn : rate X = 1) (hl : len x = len y) (hr : 0 < r)
    {s : ℝ} (hx : x ≤ shift y s) (hy : y ≤ shift x s) : Bnd x y r (s^2/r) := by
  by_cases hs : s ≤ r
  · refine (small hn hl hr zero_le_one le_rfl
      (hx.trans (shift_le_shift le_rfl (by simpa))) (hy.trans
        (shift_le_shift le_rfl (by simpa)))).weaken ?_
    have : dist x y ^ 2 ≤ s ^ 2 := by
      have ae : ∀ᵐ t ∂displ x y, t^2 ≤ s^2 := (displ_bounded hx hy).mono fun t ht =>
        sq_le_sq.mpr (ht.trans (le_abs_self _))
      rw [←displ_second (bt_tight _) (bt_tight _)]
      exact (integral_mono_ae (displ_sq ..) (integrable_const _) ae).trans_eq (by
        rw [integral_const, displ_mass, hn, one_smul])
    field_simp
    linarith
  · exact (Bnd.of_le hn hr hy).weaken ((le_div_iff₀ hr).mpr (by
      push Not at hs
      nlinarith))

omit [LawTheory X] in
theorem scale {t : ℝ} (ht : 0 < t) (h : Bnd x y r d) :
    Bnd (dil t x) (dil t y) (t*r) (t*d) := by
  refine ⟨mul_pos ht h.pos, moment_dil ht.le ?_⟩
  rw [show (t*r)⁻¹*t = r⁻¹ by field_simp, mul_div_mul_left _ _ ht.ne']
  exact h.moment

/-- Two-sided thermal bounds also bound size. -/
theorem sq_bound (h : Bnd x y 1 d) (k : Bnd y x 1 d) :
    dist x y ^ 2 ≤ 4 * exp d := by
  let μ := displ x y
  have h1 : Bill μ (fun t => exp t) (exp d) := by simpa [Moment] using h.moment
  have h2 : Bill μ (fun t => exp (-t)) (exp d) := by simpa [Moment] using k.reverse
  have k := (h1.add h2).scale (show (0:ℝ) ≤ 2 by norm_num)
  rw [←displ_second (bt_tight _) (bt_tight _)]
  refine (integral_mono (displ_sq ..) k.int ?_).trans (k.bound.trans_eq (by ring))
  intro t
  change t^2 ≤ 2 * (exp t + exp (-t))
  have h3 := Real.pow_div_factorial_le_exp _ (abs_nonneg t) 2
  norm_num [Nat.factorial,sq_abs] at h3
  rcases abs_choice t with e|e <;> rw [e] at h3 <;> linarith [exp_pos t, exp_pos (-t)]

open scoped BigOperators
variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem billAvg {μ : Measure ℝ} {f : ι → ℝ → ℝ} {a : ℝ}
    (h : ∀ i, Bill μ (f i) a) : Bill μ (fun s => 𝔼 i, f i s) a := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  refine ((Bill.sum h).scale (by positivity)).weaken ?_
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀]
  positivity

theorem of_avg_calls {u v : ι → X} (h : ∀ s, call x y s ≤ 𝔼 i, call (u i) (v i) s)
    (b : ∀ i, Bnd (u i) (v i) r d) : Bnd x y r d := by
  refine (bill_iff (b (Classical.arbitrary ι)).pos).mpr
    ((billAvg (fun i => (b i).bill)).mono (tent_meas ..) (tent_nonneg _ _ _ _) fun s => ?_)
  unfold tent
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (h _) (exp_pos s).le

theorem sqdist_le_of_avg_calls {u v : ι → X} (h : ∀ s, call x y s ≤ 𝔼 i, call (u i) (v i) s)
    (k : ∀ s, call y x s ≤ 𝔼 i, call (v i) (u i) s)
    (b : ∀ i, dist (u i) (v i) ^ 2 ≤ d) :
    dist x y ^ 2 ≤ d := by
  have t (i) : Bill (volume.restrict (Set.Ioi 0))
      (fun s => call (u i) (v i) s + call (v i) (u i) s) (d/2) := by
    refine ⟨Integrable.add (integrableOn_call ..) (integrableOn_call ..), ?_⟩
    have hb := b i
    rw [← area_eq (bt_tight _) (bt_tight _), area] at hb
    linarith
  have ha := billAvg t
  rw [←area_eq (bt_tight _) (bt_tight _), area, mul_comm, ←le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (integral_mono (Integrable.add (integrableOn_call ..) (integrableOn_call ..))
    ha.int (fun s => ?_)).trans ha.bound
  simp only [Pi.add_apply, Finset.expect_add_distrib]
  exact add_le_add (h _) (k _)

end OAI.NumberTheory.ShaFiniteness.Edge.Bnd

namespace OAI.NumberTheory.BSD.C14.Collision

variable {X : Type*} [Flags X]

/-- Bidirectional coarse subgaussian estimate on the displacement from x to y. -/
structure Envelope (x y : X) (v : ℝ) : Prop where
  up : ∀ {r}, 0 < r → Bnd x y r (v/r)
  down : ∀ {r}, 0 < r → Bnd y x r (v/r)

variable [LawTheory X] {x y : X} {v : ℝ}

theorem Envelope.cap (hn : rate X = 1) (hl : len x = len y) {s : ℝ}
    (hx : x ≤ shift y s) (hy : y ≤ shift x s) : Envelope x y (s^2) :=
  ⟨fun hr => Bnd.cap hn hl hr hx hy, fun hr => Bnd.cap hn hl.symm hr hy hx⟩

theorem Envelope.along {x' y' : X} (h : Envelope x y v) (k : Envelope x' y' v)
    (u : unitInterval) :
    Envelope (chord x x' u) (chord y y' u) v :=
  ⟨fun hr => (h.up hr).on_chord (k.up hr) _, fun hr => (h.down hr).on_chord (k.down hr) _⟩

omit [LawTheory X] in
theorem Envelope.scaled (h : Envelope x y v) {t : ℝ} (ht : 0 < t) :
    Envelope (dil t x) (dil t y) (t^2*v) := by
  have rw₁ (r : ℝ) : t * (r / t) = r := by field_simp
  have rw₂ (r : ℝ) : t * (v / (r/t)) = t^2*v / r := by rw [div_div_eq_mul_div]; ring
  exact ⟨fun hr => by simpa [rw₁,rw₂] using (h.up (div_pos hr ht)).scale ht,
    fun hr => by simpa [rw₁,rw₂] using (h.down (div_pos hr ht)).scale ht⟩

theorem Envelope.limit {a b : ℕ → X} (h : ∀ n, Envelope (a n) (b n) v)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) : Envelope x y v :=
  ⟨fun hr => Bnd.limit (fun n => (h n).up hr) ha hb,
   fun hr => Bnd.limit (fun n => (h n).down hr) hb ha⟩

end OAI.NumberTheory.BSD.C14.Collision
