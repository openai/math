module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave.Transform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave.Crest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Recipe


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
open Filter Real
open scoped ContDiff Topology

open P1 Stars MeasureTheory

variable {X : ℝ}

def U (X : ℝ) := log X / 2
def A (X : ℝ) := U X - X⁻¹
def b (X : ℝ) := Window.plateau (-A X) (A X) X⁻¹

def trim (X : ℝ) : Window where
  toFun := fun t => g t * b X t
  nonneg' := fun t => mul_nonneg (pos_g _).le ((b X).nonneg t)
  smooth' := smooth_g.mul (b X).smooth
  compact' := (b X).compact.mul_left

def remainder (X : ℝ) := fun t => g t - trim X t

lemma time (h : 0 < X) (t : ℝ) (ht : 0 < trim X t) : |t| ≤ U X := by
  obtain ⟨h₁, h₂⟩ := (Window.plateau_pos (inv_pos.mpr h)).mp
    (pos_of_mul_pos_right ht (pos_g _).le)
  dsimp [A] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma large_core : ∀ᶠ X in atTop, 1 ≤ A X := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 4), eventually_ge_atTop (1:ℝ)]
    with x h hx
  change 4 ≤ log x at h
  unfold A U
  linarith [inv_le_one_of_one_le₀ hx]

lemma pitch (h : 0 < X) (hA : 1 ≤ A X) : Pitch (trim X) := by
  obtain ⟨a, ⟨ha₁, ha₂⟩, hl, hr⟩ := crest
  have ha : b X a = 1 := Window.plateau_one (inv_pos.mpr h) ⟨by linarith, by linarith⟩
  have hp : Pitch (b X) := pitch_plateau (by linarith) (inv_pos.mpr h)
  have top (t) : b X t ≤ b X a := ha.ge.trans' (Window.plateau_le_one ..)
  intro x y z hxy hyz
  rcases le_total y a with hy | hy
  · exact min_le_of_left_le (mul_le_mul (hl (hxy.trans hy) hy hxy)
      ((le_min le_rfl (top _)).trans (hp hxy hy)) ((b X).nonneg _) (pos_g _).le)
  · exact min_le_of_right_le (mul_le_mul (hr hy (hy.trans hyz) hyz)
      ((le_min (top _) le_rfl).trans (hp hy hyz)) ((b X).nonneg _) (pos_g _).le)

lemma mass_lower (h : 0 < X) (hA : 1 ≤ A X) : g 1 ≤ (trim X).mass := by
  obtain ⟨a, ⟨-, ha⟩, -, hr⟩ := crest
  rw [show g 1 = (1-0) * g 1 by ring]
  refine Window.area_le_mass _ (by norm_num) (fun t ⟨ht, ht'⟩ => ?_)
  change _ ≤ g t * b X t
  rw [b, Window.plateau_one (inv_pos.mpr h) ⟨by linarith, by linarith⟩, mul_one]
  exact hr (ha.trans ht.le) (ha.trans zero_le_one) ht'.le

lemma compact (w : Window) : HasDecay 2 (fun _ : Unit => (w : ℝ → ℝ)) :=
  .of_compact (Set.finite_range _) (fun _ => w.smooth) (fun _ => w.compact)

lemma tail_decay (X : ℝ) : HasDecay 2 (fun _ : Unit => remainder X) :=
  (rapid _).sub (compact _)

private lemma taper : ∀ᶠ X : ℝ in atTop, ∀ k ≤ 2, ∀ t,
    ‖iteratedDeriv k (b X) t‖ ≤ exp (9 * log X) := by
  have := Window.speed_pos
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop Window.speed] with X hx hx' k hk t
  have hx₁ : 1 ≤ X := by linarith
  have hl := log_nonneg hx₁
  have xe := exp_log (zero_lt_one.trans_le hx₁)
  have hp := Window.plateau_gev hl (-A X) (A X) (d := X⁻¹) (by rw [exp_neg, xe])
  refine (hp.bound k t).trans ?_
  rw [one_mul]
  calc
    _ ≤ exp (log X) * (exp (log X) * exp (3 * log X)) ^ 2 := by
      have hf : (k.factorial:ℝ)^2 ≤ exp (log X) := by
        interval_cases k <;> norm_num [Nat.factorial, xe] <;> linarith
      have hw := hx'.trans xe.ge
      gcongr
      refine le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hw (exp_pos _).le) k)
        (pow_le_pow_right₀ ?_ hk)
      rw [← exp_add]; exact one_le_exp_iff.mpr (by positivity)
    _ = _ := by rw [← exp_add, sq, ← exp_add, ← exp_add]; ring_nf

private lemma edge (hX : 2 ≤ X) {r : ℝ} (hr : A X ≤ r) :
    11*r - Y r ≤ -π * X + 6 * log X + 2*π := by
  -- Use the tangent at U(X). The edge scale costs bounded exponent.
  have h : X * (2*r - log X + 1) ≤ exp (2*r) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)).trans ?_
    nth_rw 1 [← exp_log (by linarith : 0 < X)]
    rw [← exp_add, add_sub_cancel]
  have he : 0 ≤ 2*π*X - 11 := by nlinarith [pi_gt_three]
  have hx : 0 ≤ X⁻¹ := inv_nonneg.mpr (by linarith)
  unfold A U at hr
  unfold Y
  linear_combination π*h + (2*π*X - 11)*hr + 2*π * (mul_inv_cancel₀ (show X ≠ 0 by linarith)) +
    11*hx + (1/2) * (log_nonneg (show 1 ≤ X by linarith))

lemma small_tail : ∀ᶠ X in atTop,
    decayNorm 2 2 (fun _ : Unit => remainder X) ≤ exp (-π * X + 16 * log X) := by
  obtain ⟨C, hC, h⟩ := decay 2
  filter_upwards [taper, eventually_ge_atTop 2, eventually_ge_atTop (5*C*exp (2*π))] with X p hX hx
  have hx' : 0 < X := by linarith
  apply decayNorm_le (exp_pos _).le
  intro k hk _ t
  rcases lt_or_ge |t| (A X) with ht | ht
  · have e : remainder X =ᶠ[𝓝 t] 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with u hu
      change g u - g u * b X u = 0
      rw [b, Window.plateau_one (inv_pos.mpr hx') (abs_le.mp hu.le), mul_one, sub_self]
    rw [e.iteratedDeriv_eq, iteratedDeriv_const_zero, norm_zero, mul_zero]
    exact (exp_pos _).le
  have hg (i) (hi : i ≤ 2) :
      ‖iteratedDeriv i g t‖ ≤ C * exp (9 * |t| - Y |t|) := by
    convert h i hi t using 2; norm_num
  have hcut := iteratedDeriv_smul_le smooth_g (b X).smooth hg (fun i hi => p i hi t) hk
  change ‖iteratedDeriv k (trim X) t‖ ≤ _ at hcut
  unfold remainder
  rw [iteratedDeriv_fun_sub
    ((rapid 2).contDiffAt () t k) ((compact (trim X)).contDiffAt () t k)]
  have h1 : 1 ≤ exp (9 * log X) :=
    one_le_exp_iff.mpr (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add ((hg k hk).trans (le_mul_of_one_le_right (by positivity) h1)) hcut))
    (exp_pos _).le).trans ?_
  calc
    _ = 5*C * exp (11 * |t| - Y |t|) * exp (9 * log X) := by
      rw [show 11 * |t| - Y |t| = 2 * |t| + (9 * |t| - Y |t|) by ring, exp_add]
      ring
    _ ≤ 5*C * exp (-π*X + 6 * log X + 2*π) * exp (9 * log X) := by gcongr; exact edge hX ht
    _ = (5*C*exp (2*π)) * exp (-π*X + 15 * log X) := by
      rw [mul_assoc (5*C), mul_assoc (5*C), ← exp_add, ← exp_add]
      ring_nf
    _ ≤ exp (log X) * exp (-π*X + 15 * log X) := by rw [exp_log hx']; gcongr
    _ = _ := by rw [← exp_add]; ring_nf

/-- Generic normalization retaining a slope bound. -/
private lemma normalize {w : Window} {C m U : ℝ}
    (hp : Pitch w) (hU : 0 < U) (ht : ∀ t, 0 < w t → |t| ≤ U)
    (hm : 0 < m) (hb : m ≤ w.mass) (hc : decayNorm 2 2 (fun _ : Unit => (w : ℝ → ℝ)) ≤ C) :
    ∃ P : Pulse, P.U = U ∧ P.L = max 1 (m⁻¹*C) ∧ ∀ t, P.w t = w.mass⁻¹ * w t := by
  have hw := hm.trans_le hb
  let d : NNReal := ⟨w.mass⁻¹, by positivity⟩
  refine ⟨⟨d • w, U, max 1 (m⁻¹*C),
    hp.of_mono (fun _ _ h => mul_le_mul_of_nonneg_left h d.coe_nonneg), hU,
    le_max_left .., ?_, fun t h => ht t (pos_of_mul_pos_right h d.coe_nonneg), ?_⟩,
    rfl, rfl, fun _ => rfl⟩
  · exact (Window.mass_smul w d).trans (inv_mul_cancel₀ hw.ne')
  · intro t s
    rw [Window.smul_apply, Window.smul_apply, ← mul_sub, abs_mul, abs_of_nonneg d.coe_nonneg]
    have hd (x) (_ : x ∈ Set.univ) : ‖deriv w x‖ ≤ C := by
      have h := ((compact w).le_norm (show 1 ≤ 2 by decide) () x).trans hc
      rw [iteratedDeriv_one] at h
      exact (le_mul_of_one_le_left (norm_nonneg _)
        (one_le_exp_iff.mpr (by positivity))).trans h
    calc
      _ ≤ m⁻¹ * (C * |t-s|) := mul_le_mul (inv_anti₀ hm hb)
        (convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun x _ => w.smooth.differentiable (by simp) x) hd (Set.mem_univ s) (Set.mem_univ t))
        (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right ..

lemma narrow (ℓ : ℝ) (pos : 0 < ℓ) : ∃ P : Pulse, 2*P.U < ℓ := by
  let w := Window.plateau 0 0 (ℓ/3)
  have hd : 0 < ℓ/3 := by positivity
  have hw : w 0 = 1 := Window.plateau_one hd ⟨le_rfl, le_rfl⟩
  have hm : 0 < w.mass := Window.mass_pos (by intro h; simp [h] at hw)
  have ht : ∀ t, 0 < w t → |t| ≤ ℓ/3 := by
    intro t h
    obtain ⟨h₁, h₂⟩ := (Window.plateau_pos hd).mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨P, h, _⟩ := normalize (pitch_plateau le_rfl hd) hd ht hm le_rfl le_rfl
  exact ⟨P, by rw [h]; linarith⟩

lemma windows : ∃ L : ℝ, ∀ᶠ X in atTop,
    ∃ P : Pulse, P.U = U X ∧ P.L = L ∧ ∀ t, P.w t = (trim X).mass⁻¹ * trim X t := by
  refine ⟨max 1 ((g 1)⁻¹ * (decayNorm 2 2 (fun _ : Unit => g) + 1)), ?_⟩
  filter_upwards [small_tail, large_core, eventually_gt_atTop 1,
    isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/16)] with X hs hA hx hl
  have hp := zero_lt_one.trans hx
  refine normalize (pitch hp hA) (half_pos (log_pos hx)) (time hp)
    (pos_g _) (mass_lower hp hA) ?_
  rw [show (fun _ : Unit => (trim X : ℝ → ℝ)) =
    (fun _ : Unit => g) - (fun _ => remainder X) by funext _ t; simp [remainder]]
  refine ((rapid 2).norm_sub (tail_decay X) 2).trans (add_le_add le_rfl (hs.trans ?_))
  rw [id_eq, Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at hl
  exact exp_le_one_iff.mpr (by nlinarith [pi_gt_three, le_abs_self (log X)])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
