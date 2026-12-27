module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Bridge
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

namespace Cut

variable {f : ℝ → ℝ} {p B₀ C : ℝ}

/-- Sum over dyadic scales after restoring the normalization. -/
private lemma dyadic (hp : 0 < p) (hC : 0 < C)
    (hb : ∀ X : ℝ, 1 ≤ X → X ≤ 2 → f X ≤ B₀)
    (h : ∀ X : ℝ, 2 ≤ X → f X ≤ C * X^p + f (X/2)) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → f X ≤ D * X^p := by
  have ht : (1/2:ℝ)^p < 1 := rpow_lt_one (by norm_num) (by norm_num) hp
  let D := max B₀ (C/(1-(1/2:ℝ)^p))
  have hd : C ≤ D * (1-(1/2:ℝ)^p) := (div_le_iff₀ (by linarith)).mp (le_max_right ..)
  have hD : 0 < D := by unfold D; positivity
  suffices hh : ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → X < 2^n → f X ≤ D * X^p by
    refine ⟨D,hD,fun X hX => ?_⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X (show (1:ℝ) < 2 by norm_num)
    exact hh n X (by linarith) hn
  intro n
  induction n with
  | zero => intro X hu hv; simp at hv; linarith
  | succ n ih =>
    intro X hu hv
    rcases le_total X 2 with hl|hl
    · exact (hb _ hu hl).trans ((le_max_left ..).trans
        (le_mul_of_one_le_right hD.le (one_le_rpow hu hp.le)))
    · rw [pow_succ] at hv
      apply (h _ hl).trans
      apply (add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
        (ih (X/2) (by linarith) (by linarith))).trans
      rw [show X/2 = X*(1/2) by ring, mul_rpow (by positivity) (by norm_num)]
      exact le_of_eq (by ring)

variable {d : ℕ → ℂ} {M : ℂ} {r X : ℝ} {g : ℝ → ℂ}

def move (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X t : ℝ) := S d r M (X * exp t)

lemma Reads.move_eq (h : Reads d r M X g) (t : ℝ) (ht : t ∈ Icc 0 (log 2)) :
    move d r M X t =
      X * (g t - g (t - log 2)) + move d r M (X/2) t := by
  obtain ⟨ha,hb⟩ := ht
  have ht' := h (t - log 2) t (by linarith [log_two_small])
    (by linarith) (hb.trans log_two_small)
  unfold move
  rw [← sub_eq_iff_eq_add, ← ht', exp_sub, exp_log (by norm_num), div_mul_eq_mul_div,
      mul_div_assoc]

variable {α Z β : ℝ}

lemma LocalEstimates.point (h : LocalEstimates d α r M Z β)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (hz : Range Z β)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ‖S d r M X‖ ≤ C * X ^ (α+1-1/U Z β+ε) := by
  obtain ⟨C,hC,he⟩ := h ε hε
  obtain ⟨D,hD⟩ := S_bound d r M hr 2
  have hu : 1/U Z β ≤ 1/2 := by gcongr; exact hz.two_U
  apply dyadic (by linarith) hC (B₀ := D) (fun X hX => hD X (by positivity))
  intro X hX
  obtain ⟨g,hg,w,_⟩ := he X hX
  have hx : 0 < X := by positivity
  have e := hg.move_eq 0 ⟨le_rfl, log_nonneg (by norm_num)⟩
  simp only [move,exp_zero,mul_one] at e
  rw [e]
  refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  rw [norm_mul, Complex.norm_of_nonneg hx.le, ← rescale hx, ← neg_div]
  apply mul_le_mul_of_nonneg_left _ hx.le
  exact (norm_sub_le ..).trans (by linarith [w.point 0, w.point (0 - log 2)])

variable {s : ℝ}

private lemma shift (g : ℝ → ℂ) (s : ℝ) :
    scalar s (fun t => - g (t - log 2)) (Ioc 0 (log 2)) =
      scalar s g (Ioc (-(log 2)) 0) := by
  have h := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold scalar
  congr 1
  simp_rw [norm_neg,sub_eq_add_neg]
  rw [← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_add_right (fun t => ‖g t‖ ^ s), zero_add,
      add_neg_cancel, intervalIntegral.integral_of_le (by linarith)]

def lm (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (s X : ℝ) :=
  scalar s (move d r M X) (Ioc 0 (log 2))

lemma move_meas (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) : Measurable (move d r M X) :=
  (S_measurable d r M).comp (by fun_prop : Measurable (fun x => X * exp x))

lemma move_bound (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (hr : 0 ≤ r) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ X, 0 ≤ X → X ≤ R → ∀ t ∈ Ioc 0 (log 2), ‖move d r M X t‖ ≤ C := by
  obtain ⟨C,hC⟩ := S_bound d r M hr (R*2)
  refine ⟨max C 0,le_max_right ..,fun X hX hR t ht => le_max_of_le_left ?_⟩
  apply hC _ (by positivity)
  have := hX.trans hR
  gcongr; exact (exp_le_exp.mpr ht.2).trans_eq (exp_log (by norm_num))

lemma LocalEstimates.log_moment (h : LocalEstimates d α r M Z β)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (hs : 2 ≤ s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      lm d r M s X ≤ C * X^(α+1-gamma Z β s+ε) := by
  have hs' : 1 ≤ s := by linarith
  obtain ⟨C,hC,he⟩ := h ε hε
  obtain ⟨D,hD,hd⟩ := move_bound d r M hr 2
  apply dyadic (B₀ := D) (C := 2*C) (by linarith [gamma_half Z β s]) (by positivity)
  · exact fun X hX ht => scalar_bound (by positivity) hD (by linarith [log_two_small])
      (hd _ (by positivity) ht)
  intro X hX
  obtain ⟨g,hg,w,_⟩ := he X hX
  have hx : 0 < X := by positivity
  let u := fun t => - g (t - log 2)
  have hu : Measurable u :=
    (w.meas.comp (measurable_id.sub_const (log 2))).neg
  let v := fun t => (X:ℂ) * (g t + u t)
  have hv : Measurable v := measurable_const.mul (w.meas.add hu)
  let I := Ioc 0 (log 2)
  have e : lm d r M s X = scalar s (fun t => v t + move d r M (X/2) t) I := by
    refine scalar_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hg.move_eq t (Ioc_subset_Icc_self ht)]
    rfl
  have hb (t) : ‖v t‖ ≤ X * (C * X^(α+ε) * X^(-1/U Z β)) := by
    unfold v u
    rw [norm_mul,Complex.norm_of_nonneg hx.le,← sub_eq_add_neg]
    apply mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) hx.le
    linarith [w.point t,w.point (t - log 2)]
  rw [e]
  apply (scalar_add hs' hv (move_meas ..) hb).trans
  refine add_le_add ?_ le_rfl
  unfold v
  rw [scalar_mul (by positivity),Complex.norm_of_nonneg hx.le, ← rescale hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  apply (scalar_add hs' w.meas hu w.point).trans
  unfold u
  rw [shift]
  apply (add_le_add (w.moment s hs _ _ (by linarith [log_two_small]))
    (w.moment s hs _ _ (by linarith [log_two_small]))).trans
  exact le_of_eq (by ring)

lemma log_image (hX : 0 < X) :
    (fun t => X * exp t) '' Ioc 0 (log 2) = Ioc X (2*X) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨lt_mul_of_one_lt_right hX (one_lt_exp_iff.mpr ht.1), by
      change X * exp t ≤ 2*X
      rw [mul_comm 2]
      gcongr
      exact (exp_le_exp.mpr ht.2).trans_eq (exp_log (by norm_num))⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨coord X y, ⟨log_pos ((lt_div_iff₀ hX).mpr (by simpa)),
      log_le_log (div_pos (hX.trans h₁) hX) ((div_le_iff₀ hX).mpr h₂)⟩,
      coord_inv hX h₁.le⟩

lemma moment_compare (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (hr : 0 ≤ r)
    (hX : 0 < X) (hs : 0 < s) :
    (∫ y in X..(2*X), ‖S d r M y‖^s) / X ≤ 2 * lm d r M s X ^ s := by
  let I := Ioc 0 (log 2)
  have hi : IntegrableOn (fun t => ‖move d r M X t‖ ^ s) I := by
    obtain ⟨D,_,hd⟩ := move_bound d r M hr X
    refine (integrable_const (D^s) (μ := volume.restrict _)).mono'
      ((move_meas ..).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr; exact hd _ hX.le le_rfl t ht
  have hm : MonotoneOn (fun t => X * exp t) I := by intro a _ b _ h; dsimp only; gcongr
  rw [intervalIntegral.integral_of_le (by linarith), ← log_image hX,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
        (fun t _ => ((hasDerivAt_exp t).const_mul X).hasDerivWithinAt) hm,
      div_le_iff₀ hX, lm, scalar_pow hs]
  calc
    _ ≤ ∫ t in I, (X*2) * ‖move d r M X t‖ ^ s := by
      simp only [smul_eq_mul]
      refine integral_mono_of_nonneg
        (.of_forall fun _ => mul_nonneg (by positivity) (by positivity))
        (hi.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [move]; gcongr
      exact (exp_le_exp.mpr ht.2).trans_eq (exp_log (by norm_num))
    _ = _ := by rw [integral_const_mul]; unfold I; ring

lemma sharp
    (hr : 0 ≤ r) (hle : r ≤ α) (hz : 0 ≤ Z)
    (hb : 0 ≤ β) (hmax : β ≤ maxBeta Z)
    (hg : Growth d α) (h : Band d α r M Z β) :
    Sharp d α r M Z β := by
  have ha := hr.trans hle
  have range : Range Z β := ⟨hz,hb,hmax⟩
  have he := bridge hr hle range hg h
  refine ⟨he.point hr ha range, ?_, he.variation range, he.rms⟩
  intro s hs ε hε
  obtain ⟨C,hC,hc⟩ := he.log_moment hr ha hs _ hε
  have hs' : 0 < s := by linarith
  refine ⟨2^(1/s) * C, by positivity, fun X hX => ?_⟩
  have hn : 0 ≤ (∫ y in X..(2*X), ‖S d r M y‖^s) / X := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    positivity
  apply (rpow_le_rpow hn (moment_compare d r M hr (by positivity) hs')
    (by positivity : 0 ≤ 1/s)).trans
  have hm : 0 ≤ lm d r M s X := scalar_nn
  rw [mul_rpow (by positivity) (by positivity), mul_assoc, one_div, rpow_rpow_inv hm hs'.ne']
  gcongr; exact hc X hX

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
