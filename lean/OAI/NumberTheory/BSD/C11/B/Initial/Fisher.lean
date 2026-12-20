module

public import OAI.NumberTheory.BSD.C10.Local.Sites
import OAI.NumberTheory.BSD.C10.Local.Noise
import OAI.NumberTheory.BSD.C11.B.NoiseSmooth

/-!
# Fisher score estimate

Retained sites were selected so the outcome at every retained pair is
success. Weighting by the mass of an individual lane, noises of distinct
pairs are independent, with density proportional to success rank.

Thus the same centering of the sum of scores works in every lane;
its variance is linear in number of pairs.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Startup.Fisher

open MeasureTheory C10

variable {C : ShaFiniteness.Stage} [C.Tensor] (s : Sites C)

private def success (z : Bool → Θ) := s.success (z false) (z true)
private def both (z : Bool → Θ) := ∑ b, s.noise.score (z b)
private def center := s.noise.E (fun z => both s z * success s z) / s.avg
private def centered (z) := both s z - center s

variable {A : Type} [Fintype A]

private def offset (s : Sites C) (A : Type) [Fintype A] :=
  (Fintype.card A : ℝ) * center s

private def score (θ : A × Bool → Θ) :=
  (∑ i, s.noise.score (θ i)) - offset s A

/-- Signed moment: against centered score. -/
public def tilt (f : (A × Bool → Θ) → ℝ) :=
  s.noise.E (fun θ => score s θ * f θ)

/-- Variance per pair. -/
public def variance :=
  s.noise.E (fun z => centered s z ^ 2 * success s z) / s.avg

private lemma lp_score : MemLp (score s) 2 (s.noise.prod (A × Bool)) :=
  (memLp_finsetSum _ (fun i _ => s.noise.score_memLp_prod i)).sub (memLp_const _)

private lemma int_score : Integrable (score s) (s.noise.prod (A × Bool)) :=
  (lp_score s).integrable (by norm_num)

section moment

variable {I : Type} [Fintype I] (N : Noise) {w : (I → Θ) → ℝ}
  (iw : Integrable w (N.prod I))
  {f g : (I → Θ) → ℝ}

private def moment (w f : (I → Θ) → ℝ) := N.E (fun θ => w θ * f θ)

private lemma moment_mul (w) (c : ℝ) (f : (I → Θ) → ℝ) :
    moment N w (fun θ => c * f θ) = c * moment N w f := by
  unfold moment
  rw [← N.E_const_mul]
  exact congrArg N.E (funext fun _ => mul_left_comm ..)

include iw

private lemma moment_sub (hf : Continuous f) (hg : Continuous g) :
    moment N w (fun θ => f θ - g θ) = moment N w f - moment N w g := by
  simp only [moment, Noise.E, mul_sub]
  exact integral_sub (Noise.integrable_weight_cont iw hf)
    (Noise.integrable_weight_cont iw hg)

private lemma moment_sum {S : Type} [Fintype S] {f : S → (I → Θ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    moment N w (fun θ => ∑ i, f i θ) = ∑ i, moment N w (f i) := by
  simp only [moment, Noise.E, Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => Noise.integrable_weight_cont iw (hf i))

end moment

section tilt

variable {f g : (A × Bool → Θ) → ℝ}

public lemma tilt_const_mul (c : ℝ) (f : (A × Bool → Θ) → ℝ) :
    tilt s (fun θ => c * f θ) = c * tilt s f :=
  moment_mul s.noise (score s) c f

private lemma tilt_sub (hf : Continuous f) (hg : Continuous g) :
    tilt s (fun θ => f θ - g θ) = tilt s f - tilt s g :=
  moment_sub _ (int_score s) hf hg

public lemma tilt_add (hf : Continuous f) (hg : Continuous g) :
    tilt s (fun θ => f θ + g θ) = tilt s f + tilt s g := by
  simp only [tilt, Noise.E, mul_add]
  exact integral_add (Noise.integrable_weight_cont (int_score s) hf)
    (Noise.integrable_weight_cont (int_score s) hg)

public lemma tilt_sum {S : Type} [Fintype S] {f : S → (A × Bool → Θ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    tilt s (fun θ => ∑ i, f i θ) = ∑ i, tilt s (f i) :=
  moment_sum _ (int_score s) hf

private lemma tilt_eq (hf : Continuous f) :
    tilt s f = (∑ i, s.noise.D i f) - offset s A * s.noise.E f := by
  simp only [tilt, Noise.E, score, Noise.D, sub_mul, Finset.sum_mul]
  rw [integral_sub (integrable_finsetSum _ fun i _ => s.noise.integrable_D i hf)
      ((s.noise.integrable hf).const_mul _),
    integral_const_mul, integral_finsetSum _ (fun i _ => s.noise.integrable_D i hf)]

/-- Formula used for summing the readout inequalities. -/
public lemma tilt_centered (hf : Continuous f) (hg : Continuous g)
    (h0 : tilt s g = 0) (hm : s.noise.E g ≠ 0) :
    tilt s f / s.noise.E g =
      ∑ i, (s.noise.D i f / s.noise.E g -
        s.noise.D i g / s.noise.E g * (s.noise.E f / s.noise.E g)) := by
  rw [tilt_eq s hg, sub_eq_zero] at h0
  rw [tilt_eq s hf, sub_div, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div, h0,
    mul_div_cancel_right₀ _ hm, ← mul_div_assoc]

end tilt

section pairs

variable (e : Equiv.Perm A)

/-- Product density for a single lane. -/
@[expose] public def density (θ : A × Bool → Θ) :=
  ∏ i, s.success (θ (i,false)) (θ (e i,true))

private def pair (i : A) (θ : A × Bool → Θ) (b : Bool) :=
  θ ((if b then e i else i), b)

private lemma prod_pairs (f : A → (Bool → Θ) → ℝ) :
    s.noise.E (fun θ => ∏ i, f i (pair e i θ)) = ∏ i, s.noise.E (f i) := by
  let σ : Schedule A Unit := ⟨fun _ => e, .point ()⟩
  have h : ∀ i θ, pair e i θ = (fun b => θ (σ.reordering () (i,b))) := by
    intro i θ; ext (_|_) <;> rfl
  simp only [h]
  exact s.noise.E_prod (σ.reordering ()) f

private lemma density_eq (θ : A × Bool → Θ) :
    density s e θ = ∏ i, success s (pair e i θ) := rfl

private def pairScore (i : A) (θ : A × Bool → Θ) := centered s (pair e i θ)

private lemma score_eq (θ : A × Bool → Θ) :
    score s θ = ∑ i, pairScore s e i θ := by
  simp only [score, pairScore, centered, both, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, offset, Fintype.sum_prod_type,
    Fintype.sum_bool, pair, ite_true, Bool.false_eq_true, ite_false, Finset.sum_add_distrib,
    Equiv.sum_comp e (fun i => s.noise.score (θ (i,true)))]

private lemma lp_pair (i : A) : MemLp (pairScore s e i) 2 (s.noise.prod (A × Bool)) :=
  (memLp_finsetSum Finset.univ (fun b _ => s.noise.score_memLp_prod
    ((if b = true then e i else i), b))).sub (memLp_const _)

private lemma one_at [DecidableEq A] (g f : A → ℝ) (i : A) :
    (∏ k, (if k = i then g k else 1) * f k) = g i * ∏ k, f k := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _)]

private lemma pair_mul (g : (Bool → Θ) → ℝ) (f : A → (Bool → Θ) → ℝ)
    (i : A) (v : ℝ)
    (h : s.noise.E (fun z => g z * f i z) = v * s.noise.E (f i)) :
    s.noise.E (fun θ => g (pair e i θ) * ∏ k, f k (pair e k θ)) =
      v * s.noise.E (fun θ => ∏ k, f k (pair e k θ)) := by
  classical
  let f' (k : A) (z) := (if k = i then g z else 1) * f k z
  have hz (θ) : g (pair e i θ) * ∏ k, f k (pair e k θ) =
      ∏ k, f' k (pair e k θ) :=
    (one_at (fun k => g (pair e k θ)) _ i).symm
  have t (k) : s.noise.E (f' k) = (if k = i then v else 1) * s.noise.E (f k) := by
    by_cases hi : k = i
    · subst k
      simpa [f'] using h
    · simp [hi, f']
  simp only [hz]
  rw [prod_pairs, prod_pairs]
  simp only [t]
  exact one_at _ _ _

variable [C.Full] (hs : s.Good)
include hs

private lemma continuous_success : Continuous (success s) :=
  hs.continuous_success.comp (f := fun z : Bool → Θ => (z false,z true))
    ((continuous_apply false).prodMk (continuous_apply true))

private lemma avg_pos : 0 < s.avg :=
  s.noise.E_pos (continuous_success s hs) (fun _ => hs.success_pos ..)

public lemma density_pos (θ : A × Bool → Θ) : 0 < density s e θ :=
  Finset.prod_pos (fun _ _ => hs.success_pos ..)

public lemma continuous_density : Continuous (density s e) := by
  unfold density
  exact continuous_finsetProd _ (fun i _ => hs.continuous_success.comp
    (f := fun θ : A × Bool → Θ => (θ (i,false),θ (e i,true)))
    ((continuous_apply (i,false)).prodMk (continuous_apply (e i,true))))

public lemma variance_nonneg : 0 ≤ variance s :=
  div_nonneg (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (hs.success_pos ..).le))
    (avg_pos s hs).le

private lemma centered_zero :
    s.noise.E (fun z => centered s z * success s z) = 0 := by
  have hi : Integrable (both s) (s.noise.prod Bool) :=
    integrable_finsetSum _ (fun i _ => s.noise.integrable_score_prod i)
  have cs := continuous_success s hs
  simp only [centered, sub_mul, Noise.E]
  rw [integral_sub (Noise.integrable_weight_cont hi cs)
      ((s.noise.integrable cs).const_mul _), integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (avg_pos s hs).ne').symm

private lemma pair_zero (i : A) :
    s.noise.E (fun θ => pairScore s e i θ * density s e θ) = 0 := by
  simp only [pairScore, density_eq]
  rw [pair_mul s e _ (fun _ => success s) i 0 (by rw [zero_mul, centered_zero s hs]), zero_mul]

private lemma pair_cross [DecidableEq A] (i j : A) :
    s.noise.E (fun θ =>
      pairScore s e i θ * pairScore s e j θ * density s e θ) =
      if j = i then variance s * s.noise.E (density s e) else 0 := by
  split
  next h =>
    subst j
    simp only [pairScore, ← sq, density_eq]
    exact pair_mul s e (fun z => centered s z ^ 2) (fun _ => success s) i _
      (div_mul_cancel₀ _ (avg_pos s hs).ne').symm
  next h =>
    let f (k : A) (z) := (if k = j then centered s z else 1) * success s z
    have fi : f i = success s := by funext z; simp [f, Ne.symm h]
    have hz (θ) : pairScore s e j θ * density s e θ =
        ∏ k, f k (pair e k θ) :=
      (one_at (fun k => centered s (pair e k θ))
        (fun k => success s (pair e k θ)) j).symm
    simp only [mul_assoc, hz]
    exact (pair_mul s e (centered s) f i 0
      (by rw [fi, centered_zero s hs, zero_mul])).trans (zero_mul _)

private lemma tilt_density : tilt s (density s e) = 0 := by
  simp only [tilt, Noise.E, score_eq s e, Finset.sum_mul]
  rw [integral_finsetSum _]
  · exact Finset.sum_eq_zero (fun i _ => pair_zero s e hs i)
  · exact fun i _ => Noise.integrable_weight_cont ((lp_pair s e i).integrable (by norm_num))
      (continuous_density s e hs)

private lemma sq_density :
    s.noise.E (fun θ => score s θ ^ 2 * density s e θ) =
      Fintype.card A * variance s * s.noise.E (density s e) := by
  classical
  have hi (i j : A) :
      Integrable (fun θ => pairScore s e i θ * pairScore s e j θ * density s e θ)
        (s.noise.prod (A × Bool)) :=
    Noise.integrable_weight_cont ((lp_pair s e i).integrable_mul (lp_pair s e j))
      (continuous_density s e hs)
  simp only [sq, score_eq s e, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Noise.E, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp only [integral_finsetSum _ (fun j _ => hi _ j)]
  change (∑ i, ∑ j, s.noise.E (fun θ =>
    pairScore s e i θ * pairScore s e j θ * density s e θ)) = _
  simp only [pair_cross s e hs]
  simp [mul_assoc]

end pairs

@[expose] public def IsLane (f : (A × Bool → Θ) → ℝ) : Prop :=
  ∃ (e : Equiv.Perm A) (c : ℝ), f = fun θ => c * density s e θ

private def sqMoment (f : (A × Bool → Θ) → ℝ) :=
  moment s.noise (fun θ => score s θ ^ 2) f

private lemma int_sq : Integrable (fun θ => score s θ ^ 2) (s.noise.prod (A × Bool)) := by
  simp only [sq]
  exact (lp_score s).integrable_mul (lp_score s)

variable {row : Type} [Fintype row]

section lanes

variable [C.Full] (hs : s.Good)
include hs

public lemma continuous_lane {f : (A × Bool → Θ) → ℝ} (hf : IsLane s f) : Continuous f := by
  obtain ⟨e,c,rfl⟩ := hf
  exact continuous_const.mul (continuous_density s e hs)

private lemma tilt_lane {f : (A × Bool → Θ) → ℝ}
    (hf : IsLane s f) : tilt s f = 0 := by
  obtain ⟨e,c,rfl⟩ := hf
  rw [tilt_const_mul, tilt_density s e hs, mul_zero]

private lemma sq_lane {f : (A × Bool → Θ) → ℝ}
    (hf : IsLane s f) :
    sqMoment s f = Fintype.card A * variance s * s.noise.E f := by
  obtain ⟨e,c,rfl⟩ := hf
  rw [sqMoment, moment_mul, s.noise.E_const_mul, mul_left_comm (_ * _) c]
  exact congrArg (c * ·) (sq_density s e hs)

variable {f : row → (A × Bool → Θ) → ℝ} {m : (A × Bool → Θ) → ℝ}
  (hf : ∀ r, IsLane s (f r)) (hm : ∀ θ, m θ = ∑ r, f r θ)
include hf hm

private lemma tilt_mass : tilt s m = 0 := by
  rw [funext hm, tilt_sum s (fun r => continuous_lane s hs (hf r))]
  exact Finset.sum_eq_zero (fun r _ => tilt_lane s hs (hf r))

private lemma sq_mass :
    sqMoment s m = Fintype.card A * variance s * s.noise.E m := by
  have cf r := continuous_lane s hs (hf r)
  rw [funext hm, sqMoment, moment_sum _ (int_sq s) cf, s.noise.E_sum cf, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => sq_lane s hs (hf r))

omit hm in
private lemma tilt_slip {y : (A × Bool → Θ) → ℝ} (cy : Continuous y) (z : row → ℝ) :
    tilt s (fun θ => y θ - ∑ r, z r * f r θ) = tilt s y := by
  have cf (r) : Continuous (fun θ => z r * f r θ) :=
    continuous_const.mul (continuous_lane s hs (hf r))
  rw [tilt_sub s cy (continuous_finsetSum _ fun r _ => cf r), tilt_sum s cf,
    Finset.sum_eq_zero (fun r _ => by rw [tilt_const_mul, tilt_lane s hs (hf r), mul_zero]),
    sub_zero]

end lanes

private lemma quad_aux (a x e m : ℝ) (hm : 0 < m) :
    0 ≤ a^2 * m * (x*x) + 2 * (a*e) * x + e^2 / m := by
  apply le_of_le_of_eq (div_nonneg (sq_nonneg (a*m*x + e)) hm.le)
  field_simp; ring

private lemma cauchy {m f : (A × Bool → Θ) → ℝ}
    (cm : Continuous m) (cf : Continuous f) (pos : ∀ θ, 0 < m θ) :
    tilt s f ^ 2 ≤ sqMoment s m * s.noise.E (fun θ => f θ ^ 2 / m θ) := by
  have test (x : ℝ) :
      0 ≤ sqMoment s m * (x*x) + 2 * tilt s f * x + s.noise.E (fun θ => f θ ^ 2 / m θ) := by
    have iq := (Noise.integrable_weight_cont (int_sq s) cm).mul_const (x*x)
    have il := ((Noise.integrable_weight_cont (int_score s) cf).const_mul 2).mul_const x
    have ic := s.noise.integrable ((cf.pow 2).div cm (fun θ => (pos θ).ne'))
    unfold sqMoment moment tilt Noise.E
    rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const,
      ← integral_add iq il]
    refine le_trans ?_ (integral_add (iq.add il) ic).le
    exact integral_nonneg (fun θ => quad_aux _ _ _ _ (pos θ))
  have h := discrim_le_zero test
  unfold discrim at h
  linarith only [h]

/-- MSE controls correlation. `f` are the lane lengths; `m` the total
length; `y` will be flag length (sum of scores of the flag, i.e., the
mean in additive units). -/
public theorem estimate [C.Full] (hs : s.Good)
    {f : row → (A × Bool → Θ) → ℝ} (hf : ∀ r, IsLane s (f r))
    {m y : (A × Bool → Θ) → ℝ} (hm : ∀ θ, m θ = ∑ r, f r θ)
    (pos : ∀ θ, 0 < m θ) (cy : Continuous y) (z : row → ℝ)
    {R τ n : ℝ} (hR : Fintype.card A ≤ R) (hτ : 0 ≤ τ) (hn : 0 ≤ n)
    (he : s.noise.E (fun θ => (y θ - ∑ r, z r * f r θ)^2 / m θ) ≤
      τ^2 * n * s.noise.E m) :
    tilt s m = 0 ∧
    |tilt s y / s.noise.E m| ≤ √(variance s) * τ * √n * √R := by
  have cf r := continuous_lane s hs (hf r)
  have cm : Continuous m := (funext hm).symm ▸ continuous_finsetSum _ (fun r _ => cf r)
  have cd : Continuous (fun θ => y θ - ∑ r, z r * f r θ) :=
    cy.sub (continuous_finsetSum _ (fun r _ => continuous_const.mul (cf r)))
  have h := cauchy s cm cd pos
  rw [sq_mass s hs hf hm, tilt_slip s hs hf cy z] at h
  refine ⟨tilt_mass s hs hf hm, ?_⟩
  have ep := s.noise.E_pos cm pos
  have vp := variance_nonneg s hs
  rw [abs_div, abs_of_pos ep, div_le_iff₀ ep]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ Fintype.card A * variance s * s.noise.E m * (τ^2 * n * s.noise.E m) :=
      h.trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ ≤ R * variance s * s.noise.E m * (τ^2 * n * s.noise.E m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR vp) ep.le)
        (by positivity)
    _ = _ := by
      have rp := le_trans (Nat.cast_nonneg _) hR
      simp only [mul_pow, Real.sq_sqrt vp, Real.sq_sqrt hn, Real.sq_sqrt rp]
      ring

end OAI.NumberTheory.BSD.C11.Startup.Fisher
