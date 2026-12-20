module
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Spin
public import OAI.NumberTheory.BSD.C05.Frame.Stage
import OAI.NumberTheory.BSD.C05.Gauss.Moments
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
open Filter Topology OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory MeasureTheory
open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast RealInnerProductSpace

namespace OAI.NumberTheory.BSD.GFrame

open Paints

namespace Sat

private def spike (δ : ℝ) : ℝ := √(δ^2 + 2 * δ)

private def loss (k C δ : ℝ) : ℝ :=
  let t := (1+2/k) * spike δ
  4/k * δ + 4 * δ + 2*t * √C + t^2

private lemma small (k C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), spike η ≤ ε ∧ loss k C η ≤ ε ∧
      spike η + √(loss k C η) + η * √C ≤ ε := by
  have a : Continuous spike := by unfold spike; fun_prop
  have b : Continuous (loss k C) := by unfold loss; fun_prop
  have c : Continuous (fun η => spike η + √(loss k C η) + η * √C) := by fun_prop
  have aux {f : ℝ → ℝ} (h : Continuous f) (hz : f 0 = 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ ε :=
    (h.continuousWithinAt).tendsto.eventually (ge_mem_nhds (hz.trans_lt hε))
  exact (eventually_mem_nhdsWithin.and ((aux a (by simp [spike])).and
    ((aux b (by simp [loss, spike])).and (aux c (by simp [loss, spike]))))).exists

private lemma trace_size [Palette] {δ : ℝ} {T : Studio} (s : T.State) {X Y : T.P.Swatch}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hcross : -δ ≤ T.e X Y) (hs : size (s.G (X+Y)) ≤ δ) :
    size (s.G X) ≤ spike δ :=
  Real.le_sqrt_of_sq_le (by
    have := pow_le_pow_left₀ (size_nonneg _) hs 2
    linarith only [this, s.G_ei hX hY, hcross.trans (s.e_le_b hX hY),
      sq_nonneg (dist (s.G (X+Y)) (s.G X))])

section Distance

private lemma pointwise {F : Type*} [Cone F] (g x p : F) {e c τ : ℝ}
    (hc : 0 ≤ c) (hτ : size g ≤ τ)
    (hp : size p ^ 2 ≤ pair x p + e) :
    dist x p ^ 2 ≤
      2*(size x ^ 2 - size p ^ 2 - c * pair g x) + 4 * e + (2*c*τ) * size p + (c*τ)^2 := by
  have hd : size x ≤ dist x p + size p := dist_triangle x p 0
  have ha := (pair_le g x).trans (mul_le_mul hτ hd (size_nonneg x) ((size_nonneg g).trans hτ))
  linear_combination 4 * hp + 2 * c * ha + 2 * (dist_sq_eq x p) + sq_nonneg (dist x p - c*τ)

private lemma aggregate {k C δ M S ec err u N : ℝ} (hk : 0 < k)
    (hGauss : ec + k/2 * M ≤ (1+k/2) * u) (he : -δ ≤ ec + k/2 * S)
    (herr : err ≤ δ) (hN : N ≤ √C) :
    2*(M - S - (1+2/k) * u) + 4 * err + (2*(1+2/k)*spike δ) * N +
      ((1+2/k)*spike δ)^2 ≤ loss k C δ := by
  unfold loss
  have h : 2*(M - S - (1+2/k) * u) ≤ 4/k * δ := by cash only [hk, hGauss, he]
  have ht : 0 ≤ spike δ := Real.sqrt_nonneg _
  rw [mul_assoc (2:ℝ) (1+2/k)]
  dsimp
  gcongr

variable [Palette] [Studio.State.Spin]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsGaussian μ] [Centered μ]

private lemma distance {C δ : ℝ} {T : Studio} (s : T.State)
    (i : T.P.I) (L : E →ₗ[ℝ] T.P.axis i → ℝ)
    (X : E → T.P.Swatch) (hX : X = fun x => T.P.probe i (L x))
    (Y : T.P.Swatch) (hY : Y = av μ X)
    (target : E → T.F) (ht : Slow target) (hok : ∀ x, T.ok (target x))
    (err : E → ℝ) (herr : Slow err)
    (pay : ∀ x, size (target x)^2 ≤ T.D (target x) (X x) + err x)
    (ha : av μ err ≤ δ)
    (hS : av μ (fun x => size (target x)^2) ≤ C)
    (he : -δ ≤ T.e Y Y + T.P.k i / 2 * av μ (fun x => size (target x)^2))
    (hτ : size (s.G Y) ≤ spike δ) :
    av μ (fun x => dist (s.G (X x)) (s.push (target x)) ^ 2) ≤ loss (T.P.k i) C δ := by
  have hx : Slow X := by rw [hX]; fun_prop
  have hc : 0 ≤ 1 + 2 / T.P.k i := by have := T.P.k_pos i; positivity
  have hp (x) : size (s.push (target x)) ^ 2 ≤
      pair (s.G (X x)) (s.push (target x)) + err x := by
    rw [s.size_push]
    have hv : 0 ≤ X x := by rw [hX]; exact T.P.probe_nonneg i (L x)
    exact (pay x).trans <| add_le_add
      ((s.le_D_push hv (hok x)).trans (s.G_support hv (s.ok_push (hok x)))) le_rfl
  refine (av_mono (fun x => pointwise _ _ _ hc hτ (hp x))).trans ?_
  simp only [s.size_push, av_add, av_const_mul, av_sub, av_const]
  refine aggregate (T.P.k_pos i) ?_ he ha (Real.le_sqrt_of_sq_le ((sq_av_le ht.size).trans hS))
  rw [hY, hX]
  exact s.gaussian_estimate i L μ

end Distance

section Pairing

variable [Palette]

/-- Estimate expected pairing against a flag near the center. -/
private lemma pairing {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) [Tame μ] [IsProbabilityMeasure μ]
    {T : Studio} (s : T.State) {C τ D η : ℝ}
    (X : E → T.P.Swatch) (hx : Slow X) (hp : ∀ x, 0 ≤ X x)
    (P : E → s.F) (hP : Slow P) (hS : av μ (fun x => size (P x)^2) ≤ C)
    (hτ : size (s.G (av μ X)) ≤ τ)
    (hd : av μ (fun x => dist (s.G (X x)) (P x) ^ 2) ≤ D)
    (y : s.F) (hy : size y ≤ 1) (hr : s.res y ≤ η) :
    av μ (fun x => pair (P x) y) ≤ τ + √D + η * √C := by
  have hη := (s.res_nonneg _).trans hr
  have hc := (s.norm_cen y).trans hy
  have hm : size (s.mark (s.cen y)) ≤ 1 := by rw [s.size_mark]; exact hc
  calc
    _ ≤ av μ (fun x => ⟪s.g (X x), s.cen y⟫ +
        dist (s.G (X x)) (P x) + η * size (P x)) := by
      refine av_mono (fun x => ?_)
      rw [← s.cen_G (hp x), ← s.pair_mark]
      have a := abs_pair_sub_left y (s.mark (s.cen y)) (P x)
      rw [pair_comm y, pair_comm (s.mark _)] at a
      have b := abs_pair_sub_left (s.G (X x)) (P x) (s.mark (s.cen y))
      unfold Studio.State.res at hr
      cash only [a, b, hm, hr, size_nonneg (P x), dist_nonneg (x := s.G (X x)) (y := P x)]
    _ ≤ _ := by
      rw [av_add, av_add, av_inner_const, av_clm, av_const_mul]
      refine add_le_add (add_le_add ?_ (Real.le_sqrt_of_sq_le
        ((sq_av_le (by fun_prop)).trans hd)))
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((sq_av_le hP.size).trans hS)) hη)
      exact (real_inner_le_norm ..).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) hc).trans <|
        (s.norm_g_le (T.P.nonneg_av μ hp)).trans hτ

/-- Remove size normalization on the unit-ball pairing bound. -/
private lemma pairing_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Studio} (s : T.State) (P : Ω → s.F) (K : T.P.Swatch)
    {δ ε : ℝ}
    (h : ∀ y, s.ok y → size y ≤ 1 → -δ ≤ s.D y K → av μ (fun x => pair (P x) y) ≤ ε)
    (y : s.F) (hy : s.ok y) (hD : -δ * size y ≤ s.D y K) :
    av μ (fun x => pair (P x) y) ≤ ε * size y := by
  rcases (size_nonneg y).eq_or_lt with hz|hp
  · have : y = 0 := dist_eq_zero.mp hz.symm
    simp [this]
  have he := inv_nonneg.mpr hp.le
  have := h _ (s.ok_dil (size y)⁻¹ hy)
    (by rw [size_dil he, inv_mul_cancel₀ hp.ne'])
    (by rw [s.D_dil he hy, le_inv_mul_iff₀ hp, mul_comm]; exact hD)
  simp only [pair_dil_right he, av_const_mul, inv_mul_le_iff₀ hp] at this
  rwa [mul_comm]

end Pairing

variable [Palette] [Refinery] [Studio.State.Spin]

/-- Saturation at an arbitrary target flag function, with finite tolerances. -/
private lemma saturate (k C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsGaussian μ] [Centered μ]
      {T : Studio} (i : T.P.I) (_hk : T.P.k i = k) (L : E →ₗ[ℝ] T.P.axis i → ℝ)
      (X : E → T.P.Swatch) (_hX : X = fun x => T.P.probe i (L x))
      (Y : T.P.Swatch) (_hY : Y = av μ X)
      {Z : T.P.Swatch} (_hZ : 0 ≤ Z)
      (target : E → T.F) (_ht : Slow target) (_hok : ∀ x, T.ok (target x))
      (err : E → ℝ) (_herr : Slow err)
      (_pay : ∀ x, size (target x)^2 ≤ T.D (target x) (X x) + err x)
      (_hS : av μ (fun x => size (target x)^2) ≤ C)
      (_ha : av μ err ≤ δ)
      (_he : -δ ≤ T.e Y Y + T.P.k i / 2 * av μ (fun x => size (target x)^2))
      (_hc : -δ ≤ T.e Y Z)
      (K : T.P.Swatch) (_hK : K = Y + Z)
      (s : T.State) (_hs : size (s.G K) ≤ δ),
      size (s.G Y) ≤ ε ∧
      av μ (fun x => dist (s.G (X x)) (s.push (target x)) ^ 2) ≤ ε ∧
      ∀ y : s.F, s.ok y → -δ * size y ≤ s.D y K →
        av μ (fun x => pair (s.push (target x)) y) ≤ ε * size y := by
  obtain ⟨η,hη,bτ,bD,bP⟩ := small k C hε
  obtain ⟨δ,hδ,refine_one⟩ := Refinery.finite 1 zero_le_one hη
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro E _ _ _ _ _ μ _ _ T i hk L X hX Y hY Z hZ target ht hok err herr pay hS ha he hc K hK s hs
  subst K k
  have hx : Slow X := by rw [hX]; fun_prop
  have hp : ∀ x, 0 ≤ X x := by rw [hX]; exact fun x => T.P.probe_nonneg _ _
  have hy : 0 ≤ Y := by rw [hY]; exact T.P.nonneg_av μ hp
  have hw := neg_le_neg (min_le_right δ η)
  have τ (u : T.State) (h : size (u.G (Y+Z)) ≤ η) : size (u.G Y) ≤ spike η :=
    trace_size u hy hZ (hw.trans hc) h
  have d (u : T.State) (h : size (u.G (Y+Z)) ≤ η) :=
    distance μ u i L X hX Y hY target ht hok err herr pay
      (ha.trans (min_le_right ..)) hS (hw.trans he) (τ u h)
  obtain ⟨hs',hs''⟩ := le_min_iff.mp hs
  refine ⟨(τ s hs'').trans bτ, (d s hs'').trans bD, pairing_scale μ s _ _ ?_⟩
  intro v hv hv1 hvD
  obtain ⟨t,r,ht',hr⟩ := refine_one s (add_nonneg hy hZ)
    (by simp) (fun _ : Unit => v) (fun _ => hv) (fun _ => hv1)
    (fun _ => (neg_le_neg (min_le_left ..)).trans hvD) hs'
  calc
    _ ≤ av μ (fun x => pair (t.push (target x)) (r.move v)) := by
      refine av_mono (fun x => ?_)
      rw [← r.move_push]
      exact r.le_pair_move _ _
    _ ≤ _ := (pairing μ t X hx hp _ (by fun_prop)
        (by simp only [t.size_push]; exact hS)
        (by rw [← hY]; exact τ t ht') (d t ht') (r.move v)
        (by rwa [r.size_move]) (hr ())).trans bP

end Sat

/-! ## Averaging the error bounds -/

namespace Bench
variable (B : Bench)

public lemma av_wnorm_cp_sq :
    av ((base B.ι).prod (base B.ι)) (fun z => wnorm B.w (B.cp z.1 z.2) ^ 2) =
      B.energy / 2 := by
  have h := gaussian_wick_symm (base B.ι) B.cpB B.cpB (wdotBilin B.w) B.cp_comm
  simp only [cpB_apply, cp_self, B.av_c, map_zero, zero_add] at h
  simp only [energy, wnorm_sq B.w_nonneg]
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm]
  exact h.symm

private lemma av_errE (b b') :
    av ((base B.ι).prod (base B.ι)) (fun z => B.errE b b' z.1 z.2) =
      B.e (B.trace b) (B.trace b') + B.k b b' / 2 * B.energy := by
  have hc :
      av ((base B.ι).prod (base B.ι)) (fun z => wdot B.w (B.c z.1) (B.c z.2)) = 0 := by
    rw [av_fubini _]
    simp [av_const_wdot, B.av_c]
  rw [trace, trace]
  unfold errE
  rw [av_sub, B.e.av_prod _ _ (B.test b) (B.test b'), av_sub, av_const_mul,
    B.av_wnorm_cp_sq, hc]
  ring

private def fee (b : Bool) (z : Pair B.ι) : ℝ :=
  wnorm B.w (B.errR b z) * wnorm B.w (B.c z)

private lemma pay (b : Bool) (z : Pair B.ι) :
    size (B.p (B.c z)) ^ 2 ≤ B.toStudio.D (B.p (B.c z)) (B.test b z) + B.fee b z := by
  have h : -B.fee b z ≤ wdot B.w (B.errR b z) (B.c z) :=
    (abs_le.mp (abs_wdot_le B.w_nonneg _ _)).1
  rw [errR, wdot_sub_left] at h
  rw [B.size_p, wnorm_sq B.w_nonneg, test]
  linarith only [h, B.lower b z (B.c z)]

end Bench

variable {B : ℕ → Bench}

public lemma Approx.trace_err (h : Approx B) (b b') :
    Tendsto (fun n =>
      (B n).e ((B n).trace b) ((B n).trace b') +
      (B n).k b b' / 2 * (B n).energy) atTop (𝓝 0) := by
  simp only [← Bench.av_errE]
  exact squeeze_zero_norm (fun _ => abs_av_le (by fun_prop)) (h.errE_base b b')

public lemma Approx.lower (h : Approx B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v,
      -ε * wnorm (B n).w v ≤ (B n).toStudio.D ((B n).p v) (B n).K := by
  filter_upwards [eventually_all.mpr (fun b =>
    (h.errR_base b).eventually (ge_mem_nhds (by positivity : 0 < (ε / 2)^2)))] with n hn v
  have h' := (B n).lower_K_est hn v
  rwa [Real.sqrt_sq (half_pos hε).le, mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at h'

variable {s : ∀ n, (B n).State}
namespace Steady
variable (h : Steady B s)
include h

private lemma av_fee (b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, av (base (B n).ι) ((B n).fee b) ≤ δ := by
  obtain ⟨C,hC⟩ := h.energy
  have t := (h.approx.errR_base b).sqrt.mul_const √C
  rw [Real.sqrt_zero, zero_mul] at t
  filter_upwards [hC, t.eventually (ge_mem_nhds hδ)] with n hn ht
  unfold Bench.fee
  exact (av_mul_le (by fun_prop) (by fun_prop)).trans
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _)).trans ht)

/-! ## Saturation at steady sequences -/

variable [Palette] [Refinery] [Studio.State.Spin]

private lemma triple (b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      size ((s n).G ((B n).trace b)) ≤ ε ∧
      av (base (B n).ι) (fun z =>
        dist ((s n).G ((B n).test b z)) ((B n).pc (s n) ((B n).c z)) ^ 2) ≤ ε ∧
      ∀ v, av (base (B n).ι) (fun z => (B n).defect (s n) ((B n).c z) v)
        ≤ ε * wnorm (B n).w v := by
  obtain ⟨k,hk⟩ : ∃ k, ∀ n, (B n).κ b = k := by
    cases b
    · exact h.params
    · exact ⟨1, fun n => (B n).true_one⟩
  obtain ⟨C,hC⟩ := h.energy
  obtain ⟨δ,hδ,haux⟩ := Sat.saturate.{0} k C hε
  have trace (b') := (h.approx.trace_err b b').eventually (le_mem_nhds (neg_lt_zero.mpr hδ))
  filter_upwards [hC, h.av_fee b hδ, trace b, trace (!b),
    h.slope.eventually (ge_mem_nhds hδ), h.approx.lower hδ]
    with n hn ha he hc hs hlow
  obtain ⟨hτ,hd,hp⟩ := haux (base (B n).ι)
    (T := (B n).toStudio) ((B n).block b) (hk n) ((B n).Z b)
    ((B n).test b) rfl ((B n).trace b) rfl ((B n).trace_nonneg (!b))
    (fun z => (B n).p ((B n).c z)) (by fun_prop) (fun z => (B n).ok_p _)
    ((B n).fee b) (by unfold Bench.fee; fun_prop)
    ((B n).pay b) (by simp only [Bench.size_p]; exact hn) ha
    (by simpa [Bench.size_p, Bench.k, Bench.κ, Bench.energy] using he)
    (by simpa [Bench.k] using hc)
    (B n).K (by cases b; rfl; exact add_comm _ _)
    (s n) hs
  refine ⟨hτ, hd, fun v => ?_⟩
  unfold Bench.defect
  rw [av_sub, av_wdot_const, Bench.av_c, wdot_zero_left, sub_zero, ← (B n).size_pc (s n)]
  apply hp _ ((B n).ok_pc (s n) v)
  rw [Bench.size_pc]
  exact (hlow v).trans ((B n).le_D_pc (s n) (B n).K_nonneg v)

/-- Vanishing slope at each block covariance. -/
public lemma size_trace (b) :
    Tendsto (fun n => size ((s n).G ((B n).trace b))) atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (size_nonneg _),
    fun _ ha => (h.triple b (half_pos ha)).mono fun _ hn => hn.1.trans_lt (half_lt_self ha)⟩

public lemma saturation (b) :
    Tendsto (fun n => av (base (B n).ι) (fun z =>
        dist ((s n).G ((B n).test b z)) ((B n).pc (s n) ((B n).c z)) ^ 2)) atTop (𝓝 0) :=
  tendsto_order.2
    ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (av_sq_nonneg (by fun_prop)),
      fun _ ha => (h.triple b (half_pos ha)).mono fun _ hn => hn.2.1.trans_lt (half_lt_self ha)⟩

/-- Mean pairing defect against typical charges tends to zero uniformly. -/
public lemma defect {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, av (base (B n).ι) (fun z => (B n).defect (s n) ((B n).c z) v)
        ≤ ε * wnorm (B n).w v :=
  (h.triple true hε).mono fun _ hn => hn.2.2

end Steady

end OAI.NumberTheory.BSD.GFrame
