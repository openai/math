module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Geometry
public import Mathlib.Analysis.Complex.Hadamard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.Factorization


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track FiniteGrowth
open BSDSpec.P5 (right)

namespace Lines

variable {Q L : ℂ → ℂ} {v b : ℂ → ℝ} {n : ℕ} {z : ℂ} {t : ℝ}

/-- Supplied by absolute Euler convergence on the half-plane plus δ:
take δ=1/U. -/
def Absolute (L Q : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ C > 0, ∀ U : ℝ, 1 ≤ U → ∀ z : ℂ, 1/2+1/U ≤ z.re →
    ‖Q z‖ ≤ C * U ∧ ‖L z‖ ≤ C + n * log U

lemma point_area (s : Geometry v b Q) :
    ∃ d : ℕ, ∃ B > 0, ∀ t, (∫ z in disk t 2, ‖Q z‖) ≤ B * M t * H t ^ d := by
  obtain ⟨C,k,_,hc,_,he⟩ := s.fractions
  obtain ⟨J,hj,hJ⟩ := H_pow k
  have hp : 0 < C := by linarith
  refine ⟨k*2,C*(1+2*C*J)*(2*C)^2, by positivity, fun t => ?_⟩
  have hm := M_one t
  have hh := H_one t
  let R := 2*C*H t^k
  have hr : 2 ≤ R := calc
    (2:ℝ) = 2*1*1 := by ring
    _ ≤ _ := by unfold R; gcongr; exact one_le_pow₀ hh
  have rp : 0 < R := by linarith
  obtain ⟨hb,_⟩ := he t R (by linarith) (.inr (by unfold R; gcongr; linarith))
  have hb' := le_trans (le_add_of_nonneg_left (show 0 ≤ mass b (disk t R) by
    exact finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _)) hb
  rw [div_le_iff₀ (by positivity)] at hb'
  have hx := s.integrable.1.integrableOn_isCompact
    (show IsCompact (disk t R) from isCompact_closedBall ..)
  have hy := (s.integrable.2.integrableOn_isCompact
    (show IsCompact (disk t R) from isCompact_closedBall ..)).norm
  apply le_of_mul_le_mul_left _ rp
  calc
    _ ≤ R * (∫ z in disk t R, ‖Q z‖) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hy
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ hz => closedBall_subset_closedBall hr hz)) rp.le
    _ ≤ C * (M t + R) * R * R^2 := by
      refine le_trans ?_ hb'
      rw [integral_add hx.abs (hy.const_mul _), integral_const_mul]
      exact le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)
    _ ≤ C * (M t + 2*C*(J*M t)) * R * R^2 := by
      gcongr
      exact mul_le_mul_of_nonneg_left (hJ t) (by positivity)
    _ = _ := by rw [pow_mul]; dsimp [R]; ring

lemma point (s : Geometry v b Q) (a : AnalyticOnNhd ℂ Q right) :
    ∃ d : ℕ, ∃ B > 0, ∀ z : ℂ, 0 < z.re → z.re ≤ 1 →
      ‖Q z‖ ≤ B * M z.im * H z.im ^ d / z.re^2 := by
  obtain ⟨d,B,hb,hB⟩ := point_area s
  refine ⟨d, 4*B/π, by positivity, fun z hz hz' => ?_⟩
  have sub : closedBall z (z.re/2) ⊆ disk z.im 2 := by
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm, mul_comm Complex.I _,
      sub_eq_iff_eq_add.mpr (Complex.re_add_im z).symm,Complex.norm_of_nonneg hz.le]
    linarith
  have ha : AnalyticOnNhd ℂ Q (closedBall z (z.re/2)) := by
    refine a.mono fun w hw => ?_
    have h := Complex.re_le_norm (z-w)
    rw [Complex.sub_re, ← dist_eq_norm,dist_comm] at h
    show 0 < w.re
    linarith [mem_closedBall.mp hw]
  have i := ha.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall ..)
  have mean : (∫ w in closedBall z (z.re/2), Q w) =
      (π * (z.re/2)^2 : ℝ) • Q z := by
    apply Complex.ext
    · simpa [sq] using (integral_re i).symm.trans
        (integral_harmonic_closedBall (by positivity) (fun w hw => (ha w hw).harmonicAt_re))
    · simpa [sq] using (integral_im i).symm.trans
        (integral_harmonic_closedBall (by positivity) (fun w hw => (ha w hw).harmonicAt_im))
  apply le_of_mul_le_mul_left _ (show 0 < π * (z.re/2)^2 by positivity)
  calc
    _ = ‖∫ w in closedBall z (z.re/2), Q w‖ := by
      rw [mean,norm_smul, norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ ∫ w in closedBall z (z.re/2), ‖Q w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in disk z.im 2, ‖Q w‖ :=
      setIntegral_mono_set (s.integrable.2.integrableOn_isCompact (isCompact_closedBall ..)).norm
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall sub)
    _ ≤ _ := (hB z.im).trans_eq (by field_simp; ring)

def N (d : ℕ) (t : ℝ) := M t * H t ^ d

lemma N_one (d t) : 1 ≤ N d t := one_le_mul_of_one_le_of_one_le (M_one t)
  (one_le_pow₀ (H_one t))

lemma log_shift {x y d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : 0 ≤ d) (h : x ≤ y + d) :
    1 + log x ≤ 1 + log y + d := by
  have : log x - log y ≤ d := by
    rw [← log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma exp_shift {x y d : ℝ} (hy : 1 ≤ y) (hd : 0 ≤ d) (h : x ≤ y + d) :
    x ≤ y * exp d := by
  nlinarith [add_one_le_exp d]

lemma N_shift (d : ℕ) (y t : ℝ) : N d y ≤ N d t * exp ((1+d)*|y-t|) := by
  have _ := H_one y
  have _ := M_one t
  have hm : M y ≤ M t + |y-t| :=
    log_shift (by linarith [abs_nonneg y]) (by linarith [abs_nonneg t]) (by positivity)
      (by linarith [abs_sub_abs_le_abs_sub y t])
  have hh : H y ≤ H t + |y-t| := log_shift (M_one y) (M_one t) (by positivity) hm
  calc
    _ ≤ M t * exp |y-t| * (H t * exp |y-t|)^d := by
      unfold N
      gcongr
      · exact exp_shift (M_one t) (by positivity) hm
      · exact exp_shift (H_one t) (by positivity) hh
    _ = _ := by rw [mul_pow,N,add_mul,one_mul,exp_add,exp_nat_mul]; ring

def l (t : ℝ) := 1/(2 * H t)
def r (t : ℝ) := 1/2 + l t

lemma l_pos (t) : 0 < l t := one_div_pos.mpr (mul_pos (by norm_num) (H_pos t))
lemma lr (t) : l t < r t := by unfold r; linarith
lemma l_half (t) : l t ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [H_one t])
lemma r_one (t) : r t ≤ 1 := by unfold r; linarith [l_half t]

def frac (x : ℝ) := max (1-2*x) 0

lemma N_shift_loss (d : ℕ) (x t : ℝ) :
    N d t ^ (2 * (r t - x)) ≤ exp (1+d) * N d t ^ frac x := by
  have _ := N_one d t
  have _ := M_one t
  have _ := H_one t
  have he : N d t ^ (1 / H t) ≤ exp (1+d) := by
    rw [rpow_def_of_pos (by positivity), exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by positivity),
      N, log_mul (by positivity) (by positivity), log_pow]
    have h : log (M t) ≤ H t := by unfold H; linarith
    nlinarith [log_le_sub_one_of_pos (H_pos t)]
  calc
    _ ≤ N d t ^ (1 / H t + frac x) := by
      gcongr
      rw [show 1 / H t = 2*l t by unfold l; field_simp]
      unfold r frac
      linarith [le_max_left (1-2*x) 0]
    _ ≤ _ := by rw [rpow_add (by positivity)]; gcongr

def damp (Q : ℂ → ℂ) (t : ℝ) (w : ℂ) :=
  Q w * Complex.exp ((w - Complex.I * t)^2)

lemma norm_damp (t : ℝ) (w : ℂ) :
    ‖damp Q t w‖ = ‖Q w‖ * exp (w.re^2 - (w.im-t)^2) := by
  simp [damp, Complex.norm_exp, sq]

open Complex.HadamardThreeLines

lemma damp_bound (s : Geometry v b Q) (a : AnalyticOnNhd ℂ Q right) :
    ∃ d : ℕ, ∃ B > 0, ∀ t, ∀ w ∈ verticalClosedStrip (l t) (r t),
      ‖damp Q t w‖ ≤ B * H t * N d t := by
  obtain ⟨d,B,hb,hB⟩ := point s a
  refine ⟨d+1,B * 4 * exp (1+(1+d)^2), by positivity, ?_⟩
  intro t w hw
  have hw₁ := (l_pos t).trans_le hw.1
  have hw₂ := hw.2.trans (r_one t)
  have _ := l_pos t
  have _ := N_one d t
  have _ := H_one t
  rw [norm_damp]
  have hq : ‖Q w‖ ≤ B * (N d t * exp ((1+d)*|w.im-t|)) / l t^2 := by
    refine (hB w hw₁ hw₂).trans ?_
    rw [mul_assoc]
    gcongr _ * ?_ / ?_ ^ _
    · exact N_shift d w.im t
    · exact hw.1
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (exp_pos _).le
    _ = B / l t^2 * N d t * exp ((1+d)*|w.im-t| + (w.re^2 - (w.im-t)^2)) := by
      rw [exp_add]; ring
    _ ≤ B / l t^2 * N d t * exp (1+(1+d)^2) := by
      gcongr _ * exp ?_
      nlinarith [sq_nonneg ((1+(d:ℝ)) - |w.im-t|),sq_abs (w.im-t)]
    _ = _ := by unfold N l; rw [one_div,inv_pow,div_inv_eq_mul]; ring

lemma interpolate (s : Geometry v b Q) (a : AnalyticOnNhd ℂ Q right)
    (h : Absolute L Q n) :
    ∃ d : ℕ, ∃ B > 0, ∀ t, ∀ z ∈ verticalClosedStrip (l t) (r t),
      z.im = t → ‖Q z‖ ≤ B * H t * N d t ^ frac z.re := by
  obtain ⟨d,B,hb,hB⟩ := damp_bound s a
  obtain ⟨C,hc,hC⟩ := h
  let D := max B (2*C*exp 1)
  have bd : B ≤ D := le_max_left ..
  have cd : 2*C*exp 1 ≤ D := le_max_right ..
  have hd := hb.trans_le bd
  refine ⟨d,D * exp (1+d),by positivity,?_⟩
  intro t z hz he
  have _ := H_one t
  have _ := N_one d t
  have left (w) (hw : w ∈ verticalClosedStrip (l t) (r t)) :
      ‖damp Q t w‖ ≤ D * H t * N d t := (hB t w hw).trans (by gcongr)
  have high (w : ℂ) (hw : w.re = r t) :
      ‖damp Q t w‖ ≤ D * H t := by
    rw [norm_damp,hw]
    calc
      _ ≤ C * (2 * H t) * exp 1 := by
        gcongr
        · exact (hC _ (by linarith) _ hw.ge).1
        · nlinarith [r_one t,(l_pos t).trans (lr t)]
      _ = 2*C*exp 1 * H t := by ring
      _ ≤ _ := by gcongr
  have cl : closure (verticalStrip (l t) (r t)) ⊆ {z : ℂ | l t ≤ z.re} :=
    closure_minimal (fun _ hw => hw.1.le) (isClosed_le continuous_const Complex.continuous_re)
  have hc : DiffContOnCl ℂ (damp Q t) (verticalStrip (l t) (r t)) := by
    refine DifferentiableOn.diffContOnCl
      ((a.differentiableOn.mono (fun _ hw => (l_pos t).trans_le (cl hw))).mul ?_)
    fun_prop
  have hi := norm_le_interp_of_mem_verticalClosedStrip' (lr t) hz hc
    ⟨_, forall_mem_image.mpr left⟩
    (fun w (hw : w.re = _) => left w ⟨hw.ge,hw.le.trans (lr t).le⟩) high
  calc
    _ ≤ ‖damp Q t z‖ := by
      rw [norm_damp,he]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (by simp; positivity))
    _ ≤ _ := hi
    _ = D * H t * N d t ^ (2 * (r t - z.re)) := by
      rw [mul_rpow (by positivity) (by positivity),mul_right_comm,← rpow_add (by positivity),
        sub_add_cancel, rpow_one, show r t - l t = 1/2 by unfold r; ring]
      rw [show 1-(z.re-l t)/(1/2) = 2*(r t-z.re) by unfold r; ring]
    _ ≤ D * H t * (exp (1+d) * N d t ^ frac z.re) := by
      exact mul_le_mul_of_nonneg_left (N_shift_loss ..) (by positivity)
    _ = _ := by ring

lemma integrate (s : Geometry v b Q) (a : AnalyticOnNhd ℂ Q right)
    (h : Absolute L Q n) (e : ∀ z ∈ right, HasDerivAt L (Q z) z) :
    ∃ d : ℕ, ∃ B > 0, ∀ t, ∀ z : ℂ, z.im = t → l t ≤ z.re →
      ‖Q z‖ ≤ B * H t * N d t ^ frac z.re ∧
      ‖L z‖ ≤ B + n * log (2 * H t) +
        B * H t * N d t ^ frac z.re * max (r t-z.re) 0 := by
  obtain ⟨d,B,hb,hB⟩ := interpolate s a h
  obtain ⟨C,hc,hC⟩ := h
  let D := max B (2*C)
  have bd : B ≤ D := le_max_left ..
  have cd : 2*C ≤ D := le_max_right ..
  have hd := hb.trans_le bd
  refine ⟨d,D,hd,?_⟩
  intro t
  have _ := H_one t
  have _ := N_one d t
  have bound (z : ℂ) (hz : l t ≤ z.re) (hy : z.im = t) :
      ‖Q z‖ ≤ D * H t * N d t ^ frac z.re := by
    rcases le_total z.re (r t) with hx|hx
    · refine (hB t z ⟨hz,hx⟩ hy).trans ?_
      gcongr
    · calc
        _ ≤ C * (2 * H t) := (hC _ (by linarith) _ hx).1
        _ ≤ D * H t := by rw [← mul_assoc,mul_comm C]; gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity)
          (one_le_rpow (N_one d t) (le_max_right _ _))
  intro z hy hz
  refine ⟨bound z hz hy, ?_⟩
  let δ := max (r t-z.re) 0
  have dn : 0 ≤ δ := le_max_right ..
  let w := z + (δ:ℂ)
  have wx : r t ≤ w.re := by simpa [w] using (sub_le_iff_le_add'.mp (le_max_left _ _))
  let U := {u : ℂ | z.re ≤ u.re ∧ u.im = t}
  have c : Convex ℝ U := (convex_halfSpace_re_ge _).inter
    ((convex_singleton t).linear_preimage Complex.imCLM.toLinearMap)
  calc
    _ ≤ ‖L w‖ + ‖L w - L z‖ := by simpa using norm_sub_le (L w) (L w - L z)
    _ ≤ D + n * log (2*H t) + D * H t * N d t ^ frac z.re * ‖w-z‖ := by
      refine add_le_add ((hC _ (by linarith) _ wx).2.trans (by linarith))
        (c.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu => (e _ ((l_pos t).trans_le (hz.trans hu.1))).hasDerivWithinAt)
          ?_ ⟨le_rfl,hy⟩ (by simp [U,w,dn,hy]))
      intro u hu
      refine (bound u (hz.trans hu.1) hu.2).trans ?_
      unfold frac
      gcongr _ * _ ^ max (_ - _ * ?_) _
      exact hu.1
    _ = _ := by rw [show w-z = (δ:ℂ) by simp [w], Complex.norm_of_nonneg dn]

lemma bounds (s : Geometry v b Q) (a : AnalyticOnNhd ℂ Q right)
    (h : Absolute L Q n) (e : ∀ z ∈ right, HasDerivAt L (Q z) z) :
    (∃ (C : ℕ) (B : ℝ), 0 < C ∧ 0 < B ∧ ∀ z : ℂ, 1 / H z.im ≤ z.re →
      ‖Q z‖ + ‖L z‖ ≤ B * M z.im ^ frac z.re * H z.im ^ C) ∧
    ∃ B : ℝ, ∀ z : ℂ, 1/2 ≤ z.re →
      ‖Q z‖ ≤ B * H z.im ∧ exp ‖L z‖ ≤ B * H z.im ^ n := by
  obtain ⟨d,B,hb,hB⟩ := integrate s a h e
  constructor
  · refine ⟨d+1,3*B + 2*n,by omega,by positivity,?_⟩
    suffices ∀ t, ∀ z : ℂ, z.im = t → 1/H t ≤ z.re →
        ‖Q z‖ + ‖L z‖ ≤ (3*B+2*n) * M t ^ frac z.re * H t ^ (d+1) from
      fun z => this _ z rfl
    intro t z hy hz
    have _ := H_one t
    have _ := M_one t
    have _ := one_le_rpow (N_one d t) (show 0 ≤ frac z.re from le_max_right ..)
    have lz : l t ≤ z.re := le_trans (one_div_le_one_div_of_le (H_pos t) (by linarith)) hz
    have zp := (l_pos t).trans_le lz
    obtain ⟨hq,hl⟩ := hB t z hy lz
    calc
      _ ≤ _ := add_le_add hq hl
      _ ≤ B * H t * N d t ^ frac z.re + (B * (H t * N d t ^ frac z.re) +
          n * (2 * (H t * N d t ^ frac z.re)) + B * H t * N d t ^ frac z.re) := by
        gcongr _ + (?_ + _ * ?_ + ?_)
        · exact le_mul_of_one_le_right hb.le (by nlinarith)
        · nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 2*H t)]
        · exact mul_le_of_le_one_right (by positivity) (max_le (by linarith [r_one t]) (by simp))
      _ = (3*B+2*n) * H t * (M t ^ frac z.re * (H t ^ d)^frac z.re) := by
        rw [N,mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ (3*B+2*n) * H t * (M t ^ frac z.re * (H t ^ d)^(1:ℝ)) := by
        gcongr
        · exact one_le_pow₀ (H_one t)
        · exact max_le (by linarith) (by simp)
      _ = _ := by rw [rpow_one]; ring
  · refine ⟨max B (exp (B+B/2) * 2^n), fun z hz => ?_⟩
    have _ := H_one z.im
    have hx := hB z.im z rfl ((l_half _).trans hz)
    rw [frac,max_eq_right (by linarith : _ ≤ (0:ℝ)), rpow_zero,mul_one] at hx
    refine ⟨hx.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),?_⟩
    have he : max (r z.im - z.re) 0 ≤ l z.im :=
      max_le (by unfold r; linarith) (l_pos _).le
    have hl : ‖L z‖ ≤ (B+B/2) + n*log (2 * H z.im) := by
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ B * H z.im by positivity)
      rw [show B * H z.im * l z.im = B/2 by unfold l; field_simp] at hh
      linarith [hx.2]
    refine (exp_le_exp.mpr hl).trans ?_
    rw [exp_add,exp_nat_mul,exp_log (by positivity),mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

lemma subpower {C : ℕ} {D B ε : ℝ} (hb : 0 < B) (hd : (C:ℝ)/2 < D) (hp : 0 < ε) :
    ∃ T, ∀ t, T ≤ |t| → 0 < |t| ∧ ∀ x, D * log (H t) / H t ≤ x →
      1/H t ≤ x ∧ B * M t ^ frac x * H t ^ C ≤ log |t| * ε := by
  have dp : 0 < D := lt_of_le_of_lt (by positivity) hd
  have tm : Tendsto M atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop))
  have th : Tendsto H atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp tm)
  have t₁ := ((tendsto_log_atTop.comp th).const_mul_atTop dp).eventually (eventually_ge_atTop 1)
  have t₂ : Tendsto (fun t => D * (log (H t) / H t)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp th).const_mul D
  have t₃ : Tendsto (fun t => B * exp 1 * (H t ^ (-(2*D-C)))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by linarith : 0 < 2*D-C)).comp th).const_mul (B*exp 1))
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_ge_atTop 2).and ((tendsto_log_atTop.eventually (eventually_ge_atTop 2)).and
      (t₁.and ((t₂.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
        (t₃.eventually (ge_mem_nhds (by positivity : (0:ℝ)<ε/2)))))))
  refine ⟨T,fun t ht => ?_⟩
  have h : H |t| = H t := by simp [H,M]
  specialize hT |t| ht
  simp only [Function.comp_apply,h, ← mul_div_assoc] at hT
  obtain ⟨hy,hlog,h₁,h₂,h₃⟩ := hT
  have yp : 0 < |t| := by linarith
  have hm : M t ≤ 2 * log |t| := by
    have hl := log_le_log (by positivity) (by linarith : 2 + |t| ≤ 2 * |t|)
    rw [log_mul (by positivity) yp.ne'] at hl
    unfold M
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have _ := M_one t
  have _ := H_one t
  refine ⟨yp, fun x hx => ⟨le_trans (by gcongr) hx, ?_⟩⟩
  let u := D * log (H t) / H t
  have hu : M t ^ (1-2*u) = M t * exp (2*u) * H t ^ (-2*D) := by
    rw [rpow_def_of_pos (by positivity),rpow_def_of_pos (by positivity)]
    nth_rw 2 [← exp_log (M_pos t)]
    rw [← exp_add,← exp_add]
    congr 1
    have he : u * H t = D * log (H t) := div_mul_cancel₀ _ (by positivity)
    unfold H at he ⊢
    linear_combination -2 * he
  calc
    _ ≤ B * M t ^ (1-2*u) * H t ^ C := by
      gcongr
      exact max_le (by unfold u; linarith) (by unfold u; linarith)
    _ = M t * (B * exp (2*u) * H t ^ (-(2*D-C))) := by
      rw [hu,show -(2*D-C) = -2*D + C by ring,rpow_add (by positivity),rpow_natCast]
      ring
    _ ≤ (2 * log |t|) * (B * exp 1 * H t ^ (-(2*D-C))) := by
      gcongr
      unfold u
      linarith
    _ ≤ (2 * log |t|) * (ε/2) := by gcongr
    _ = _ := by ring

lemma estimates (s : Geometry v b Q) (h : Absolute L Q n)
    (a : AnalyticOnNhd ℂ L right) (e : EqOn (deriv L) Q right) :
    RightEstimates L Q n := by
  have q := a.deriv.congr (isOpen_lt continuous_const Complex.continuous_re) e
  obtain ⟨⟨C,B,hc,hb,main⟩,deg⟩ := bounds s q h
    (fun z hz => e hz ▸ (a z hz).differentiableAt.hasDerivAt)
  refine ⟨⟨_,_,hc,main,fun D hd ε hp => ?_⟩,deg⟩
  obtain ⟨T,hT⟩ := subpower hb hd hp
  refine ⟨T,fun z hz hx => ?_⟩
  obtain ⟨ht,h⟩ := hT _ hz
  obtain ⟨hx,he⟩ := h _ hx
  rw [rpow_def_of_pos ht,exp_le_exp]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((main z hx).trans he)

end Lines
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
