module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.HardProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Atomic kernel estimates

Fourier expansion in the fiber coordinate turns left quantization into
a sum of point-dependent weights times translations. Here we prove the
basic decay and expansion for these weights. Although the symbol is
supported at fiber radius R, the expansion cube may be arbitrarily
large, so we must track the volume factor in each coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ}

namespace Atom

def Param (p R D : ℝ) := 0 < p ∧ p ≤ R ∧ 4*R ≤ D

section

variable {p R D : ℝ}

namespace Param

theorem ppos (h : Param p R D) : 0 < p := h.1

theorem Rpos (h : Param p R D) : 0 < R := h.1.trans_le h.2.1

theorem Dpos (h : Param p R D) : 0 < D := by linarith [h.Rpos, h.2.2]

theorem large (h : Param p R D) : 1 ≤ D/p := (le_div_iff₀ h.ppos).mpr (by
  linarith [h.ppos, h.2.1, h.2.2])

theorem small (h : Param p R D) : R/D ≤ 1/4 := (div_le_iff₀ h.Dpos).mpr (by linarith [h.2.2])

theorem weight (h : Param p R D) (d) (k : Λ n) : 0 < atomWeight p R D d k := by
  have := h.ppos
  have := h.Rpos
  have := h.Dpos
  unfold atomWeight
  positivity

theorem sum_weight (h : Param p R D) (s : Finset (Λ n)) :
    (∑ k ∈ s, atomWeight p R D (n+1) k) ≤ (4*(R/p))^n / (1 - 1/2) * 1 := by
  have hp := h.ppos
  have hR := h.Rpos
  have hD := h.Dpos
  let v := fun k : Λ n => (1 + ‖freq k‖ * (p/D))⁻¹
  have vp (k) : 0 < v k := by unfold v; positivity
  have v1 (k) : v k ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  refine sum_le_of_shell (by norm_num) (by norm_num) (by positivity) vp ?_
    s zero_le_one (fun k _ => v1 k)
  intro k t ht
  have hv := vp k
  have hs : t ⊆ freqBall n (2*(D/p)/v k) := by
    intro j hj
    have hlt := (lt_inv_comm₀ (by positivity) (by positivity)).mp (ht j hj).1
    rw [mul_inv_rev, one_div, inv_inv (2 : ℝ)] at hlt
    rw [mem_freqBall]
    calc
      ‖freq j‖ = (‖freq j‖ * (p/D)) * (D/p) := by field_simp
      _ ≤ ((v k)⁻¹ * 2) * (D/p) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j ∈ t, (R/D)^n * (v k)^(n+1) := Finset.sum_le_sum fun j hj => by
      rw [atomWeight, div_eq_mul_inv _ (_ ^ (n+1)), ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (vp j).le (ht j hj).2 _) (by positivity)
    _ ≤ (2 * (2*(D/p)/v k))^n * ((R/D)^n * (v k)^(n+1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hs)) (card_freqBall_le'
        ((le_div_iff₀ hv).mpr (by linarith [h.large, v1 k])))
    _ = _ := by
      rw [pow_succ, ← mul_assoc _ _ (v k), ← mul_assoc, ← mul_pow, ← mul_pow]
      congr 2
      field_simp
      ring

end Param

end

theorem sum_atomWeight {p R D : Hy ℝ} (hr : Ev (Param p R D)) (s : Hy (Finset (Λ n))) :
    ∑ k ∈ s, atomWeight p R D (n+1) k ≲ (R/p)^n :=
  .trans (.of_le (hr.mono fun h => Finset.sum_nonneg fun _ _ => (h.weight ..).le)
    (hr.mono fun h => h.sum_weight s)) (by simp only [mul_pow]; fgrow [])

/-! ## Centered cube -/

open Metric MeasureTheory

def mid : V n := fun _ => 1/2
def res (D : ℝ) (f : V n → ℂ) (y : V n) := f (D • (y - mid))
def coeff (D : ℝ) (f : V n → ℂ) (k : Λ n) := osc k mid * analyze (res D f) k

theorem atom_entry {I J : Type} (D : ℝ) (a : MSym n I J) (k : Λ n) (x : V n) (j i) :
    atom D a k x j i = coeff D (fun ξ => a (x, ξ) j i) k := by rw [atom]; rfl

theorem cube : Icc (0 : V n) 1 = closedBall mid (1/2) := by
  ext x
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
  constructor
  · intro h i
    rw [Pi.sub_apply, mid, Real.norm_eq_abs, abs_le]
    have := show 0 ≤ x i from h.1 i
    have := show x i ≤ 1 from h.2 i
    constructor <;> linarith
  · simp only [Pi.sub_apply, mid, Real.norm_eq_abs, abs_le]
    exact fun h => ⟨fun i => show 0 ≤ x i by linarith [(h i).1],
      fun i => show x i ≤ 1 by linarith [(h i).2]⟩

section

variable {f : V n → ℂ} {p R D : ℝ} {d : ℕ}

theorem res_support (h : Param p R D) (hs : ∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ R) :
    Function.support (res D f) ⊆ closedBall mid (R/D) :=
  fun _ hx => mem_closedBall.mpr ((le_div_iff₀ h.Dpos).mpr (by
    simpa only [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos h.Dpos, mul_comm]
      using hs _ hx))

def Interior (f : V n → ℂ) := Function.support f ⊆ closedBall mid (1/4)

theorem interior_res (h : Param p R D) (hs : ∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ R) : Interior (res D f) :=
  (res_support h hs).trans (closedBall_subset_closedBall h.small)

namespace Interior

theorem compact (hf : Interior f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hf

theorem period (hf : Interior f) {x} (hx : dist x mid ≤ 1/2) : periodSum f x = f x :=
  periodSum_eq_ball hf (by linarith)

theorem analyze_eq (hf : Interior f) (hc : Continuous f) :
    analyze f = analyze (periodSum f) := by
  refine analyze_congr (integrable_tvol hc) ?_
  rw [tvol, cube]
  exact (ae_restrict_mem measurableSet_closedBall).mono fun _ hx => (hf.period hx).symm

theorem interior_pd (hf : Interior f) (i : Fin n) : Interior (pd i f) := by
  intro x hx
  exact closure_minimal hf isClosed_closedBall (support_fderiv_subset ℝ (fun h =>
    hx (by rw [pd, h]; rfl)))

theorem pd_eq (hf : Interior f) (hc : ContDiff ℝ 1 f) (i : Fin n) (k : Λ n) :
    analyze (pd i f) k = Complex.I * freq k i * analyze f k := by
  have hc' : Continuous (pd i f) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [(hf.interior_pd i).analyze_eq hc', hf.analyze_eq hc.continuous,
    ← pd_periodSum hf.compact (hc.differentiable one_ne_zero),
    analyze_pd (tper_periodSum _) (contDiff_periodSum hf.compact hc)]
  rfl

theorem approximation (hf : Interior f) (hc : ContDiff ℝ (↑(n+1 : ℕ)) f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Finset (Λ n) in atTop, ∀ x, dist x mid ≤ 1/2 →
      ‖f x - ∑ k ∈ s, osc k x * analyze f k‖ ≤ ε := by
  have hd := contDiff_periodSum hf.compact hc
  have hp := tper_periodSum f
  have hs := summable_analyze hp hd (by push_cast; linarith)
  filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoUniformly_synth hs) ε hε] with s h x hx
  rw [hf.analyze_eq hc.continuous, ← dist_eq_norm, ← hf.period hx]
  exact (by simpa only [synth_analyze hp hd.continuous hs] using (h x).le)

end Interior

theorem res_cd {d} (hc : ContDiff ℝ d f) : ContDiff ℝ d (res D f) :=
  hc.comp (by fun_prop)

theorem approximation (h : Param p R D) (hs : ∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hc : ContDiff ℝ (↑(n+1 : ℕ)) f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Finset (Λ n) in atTop, ∀ x, ‖x‖ ≤ D/2 →
      ‖f x - ∑ k ∈ s, osc k (D⁻¹ • x) * coeff D f k‖ ≤ ε := by
  filter_upwards [(interior_res h hs).approximation (res_cd hc) hε] with s he x hx
  have h' : dist (D⁻¹ • x + mid) mid ≤ 1/2 := by
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos h.Dpos, inv_mul_le_iff₀ h.Dpos]
    linarith
  simpa only [res, coeff, add_sub_cancel_right, smul_inv_smul₀ h.Dpos.ne', osc_at_add,
    mul_assoc] using he _ h'

end

def col (D : ℝ) (a : PS n → ℂ) (k : Λ n) (x : V n) : ℂ :=
  coeff D (fun ξ => a (x, ξ)) k

def Short (R : ℝ) (a : PS n → ℂ) := ∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R

section

variable {p R D : ℝ} {a : PS n → ℂ}

theorem Short.diff (ha : Short R a) (i : Fin n) : Short R (pξ i a) := by
  have hs : Function.support a ⊆ {z | ‖z.2‖ ≤ R} := fun z => ha z.1 z.2
  intro x ξ h
  exact closure_minimal hs (isClosed_le continuous_snd.norm continuous_const)
    (support_fderiv_subset ℝ (a := (x, ξ)) fun e => h (by rw [pξ, e]; rfl))

theorem pd_res (hc : ContDiff ℝ 1 a) (x : V n) (i : Fin n) :
    pd i (res D fun ξ => a (x, ξ)) = (D : ℂ) • res D fun ξ => pξ i a (x, ξ) := by
  funext y
  let u := fun y : V n => (x, D • (y - mid))
  change pd i (a ∘ u) y = _
  have hd : HasFDerivAt (𝕜 := ℝ) u _ y :=
    (hasFDerivAt_const x y).prodMk (((hasFDerivAt_id y).sub_const mid).const_smul D)
  rw [pd, ((hc.differentiable one_ne_zero _).hasFDerivAt.comp y hd).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Pi.smul_apply, Complex.coe_smul, res, pξ, ← map_smul]
  congr 1
  exact Prod.ext (smul_zero D).symm rfl

theorem col_diff (h : Param p R D) (hs : Short R a)
    (hc : ContDiff ℝ 1 a) (x : V n) (i : Fin n) (k : Λ n) :
    (Complex.I * freq k i) * col D a k x = D * col D (pξ i a) k x := by
  have he := (interior_res h (hs x)).pd_eq (res_cd (hc.comp
    (contDiff_const.prodMk contDiff_id))) i k
  rw [pd_res hc, map_smul, Pi.smul_apply, smul_eq_mul] at he
  unfold col coeff
  rw [mul_left_comm, ← he, mul_left_comm]

end

theorem coeff_integral {p R D : ℝ} (h : Param p R D)
    {f : V n → ℂ} (hs : ∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ R) (hc : Continuous f) (k : Λ n) :
    coeff D f k =
      ∫ y in closedBall mid (R/D), osc k mid * osc (-k) y * f (D • (y - mid)) := by
  have hd : Continuous (res D f) := hc.comp (by fun_prop)
  rw [coeff, analyze_eq (integrable_tvol hd), tvol, cube,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall
      (closedBall_subset_closedBall (h.small.trans (by norm_num)))]
  · simp only [mul_assoc, integral_const_mul, res]
  · intro y hy
    exact mul_eq_zero_of_right _ (Function.notMem_support.mp
      (mt (fun hy => res_support h hs hy) hy.2))

/-! ## Decay -/

section

variable {b : Budget} {p q A R D : Hy ℝ}

structure Decays (b : Budget) (p q A R D : Hy ℝ) (a : Hy (PS n → ℂ)) : Prop where
  good (x ξ : Hy (V n)) : GoodAt b p q A a x ξ
  short : Ev (Short R a)
  param : Ev (Param p R D)
  nz : Ev (q ≠ 0)

variable {a : Hy (PS n → ℂ)}

namespace Decays

theorem diff (ha : Decays b p q A R D a) (i : Fin n) :
    Decays b p q (A*p⁻¹) R D (pξ i a) :=
  ⟨fun x ξ => (ha.good x ξ).pξ (ha.param.mono fun h => h.ppos.ne') ha.nz i,
    ha.short.mono fun h => h.diff i, ha.param, ha.nz⟩

theorem cd (ha : Decays b p q A R D a) (d : ℕ) : Ev (ContDiff ℝ d a) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun z => (ha.good z.1 z.2).cd (ha.param.mono fun h => h.ppos.ne') ha.nz d

theorem basic (ha : Decays b p q A R D a) (k : Hy (Λ n)) :
    Nice b q ((R/D)^n * A) (col D a k) := by
  have hv : volume.real (closedBall (mid : V n) (R/D)) ≲[b] (R/D)^n := by
    suffices Ev (volume.real (closedBall (mid : V n) (R/D)) = 2^n * (R/D)^n) by fgrow [this]
    refine ha.param.mono fun h => ?_
    have hr := div_nonneg h.Rpos.le h.Dpos.le
    rw [measureReal_def, Real.volume_pi_closedBall _ hr, ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin, mul_pow]
  refine Nice.congr (f := fun x => ∫ y in closedBall mid (R/D),
      osc k mid * osc (-k) y * a (x, D • (y-mid))) ?_ ?_
  · intro x d
    refine (JetAt.setIntegral_compact' (A := 1 * A) (μ := volume)
      (f := fun z y => osc k mid * osc (-k) y * a (x + q⁻¹ • z, D • (y-mid)))
      (.of_forall fun [_] => isCompact_closedBall mid (R/D)) ?_ ?_).mono (by fgrow [hv])
    · intro y _
      exact (ha.cd d).mono fun h => ((contDiff_const.mul
        ((contDiff_osc _).comp contDiff_snd)).mul (h.comp (by fun_prop))).contDiffAt
    · intro y _
      have ho : NiceAt b q 1 (fun _ => osc k mid * osc (-k) y) x :=
        .const (by simp only [norm_mul, norm_osc, mul_one]; exact .refl _)
      exact ho.mul (ha.good x (D • (y-mid))).nice_x d
  · filter_upwards [ha.param, ha.short, ha.cd 0] with _ h hs hc
    funext x
    exact (coeff_integral h (hs x) (hc.continuous.comp
      (continuous_const.prodMk continuous_id)) k).symm

theorem coordinate {v : Hy (V n)} (h : Ev (‖v‖ ≠ 0)) :
    ∃ i : Fin n, ‖v‖ ≲ v i := by
  have he : Ev (∃ i, ‖v‖ ≤ 2 * |v i|) := h.mono fun hv => by
    by_contra! hn
    have : ‖v‖ ≤ ‖v‖/2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs]; linarith [hn i]
    linarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)]
  obtain ⟨i, hi⟩ := ev_exists.mp he
  obtain ⟨j, hj⟩ := ev_eq_const_finite i
  refine ⟨j, .trans (.of_le (.of_forall (norm_nonneg _))
    (show Ev (_ ≤ 2 * |v j|) from ?_)) (by fgrow [])⟩
  filter_upwards [hi, hj] with _ hi hj
  rwa [← hj]

theorem decay (ha : Decays b p q A R D a) (k : Hy (Λ n)) (d : ℕ) :
    Nice b q (atomWeight p R D d k * A) (col D a k) := by
  induction d generalizing a A with
  | zero => simpa [atomWeight] using ha.basic k
  | succ d ih =>
    have hp := ha.param.mono fun h => h.ppos
    have hd := ha.param.mono fun h => h.Dpos
    have hu : Ev (1 + ‖freq k‖ * (p/D) ≠ 0) := by
      filter_upwards [hp, hd]; intros; positivity
    rcases bound_total ‖freq k‖ (D/p) with h | h
    · apply (ih ha).mono
      simp only [atomWeight, pow_succ]
      fgrow [hp, hd, hu, h]
    obtain ⟨i, hi⟩ := coordinate (v := freq k) (by fgrow [hp, hd, h])
    have hv : Nice b q (|D| / |freq k i|)
        (fun _ : V n => D / (Complex.I * freq k i)) :=
      Nice.const (by simp only [norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul]; exact .refl _)
    refine ((hv.mul (ih (ha.diff i))).mono ?_).congr ?_
    · simp only [atomWeight, pow_succ]
      fgrow [hp, hd, hu, h, hi]
    · have hn : Ev (freq k i ≠ 0) := by fgrow [hp, hd, h, hi]
      have hc : Ev (ContDiff ℝ 1 a) := by simpa using ha.cd 1
      filter_upwards [ha.param, ha.short, hc, hn] with _ hr hs hc hn
      funext x
      rw [div_mul_eq_mul_div, ← col_diff hr hs hc, mul_div_cancel_left₀]
      exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)

end Decays

theorem l1 (h : Ev (Param p R D)) (s : Hy (Finset (Λ n))) (A : Hy ℝ) :
    ∑ k ∈ s, |atomWeight p R D (n+1) k * A| ≲ (R/p)^n * A := by
  have he : Ev ((∑ k ∈ s, |atomWeight p R D (n+1) k * A|) =
      (∑ k ∈ s, atomWeight p R D (n+1) k) * |A|) := h.mono fun h => by
    simp only [abs_mul, abs_of_pos (h.weight ..), Finset.sum_mul]
  fgrow [he, sum_atomWeight h s]

structure Cube (b : Budget) (p R D A : Hy ℝ) (f : Hy (V n → ℂ)) : Prop where
  nice : Nice b p⁻¹ A f
  short : Ev (∀ x, f x ≠ 0 → ‖x‖ ≤ R)
  param : Ev (Param p R D)

variable {f : Hy (V n → ℂ)}

theorem Cube.decay (hf : Cube b p R D A f) (k : Hy (Λ n)) (d : ℕ) :
    ‖coeff D f k‖ ≲[b] atomWeight p R D d k * A :=
  let h : Decays b p 1 A R D (fun z => f z.2) :=
    ⟨fun _ ξ => .of_ξ (hf.nice ξ), hf.short.mono (fun h _ => h), hf.param, ev_one_ne⟩
  (h.decay k d).val 0

theorem Cube.l1 (hf : Cube b p R D A f) (s : Hy (Finset (Λ n))) :
    ∑ k ∈ s, ‖coeff D f k‖ ≲[b] (R/p)^n * A :=
  .trans (GRel.hsum fun k _ => hf.decay k _) (b.of_bound (Atom.l1 hf.param s A))

theorem Cube.approx (hf : Cube b p R D A f) (s : Hy (Finset (Λ n))) {ε : Hy ℝ}
    (hε : Ev (0 < ε)) :
    Ev (∃ t, s ⊆ t ∧ ∀ x, ‖x‖ ≤ D/2 →
      ‖f x - ∑ k ∈ t, osc k (D⁻¹ • x) * coeff D f k‖ ≤ ε) := by
  filter_upwards [hf.param, hf.short,
    hf.nice.cd (hf.param.mono fun h => inv_ne_zero h.ppos.ne') (n+1), hε] with _ h hs hc hε
  exact ((eventually_ge_atTop s).and (approximation h hs hc hε)).exists

end

end Atom

open Atom in
theorem nice_cube_expansion {b : Budget} {p R D A : Hy ℝ} {f : Hy (V n → ℂ)}
    (hf : Nice b p⁻¹ A f)
    (hs : Ev (∀ x, f x ≠ 0 → ‖x‖ ≤ R))
    (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D))
    {ε : Hy ℝ} (hε : Ev (0 < ε)) :
    ∃ s : Hy (Finset (Λ n)), ∃ c : Hy (Λ n → ℂ),
      (∑ k ∈ s, ‖c k‖ ≲[b] A*(R/p)^n) ∧
      Ev (∀ x, 2*‖x‖ ≤ D → ‖f x - ∑ k ∈ s, osc k (D⁻¹ • x)*c k‖ ≤ ε) := by
  have h : Cube b p R D A f := ⟨hf, hs, hr⟩
  obtain ⟨s, he⟩ := ev_exists.mp (h.approx ∅ hε)
  exact ⟨s, _, (h.l1 s).trans (by fgrow []), he.mono fun e x h => e.2 x (by linarith)⟩

namespace Atom

variable {b : Budget} {p q A R D P : Hy ℝ}

/-! ## Truncation -/

theorem Cube.truncate {f : Hy (V n → ℂ)} (hf : Cube b p R D A f)
    (hA : Ev (A ≠ 0)) (hP : Ev (0 < P)) {x : Hy (V n)} (hx : Ev (‖x‖ ≤ D/2)) (d : ℕ) :
    ‖f x - ∑ k ∈ freqBall n P, osc k (D⁻¹ • x)*coeff D f k‖ ≲[b]
      (D/p/P)^d * ((R/p)^n * A) := by
  have hp := hf.param.mono fun h => h.ppos
  have hD := hf.param.mono fun h => h.Dpos
  have hε : Ev (0 < |(D/p/P)^d * ((R/p)^n * A)|) := by
    filter_upwards [hp, hD, hP, hA, hf.param.mono fun h => h.Rpos] with _ hp hd hv ha hr
    positivity
  obtain ⟨s, hs⟩ := ev_exists.mp (hf.approx (freqBall n P) hε)
  let u : Hy (Λ n → ℂ) := fun k => osc k (D⁻¹ • x)*coeff D f k
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (show Ev (_ ≤
    ‖f x - ∑ k ∈ s, u k‖ + ‖∑ k ∈ s \ freqBall n P, u k‖) from
      hs.mono fun h => ?_)) (.add (.of_abs_le ?_) ?_)
  · rw [Finset.sum_sdiff_eq_sub h.1]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  · exact (hs.and hx).mono fun h => by rw [abs_norm]; exact h.1.2 x h.2
  refine .trans (GRel.norm_hsum ?_) (.trans (b.of_bound
    (Atom.l1 hf.param _ (A * (D/p/P)^d))) (by fgrow []))
  intro k hk
  have hl : Ev (P ≤ ‖freq k‖) :=
    hk.mono fun h => le_of_not_ge (mt mem_freqBall.mpr (Finset.mem_sdiff.mp h).2)
  simp only [u, norm_mul, norm_osc, one_mul]
  have hw : Ev (P * (p/D) ≤ 1 + ‖freq k‖ * (p/D)) := by
    filter_upwards [hl, hp, hD] with _ hl hp hD
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
  have hwd : (1 + ‖freq k‖ * (p/D))⁻¹ ^ d ≲ (D/p/P)^d := by
    apply Bound.pow
    fgrow [hw, hp, hD, hP]
  refine (hf.decay k (n+1+d)).trans ?_
  simp only [atomWeight, pow_add]
  simp only [inv_pow] at hwd
  fgrow [hwd]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Matrix-valued symbols in the atom estimate. -/
structure Kit (b : Budget) (p q A R D : Hy ℝ) (a : Hy (MSym n I J)) : Prop where
  good (x ξ : Hy (V n)) : GoodAt b p q A a x ξ
  short : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R)
  param : Ev (Param p R D)
  nz : Ev (q ≠ 0)

variable {a : Hy (MSym n I J)}

def expansion (D P : ℝ) (a : MSym n I J) : MSym n I J :=
  fun z => ∑ k ∈ freqBall n P, osc k (D⁻¹ • z.2) • atom D a k z.1

namespace Kit

theorem decays (ha : Kit b p q A R D a) (j i) :
    Decays b p q A R D (fun z => a z j i) :=
  ⟨fun _ _ => (ha.good _ _).entry j i, ha.short.mono fun h x ξ h' => h x ξ fun e =>
    h' (by dsimp only; rw [e]; rfl), ha.param, ha.nz⟩

theorem cube (ha : Kit b p q A R D a) (x : Hy (V n)) (j i) :
    Cube b p R D A (fun ξ => a (x, ξ) j i) :=
  ⟨fun _ => ((ha.decays j i).good _ _).nice_ξ,
    (ha.decays j i).short.mono fun h => h x, ha.param⟩

theorem atom_nice (ha : Kit b p q A R D a) (d : ℕ) (k : Hy (Λ n)) :
    Nice b q (atomWeight p R D d k * A) (atom D a k) := by
  refine Nice.pi (f := fun x j i => atom D a k x j i) (fun j => Nice.pi fun i => ?_)
  simp only [atom_entry]
  exact (ha.decays j i).decay k d

end Kit

variable [Freq]

/-- Choose a sufficient cutoff. -/
def Cut (D P : Hy ℝ) (a : Hy (MSym n I J)) : Prop :=
  ∀ (x ξ : Hy (V n)), Ev (‖ξ‖ ≤ D/2) →
    Tiny ‖a (x, ξ) - expansion D P a (x, ξ)‖

theorem Kit.cut (ha : Kit subpow p q A R D a)
    (hp : Tame p) (hR : Tame R) (hA : Tame A)
    (hP : Ev (0 < P)) (hl : D/p ≺ₛ P) :
    Cut D P a := by
  intro x ξ hξ
  refine tiny_iff_little.mpr (HardProof.of_matrix fun j i => tiny_iff_little.mp ?_)
  simp only [expansion, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    atom_entry]
  exact tiny_of_decay (by fgrow [hl, hP]) ((((hR.div hp).pow n).mul hA).1)
    (fun d => (ha.cube x j i).truncate hA.nz hP hξ d)

theorem Kit.short_cut (ha : Kit subpow p q A R D a)
    (hp : Tame p) (hR : Tame R) (hA : Tame A) :
    ∃ P : Hy ℝ, Ev (0 < P) ∧ P ≐ₛ D/p ∧ Cut D P a := by
  obtain ⟨C, hc, hc', he⟩ := subpow_uniform_visible (J := ℝ × PS n)
    (fun z => 0 < z.1 ∧ ‖z.2.2‖ ≤ D/2)
    (fun z => ‖a z.2 - expansion D z.1 a z.2‖)
    (fun z => z.1) (fun _ => D/p)
    (fun z hz hv => by
      by_contra hn
      exact hv (ha.cut hp hR hA (hz.mono And.left) hn z.2.1 _ (hz.mono And.right)))
  have hpos : Ev (0 < D/p) := ha.param.mono fun h => div_pos h.Dpos h.ppos
  have hP : Ev (0 < 2*C*(D/p)) := (hc.and hpos).mono fun h =>
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h.1)) h.2
  refine ⟨_, hP, ?_, fun x ξ hξ => by_contra fun hv => ?_⟩
  · fgrow [hc, hc']
  · have hu := he (_, x, ξ) (hP.and hξ) hv
    obtain ⟨_, hp, hP, hu⟩ := (hpos.and (hP.and hu)).exists
    dsimp only at hu
    rw [abs_of_pos hp, abs_of_pos hP] at hu
    linarith

end Atom

namespace Atom

attribute [local instance] makePacketAPI

open HardProof

variable {I J : Type}

local notation "K" => capFreq

/-! ## Acting on regular fields -/

section

variable [Freq]

theorem vast : ∃ M : Hy ℝ, Ev (0 < M) ∧ 1 ≺[poly] M := by
  obtain ⟨M, h, hn⟩ := (poly).proper'
  exact ⟨M, h, fun hb => hn (poly.bound_one.mp hb)⟩

theorem under_vast {M x : Hy ℝ} (h : Ev (0 < M)) (hm : 1 ≺[poly] M)
    (hx : x ≲[poly] 1) : Ev (x ≤ M) := by
  have hx' : x ≺[poly] M := by fgrow [hm, hx]
  exact (hx'.strict.lt.and h).mono fun h =>
    (le_abs_self _).trans (by simpa only [abs_of_pos h.2] using h.1.le)

/-- General variant of testing two operators on plane waves. Apply decay
to sum errors even for inputs whose mode width has no common poly bound. -/
theorem test_reg [Fintype I]
    {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U W : Hy ((V n → I → ℂ) →ₗ[ℂ] (Y → E))} {f : Hy (V n → I → ℂ)}
    (hf : TReg f) (hU : Respects U) (hW : Respects W)
    (h : ∀ (k : Hy (Λ n)) (v : Hy (I → ℂ)), ‖v‖ ≲[poly] 1 →
      (¬ Spect f k → Tiny ‖v‖) →
      U (wave k v) ≋ W (wave k v)) :
    U f ≋ W f := by
  obtain ⟨M, hM, hm⟩ := vast
  have he := hf.fuzz_proj (S := portBox M) fun _ hk _ => under_vast hM hm (hk.freq_poly hf)
  refine (hU.fuzz hf (hf.realize_proj _) he.symm).trans
    (.trans ?_ (hW.fuzz (hf.realize_proj _) hf he))
  intro y
  simp only [dist_eq_norm, realize_proj_wave, map_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
  let s := (n : ℝ) + 1
  have hs : -s < -(n : ℝ) := by unfold s; linarith
  rw [tiny_iff_little]
  refine GRel.post (GRel.norm_hsum (w := fun k => sob (-s) k) ?_) ?_
  swap
  · simp only [abs_of_pos (Wt.pos ..)]
    exact .trans (.of_le (.of_forall (Finset.sum_nonneg (fun _ _ => (Wt.pos ..).le)))
      (.of_forall (sum_sob_le hs _))) (.const _)
  intro k _
  let v : Hy (I → ℂ) := vecAt k (vanalyze f)
  have hv (t : ℝ) : ‖(sob t k : ℂ) • v‖ ≲[poly] 1 := by
    refine of_pi fun i => ?_
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Wt.pos ..)]
    exact hf.vsoft i t k
  have ht (hk : ¬ Spect f k) : Tiny ‖(sob s k : ℂ) • v‖ := by
    have hz : Tiny ‖v‖ := tiny_iff_little.mpr
      (of_pi fun i => tiny_iff_little.mp (by_contra fun hn => hk (spect_vector.mpr ⟨i, .inl hn⟩)))
    have h2 := hv (s+s)
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Wt.pos ..)] at h2 ⊢
    simp only [sob_add, Wt.mul_apply] at h2
    fgrow [hz, h2]
  have hh := (h k _ (hv s) ht).norm_sub y
  have he [UIdx] : wave k ((sob s k : ℂ) • v) = (sob s k : ℂ) • wave k v :=
    funext fun _ => smul_comm ..
  simp only [he, map_smul, Pi.smul_apply, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Wt.pos ..)] at hh
  simp only [sob_neg, Wt.inv_apply]
  have hz : Ev (0 < sob s k) := .of_forall (Wt.pos ..)
  fgrow [hh, hz]

end

section
variable [Fintype I] [Fintype J]

def term (D : ℝ) (a : MSym n I J) (k : Λ n) :
    (V n → I → ℂ) →ₗ[ℂ] (V n → J → ℂ) where
  toFun f x := atom D a k x *ᵥ f (x + D⁻¹ • freq k)
  map_add' _ _ := funext fun _ => Matrix.mulVec_add ..
  map_smul' c f := funext fun x => Matrix.mulVec_smul (atom D a k x) c (f (x + D⁻¹ • freq k))

def kernel (D : ℝ) (a : MSym n I J) (s : Finset (Λ n)) := ∑ k ∈ s, term D a k

theorem kernel_apply (D : ℝ) (a : MSym n I J) (s : Finset (Λ n)) (f) (x) :
    kernel D a s f x = ∑ k ∈ s, atom D a k x *ᵥ f (x + D⁻¹ • freq k) := by
  simp only [kernel, LinearMap.sum_apply, Finset.sum_apply]; rfl

theorem kernel_wave (D P : ℝ) (a : MSym n I J) (k : Λ n) (v) (x) :
    kernel D a (freqBall n P) (wave k v) x =
      expansion D P a (x, freq k) *ᵥ wave k v x := by
  rw [kernel_apply, expansion, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : osc k (D⁻¹ • freq l) = osc l (D⁻¹ • freq k) := by
    rw [osc, osc, dotProduct_smul, dotProduct_smul, dotProduct_comm]
  rw [Matrix.smul_mulVec, wave, osc_at_add, he, mul_comm, mul_smul, Matrix.mulVec_smul]
  rfl

variable {b : Budget} {p q A B R D P : Hy ℝ} {s : Hy (Finset (Λ n))}
  {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}

theorem Kit.point (ha : Kit b p q A R D a) {x : Hy (V n)}
    (h : ∀ k : Hy (Λ n), Ev (k ∈ s) → ‖f (x + D⁻¹ • freq k)‖ ≲[b] B) :
    ‖kernel D a s f x‖ ≲[b] (R/p)^n * (A*B) := by
  simp only [kernel_apply]
  refine .trans (GRel.norm_hsum ?_) (b.of_bound (l1 ha.param s (A*B)))
  intro k hk
  exact .trans (b.of_bound (norm_mv ..))
    (by simpa only [← mul_assoc] using ((ha.atom_nice _ k).val x).mul (h k hk))

variable [Freq]

structure BoxKit (p q A R D : Hy ℝ) (a : Hy (MSym n I J)) : Prop
    extends Kit subpow p q A R D a where
  per : Ev (∀ ξ, TPer (fun x => a (x, ξ)))
  sp : Scale p
  sq : Scale q
  tR : Tame R
  tA : Tame A

namespace BoxKit

theorem atom_per (ha : BoxKit p q A R D a) :
    Ev (∀ k, TPer (atom D a k)) :=
  ha.per.mono fun h k x l => by simp only [atom, h _ x l]

theorem reg (ha : BoxKit p q A R D a) : SymReg q a :=
  ⟨ha.per, _, ha.tA, fun x ξ _ => (ha.good x ξ).rescale ha.sp.tame.nz ha.sq.tame.nz
    ha.sp.lower (.refl _)⟩

theorem kernel_reg (ha : BoxKit p q A R D a) (hf : TReg f) (s : Hy (Finset (Λ n))) :
    TReg (kernel D a s f) := by
  constructor
  · filter_upwards [ha.atom_per, hf.per] with _ h hf
    intro x k
    simp only [kernel_apply, h _ x k]
    simp_rw [add_right_comm x (grid k), hf _ k]
  · simp only [kernel, LinearMap.sum_apply]
    refine Nice.moderate (A := ∑ k ∈ s, |atomWeight p R D (n+1) k * A|) ?_ le_rfl Tame.one ?_
    · refine Nice.hsum (w := fun k => atomWeight p R D (n+1) k * A) fun k _ => ?_
      have ht := ((ha.atom_nice (n+1) k).mono_budget subpow_le_poly).mono_freq ha.nz ha.sq.tame.1
      have hx : Nice poly 1 1 (fun x => f (x + D⁻¹ • freq k)) := by
        simpa only [add_comm] using (hf.shift (D⁻¹ • freq k)).mod.nice
      exact (ht.bilinear cmatVecL hx).mono (by simp only [mul_one]; exact .refl _)
    · exact .trans (poly.of_bound (l1 ha.param s A)) (((ha.tR.div ha.sp.tame).pow n).mul ha.tA).1

theorem kernel_fuzz (ha : BoxKit p q A R D a) (s : Hy (Finset (Λ n))) (hf : f ≋ 0) :
    kernel D a s f ≋ 0 := by
  rw [Fuzz.zero_iff]
  intro x
  refine tiny_of_decay (x := Freq.N⁻¹) (by fgrow [Freq.large])
    (((ha.tR.div ha.sp.tame).pow n).mul ha.tA).1 fun d => ?_
  exact (ha.point (fun _ _ => (hf.norm _).small (Freq.tame.inv.pow d))).trans (by fgrow [])

end BoxKit

omit [Freq] in
theorem outside (a : MSym n I J) {k : Λ n} {B : ℝ} (hk : ¬ ‖freq k‖ ≤ B) (v) :
    act B 0 a (wave k v) = 0 := by
  have hz : op B 0 a (vanalyze (wave k v)) = 0 := by
    funext l
    rw [apply_sum (box_op ..).inp, Pi.zero_apply]
    refine Finset.sum_eq_zero ?_
    rintro ⟨j, i⟩ h
    have hj : j ≠ k := by
      rintro rfl
      exact hk ((boxFin_mem _ (j, i)).mp h)
    rw [vanalyze_wave, ite_eq_right hj, mul_zero]
  rw [act_apply, hz, map_zero]

omit [Freq] in
theorem outside_support {a : MSym n I J} {k : Λ n}
    (he : ∀ x, a (x, freq k) = 0) (B : ℝ) (v) :
    act B 0 a (wave k v) = 0 := by
  by_cases hk : ‖freq k‖ ≤ B
  · have hz : times (fun _ : V n => (0 : Matrix J I ℂ)) (wave k v) = 0 :=
      funext fun _ => Matrix.zero_mulVec _
    rw [act_wave_pos (m := fun _ => 0) 0 a v hk (by intro _ _; rw [qtCenter_zero, he]), hz, map_zero]
  · exact outside _ hk v

namespace BoxKit

variable {k : Hy (Λ n)} {v : Hy (I → ℂ)}

theorem act_wave (ha : BoxKit p q A R D a) (hc : R ≺ₛ K ∨ ‖freq k‖ ≺ₛ K)
    (hv : ‖v‖ ≲[poly] 1) :
    act K 0 a (wave k v) ≋
      times (fun x => a (x, freq k)) (wave k v) := by
  by_cases hk : ‖freq k‖ ≺ₛ K
  · exact act_left_wave ha.reg ha.sq hk hv
  have hr : R ≺ₛ ‖freq k‖ := by fgrow [hc.resolve_right hk, hk]
  apply Fuzz.of_eq
  filter_upwards [hr.strict.lt, ha.short] with _ hr h
  rw [abs_norm] at hr
  have he (x) : a (x, freq k) = 0 :=
    by_contra fun hn => (not_le.mpr hr) ((h x _ hn).trans (le_abs_self R))
  rw [outside_support he]
  simp only [he]
  exact (funext fun _ => Matrix.zero_mulVec _).symm

theorem act_tiny_wave (ha : BoxKit p q A R D a) (hv : Tiny ‖v‖) :
    act K 0 a (wave k v) ≋ 0 := by
  by_cases hk : Ev (‖freq k‖ ≤ K)
  · refine respects_act ha.reg ha.sq 0
      (reg_wave (.trans (.of_le (.of_forall (norm_nonneg _)) hk) capFreq_tame.1)
        (by fgrow [hv])) ?_
    rw [Fuzz.zero_iff]
    intro x
    simpa only [wave, norm_smul, norm_osc, one_mul]
  · exact .of_eq ((ev_not.mpr hk).mono fun h => outside a h v)

theorem action (ha : BoxKit p q A R D a) (cut : Cut D P a)
    (hf : TReg f) (hc : R ≺ₛ K ∨ Safe f)
    (hd : ∀ k : Hy (Λ n), Spect f k → Ev (‖freq k‖ ≤ D/2)) :
    act K 0 a f ≋ kernel D a (freqBall n P) f := by
  refine test_reg hf (respects_act ha.reg ha.sq 0)
    (fun _ _ => ha.kernel_fuzz _) fun k v hv ht => ?_
  by_cases hk : Spect f k
  · refine (ha.act_wave (hc.imp_right fun h => h.spect hk) hv).trans ?_
    intro x
    simp only [kernel_wave, dist_eq_norm]
    have hw : ‖wave k v x‖ ≲[poly] 1 := by
      simpa only [wave, norm_smul, norm_osc, one_mul]
    change Tiny ‖a (x, freq k) *ᵥ wave k v x - _‖
    simp only [← Matrix.sub_mulVec]
    exact ((cut _ _ (hd k hk)).mul_right hw).of_bound (poly.of_bound (norm_mv ..))
  · refine (ha.act_tiny_wave (ht hk)).trans (.symm (ha.kernel_fuzz _ ?_))
    rw [Fuzz.zero_iff]
    intro x
    simpa only [wave, norm_smul, norm_osc, one_mul] using ht hk

end BoxKit

end

end Atom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
