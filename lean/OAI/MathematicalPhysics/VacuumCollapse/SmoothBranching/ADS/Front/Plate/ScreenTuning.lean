module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenFreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.ScreenGlow
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Time smoothing

For low-frequency tests of the energy density we need a bound better
than pointwise on the low kernel. We have a bound in duality along
rays. Smooth in time to exploit that bound and still meet the
Lipschitz requirements of the measurement. Compare ADS Y
(early energy density as soft source).

After the time smoothing lemma and some bookkeeping, we give the
ray-by-ray comparison that will be applied around the measurement.
* `Channel`: abstract samples of the kernel on the marked ray and
  on a nearby "actual" ray (e.g. offset by the pulse).
* `send`: listen to a density in the measuring strip; use its smooth
  overlap average to pay the later radiation. Both parts of this
  kernel only use actual-ray data. Smooth the kernel of the initial
  part on a fine time scale.
* `ClearLine.sheet`, `ClearLine.flash`: this same kernel recovers,
  to high accuracy, two quantities:
  - pairing with the physical screen density, it reads the output
    radiation on the marked rays (the pulse train);
  - pairing with actual flashes, it reads their full radiation
    on the actual rays.
  For the latter, use redshift for the discrepancy between very
  late windows. In both directions use duality to undo the smoothing.
* `send_price`; `Stereo`: these kernels really can be used in
  measurement: good size (by duality, again), Lipschitz.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.Auction

open Filter Set MeasureTheory
open scoped ContDiff Real FastInstances

/-! ## Time functions -/

/-- C¹ norm envelope on the line. -/
structure Dialed (A : ℝ) (e : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ 1 e
  val (x) : |e x| ≤ A
  der (x) : |deriv e x| ≤ A

/-- C¹ with specified support. -/
structure Tone (I : Set ℝ) (e : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ 1 e
  supp : Function.support e ⊆ I

/-- Time H¹ cost. -/
def volumeH (e : ℝ → ℝ) := lpNorm e 2 volume + lpNorm (deriv e) 2 volume

section

variable {A B : ℝ} {I J : Set ℝ} {f g : ℝ → ℝ}

theorem volumeH_nonneg (f : ℝ → ℝ) : 0 ≤ volumeH f := add_nonneg lpNorm_nonneg lpNorm_nonneg

theorem Dialed.nonneg (h : Dialed A f) : 0 ≤ A := (abs_nonneg _).trans (h.val 0)

theorem Dialed.lip (h : Dialed A f) (x y : ℝ) : |f x - f y| ≤ A * |x - y| :=
  (convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => h.cd.differentiable one_ne_zero _) (fun _ _ => h.der _) (mem_univ y) (mem_univ x))

private theorem two_ind (hi : IsCompact I) (a : ℝ) :
    MemLp (I.indicator (fun _ => a)) 2 volume :=
  memLp_indicator_const _ hi.measurableSet _ (.inr hi.measure_lt_top.ne)

private theorem lp_ind (hi : IsCompact I) (a : ℝ) :
    lpNorm (I.indicator (fun _ => a)) 2 volume = |a| * √(volume.real I) := by
  rw [← toReal_eLpNorm, eLpNorm_indicator_const₀ hi.measurableSet.nullMeasurableSet
    (by norm_num) (by norm_num)]
  simp [ENNReal.toReal_rpow, Real.sqrt_eq_rpow, measureReal_def]

theorem lp_short (hi : IsCompact I) (hs : Function.support f ⊆ I)
    (hv : ∀ x, |f x| ≤ A) : lpNorm f 2 volume ≤ A * √(volume.real I) := by
  have h : 0 ≤ A := (abs_nonneg _).trans (hv 0)
  rw [← abs_of_nonneg h, ← lp_ind hi A]
  refine lpNorm_mono_real (two_ind hi A) fun x => ?_
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx]; exact hv x
  · rw [indicator_of_notMem hx, not_ne_iff.mp (mt (@hs x) hx), norm_zero]

private theorem integral_lp (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, |f x| * |g x| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs] using
    (integral_mul_norm_le_Lp_mul_Lq (f := f) (g := g) (μ := volume) .two_two
      (by simpa using hf) (by simpa using hg))

theorem sum_lp (hi : IsCompact I) (hf : MemLp f 2 volume) :
    ∫ x in I, |f x| ≤ √(volume.real I) * lpNorm f 2 volume := by
  have h := integral_lp (two_ind hi 1) hf
  rw [lp_ind hi, abs_one, one_mul] at h
  have e : (fun x => |I.indicator (fun _ => (1:ℝ)) x| * |f x|) =
      I.indicator (fun x => |f x|) := by funext x; by_cases m : x ∈ I <;> simp [m]
  rwa [e, integral_indicator hi.measurableSet] at h

theorem cost_mul_lp (hv : ∀ x, |f x| ≤ A) (hg : MemLp g 2 volume) :
    lpNorm (fun x => f x * g x) 2 volume ≤ A * lpNorm g 2 volume := by
  refine (lpNorm_mono_real (hg.norm.const_smul A) ?_).trans ?_
  · intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hv x) (abs_nonneg _)
  · have h : 0 ≤ A := (abs_nonneg _).trans (hv 0)
    exact le_of_eq (by rw [lpNorm_const_smul, lpNorm_norm hg.aestronglyMeasurable, coe_nnnorm, Real.norm_of_nonneg h])

namespace Tone
variable (h : Tone I f)
include h

theorem widen (hij : I ⊆ J) : Tone J f := ⟨h.cd, h.supp.trans hij⟩

theorem off {x : ℝ} (hx : x ∉ I) : f x = 0 := not_ne_iff.mp (mt (@h.supp x) hx)

theorem has (hi : IsCompact I) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hi h.supp

theorem diff (x : ℝ) : DifferentiableAt ℝ f x := h.cd.differentiable one_ne_zero x

theorem continuous_deriv : Continuous (deriv f) := h.cd.continuous_deriv le_rfl

theorem supp_deriv (hi : IsClosed I) : Function.support (deriv f) ⊆ I := by
  intro x hx
  by_contra nx
  have e : f =ᶠ[nhds x] 0 := (hi.isOpen_compl.eventually_mem nx).mono fun _ => h.off
  exact hx (e.deriv_eq.trans (by simp))

theorem mul_left (hg : ContDiff ℝ 1 g) : Tone I (fun x => g x * f x) :=
  ⟨hg.mul h.cd, fun _ m => h.supp (right_ne_zero_of_mul m)⟩

variable (hi : IsCompact I)

theorem memLp (hi : IsCompact I) : MemLp f 2 volume :=
  h.cd.continuous.memLp_of_hasCompactSupport (h.has hi)

include hi

theorem d_memLp : MemLp (deriv f) 2 volume :=
  h.continuous_deriv.memLp_of_hasCompactSupport (h.has hi).deriv

theorem cost (d : Dialed A f) : volumeH f ≤ 2 * (A * √(volume.real I)) := by
  rw [two_mul]
  exact add_le_add (lp_short hi h.supp d.val) (lp_short hi (h.supp_deriv hi.isClosed) d.der)

theorem mul_left_pay (d : Dialed A g) :
    volumeH (fun x => g x * f x) ≤ 2 * A * volumeH f := by
  have a := cost_mul_lp d.val (h.memLp hi)
  have b := cost_mul_lp d.der (h.memLp hi)
  have c := cost_mul_lp d.val (h.d_memLp hi)
  have m : MemLp (fun x => deriv g x * f x) 2 volume :=
    ((d.cd.continuous_deriv le_rfl).mul h.cd.continuous).memLp_of_hasCompactSupport
      (h.has hi).mul_left
  have e : deriv (fun x => g x * f x) =
      (fun x => deriv g x * f x) + fun x => g x * deriv f x :=
    funext fun x => deriv_fun_mul (d.cd.differentiable one_ne_zero x) (h.diff x)
  rw [volumeH, e, volumeH]
  refine (add_le_add a ((lpNorm_add_le m (by norm_num)).trans (add_le_add b c))).trans ?_
  linarith only [mul_nonneg d.nonneg (show 0 ≤ lpNorm (deriv f) 2 volume from lpNorm_nonneg)]

theorem holder {x y : ℝ} (hxy : x ≤ y) :
    |f y - f x| ≤ √(y - x) * volumeH f := by
  have i := sum_lp (isCompact_Icc (a := x) (b := y)) (h.d_memLp hi)
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hxy)] at i
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => (h.diff z).hasDerivAt) (h.continuous_deriv.intervalIntegrable x y),
    intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (i.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left lpNorm_nonneg) (Real.sqrt_nonneg _)))

end Tone
end

/-! ## Listening to kernels -/

def hear (f : ℝ → ℝ) (K : ℝ → ℂ) : ℂ := ∫ t, f t • K t

namespace Tone
variable {I : Set ℝ} {f g : ℝ → ℝ} (h : Tone I f)
include h

theorem integrable (hi : IsCompact I) {K : ℝ → ℂ} (k : Continuous K) :
    Integrable (fun t => f t • K t) volume :=
  (h.cd.continuous.smul k).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hi fun x hx => h.supp fun a =>
      hx (by change f x • K x = 0; rw [a, zero_smul]))

theorem sub (h' : Tone I g) : Tone I (f-g) := by
  refine ⟨h.cd.sub h'.cd, fun x hx => ?_⟩
  by_contra hn
  exact hx (by rw [Pi.sub_apply, h.off hn, h'.off hn, sub_self])

variable (hi : IsCompact I) {K L : ℝ → ℂ}
include hi

theorem sub_hear (h' : Tone I g) (k : Continuous K) :
    hear (f-g) K = hear f K - hear g K := by
  simp only [hear, Pi.sub_apply, sub_smul]
  exact integral_sub (h.integrable hi k) (h'.integrable hi k)

theorem hear_sub (k : Continuous K) (l : Continuous L) :
    hear f (K-L) = hear f K - hear f L := by
  simp only [hear, Pi.sub_apply, smul_sub]
  exact integral_sub (h.integrable hi k) (h.integrable hi l)

omit h hi in
theorem hear_lp (hf : Integrable (fun x => |f x|) volume) {C : ℝ}
    (hk : ∀ t, f t ≠ 0 → ‖K t‖ ≤ C) :
    ‖hear f K‖ ≤ (∫ t, |f t|) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.mul_const _) (.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases g : f t = 0
  · simp [g]
  exact mul_le_mul_of_nonneg_left (hk t g) (abs_nonneg _)

end Tone

/-- Kernel bound in duality, on a short interval. -/
def Dual (C : ℝ) (K : ℝ → ℂ) : Prop :=
  ∀ (f : ℝ → ℝ) (t : ℝ), Tone (Icc t (t+0.01)) f →
    ‖hear f K‖ ≤ C * √(lpNorm f 2 volume * lpNorm (deriv f) 2 volume)

/-! ## The smoothing estimate -/

/-- One-sided time average. -/
def tune (δ : ℝ) (K : ℝ → ℂ) (t : ℝ) : ℂ :=
  hear (grain δ) (fun s => K (t+s))

section
variable {δ : ℝ} (hp : 0 < δ)
include hp

theorem grain_tone : Tone (Icc 0 δ) (grain δ) :=
  ⟨(grain_smooth _).of_le (by simp), fun _ => grain_supp hp⟩

theorem grain_int : Integrable (grain δ) volume :=
  (grain_smooth _).continuous.integrable_of_hasCompactSupport
    ((grain_tone hp).has isCompact_Icc)

variable {K L : ℝ → ℂ}

theorem grain_bound {C : ℝ} (h : ∀ s ∈ Icc 0 δ, ‖K s‖ ≤ C) :
    ‖hear (grain δ) K‖ ≤ C := by
  refine (Tone.hear_lp (grain_int hp).abs (fun t ht => h t (grain_supp hp ht))).trans ?_
  simp only [abs_of_nonneg (grain_nonneg hp _), grain_total hp, one_mul, le_refl]

theorem tune_compare (k : Continuous K) (l : Continuous L) {C t : ℝ}
    (h : ∀ s ∈ Icc 0 δ, ‖K (t+s) - L (t+s)‖ ≤ C) :
    ‖tune δ K t - tune δ L t‖ ≤ C := by
  rw [tune, tune, ← (grain_tone hp).hear_sub isCompact_Icc]
  · exact grain_bound hp h
  · exact k.comp (continuous_const.add continuous_id)
  · exact l.comp (continuous_const.add continuous_id)

omit hp in
theorem tune_shift (K : ℝ → ℂ) (δ t : ℝ) :
    tune δ K t = hear (fun s => grain δ (s-t)) K := by
  rw [tune, hear, hear, ← integral_sub_right_eq_self _ t]
  simp

end

namespace Tone

theorem slide {a b : ℝ} {f : ℝ → ℝ} (h : Tone (Icc a b) f) (s : ℝ) :
    Tone (Icc (a+s) (b+s)) (fun t => f (t-s)) := by
  refine ⟨h.cd.comp (contDiff_id.sub contDiff_const), fun t ht => ?_⟩
  exact ⟨le_sub_iff_add_le.mp (h.supp ht).1, sub_le_iff_le_add.mp (h.supp ht).2⟩

private theorem lp_slide {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    lpNorm (fun t => g (t-s)) 2 volume = lpNorm g 2 volume := by
  have hc : Continuous (fun t => g (t-s)) := hg.comp (continuous_id.sub continuous_const)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hc.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
      integral_sub_right_eq_self (fun t => ‖g t‖ ^ (2:ENNReal).toReal)]

variable {r δ : ℝ} {f : ℝ → ℝ} (h : Tone (Icc 0 r) f)
include h

private theorem lp_dslide (s : ℝ) :
    lpNorm (deriv ((fun t => f (t-s)) - f)) 2 volume ≤ 2 * volumeH f := by
  have e : deriv ((fun t => f (t-s)) - f) = deriv (fun t => f (t-s)) - deriv f :=
    funext fun t => deriv_sub ((h.slide s).diff t) (h.diff t)
  rw [e]
  refine (lpNorm_sub_le ((h.slide s).d_memLp isCompact_Icc) (by norm_num)).trans ?_
  rw [funext (deriv_comp_sub_const f s), lp_slide h.continuous_deriv, ← two_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg) zero_le_two

private theorem offset_pay (hp : 0 ≤ δ) (hr : r+δ ≤ 0.01)
    {A : ℝ} (ha : 0 ≤ A) {K : ℝ → ℂ} (hd : Dual A K) (s : ℝ) (hs : s ∈ Icc 0 δ) :
    ‖hear ((fun t => f (t-s)) - f) K‖ ≤ A * √(2 * √δ) * volumeH f := by
  have ht : Tone (Icc 0 (0+0.01)) ((fun t => f (t-s)) - f) :=
    ((h.slide s).widen (Icc_subset_Icc (by simpa using hs.1) (by
      simpa using (add_le_add le_rfl hs.2).trans hr))).sub
    (h.widen (Icc_subset_Icc le_rfl (by simpa using (le_add_of_nonneg_right hp).trans hr)))
  have hl : lpNorm ((fun t => f (t-s)) - f) 2 volume ≤ √δ * volumeH f := by
    refine (lp_short isCompact_Icc (A := √δ * volumeH f) ht.supp ?_).trans ?_
    · intro x
      rw [Pi.sub_apply, abs_sub_comm]
      refine (h.holder isCompact_Icc (sub_le_self _ hs.1)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (volumeH_nonneg f))
      simpa using hs.2
    · exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (volumeH_nonneg _))
        (Real.sqrt_le_one.mpr (by rw [Real.volume_real_Icc]; norm_num))
  rw [mul_assoc]
  refine (hd _ 0 ht).trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (mul_le_mul hl (h.lp_dslide s) lpNorm_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (volumeH_nonneg _)))).trans ?_) ha)
  rw [show √δ * volumeH f * (2 * volumeH f) = 2 * √δ * volumeH f ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (volumeH_nonneg _)]

/-- Can remove mollification after pairing with a short weight. -/
theorem tune_pay (hp : 0 < δ) (hr : r+δ ≤ 0.01)
    {A : ℝ} (ha : 0 ≤ A) {K : ℝ → ℂ} (k : Continuous K) (hd : Dual A K) :
    ‖hear f (tune δ K) - hear f K‖ ≤ A * √(2 * √δ) * volumeH f := by
  let g (t s : ℝ) : ℂ := f t • (grain δ s • (K (t+s) - K t))
  have i : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (h.cd.continuous.comp continuous_fst).smul <|
        ((grain_smooth δ).continuous.comp continuous_snd).smul
          ((k.comp (continuous_fst.add continuous_snd)).sub (k.comp continuous_fst))
    · refine .of_support_subset_isCompact (K := Icc 0 r ×ˢ Icc 0 δ)
        (isCompact_Icc.prod isCompact_Icc) ?_
      intro ⟨t, s⟩ hi
      change g t s ≠ 0 at hi
      exact ⟨h.supp (fun e => hi (by simp only [g, e, zero_smul])),
        grain_supp hp (fun e => hi (by simp only [g, e, zero_smul, smul_zero]))⟩
  have e (t : ℝ) : f t • tune δ K t = (∫ s, g t s) + f t • K t := by
    have k' : Continuous (fun s => K (t+s)) := k.comp (continuous_const.add continuous_id)
    simp only [g, integral_smul]
    simp only [smul_sub]
    rw [integral_sub ((grain_tone hp).integrable isCompact_Icc k')
        ((grain_int hp).smul_const _), integral_smul_const, grain_total hp, one_smul, smul_sub,
      sub_add_cancel]
    rfl
  have il : Integrable (fun t => ∫ s, g t s) volume := i.integral_prod_left
  rw [hear, hear, funext e, integral_add il (h.integrable isCompact_Icc k),
    add_sub_cancel_right, integral_integral_swap i]
  have q (s : ℝ) : (∫ t, g t s) = grain δ s • hear ((fun t => f (t-s)) - f) K := by
    simp only [g, smul_comm _ (grain δ s), integral_smul]
    have k' : Continuous (fun t => K (t+s)) := k.comp (continuous_id.add continuous_const)
    simp only [smul_sub]
    rw [integral_sub (h.integrable isCompact_Icc k') (h.integrable isCompact_Icc k)]
    rw [hear]
    simp only [Pi.sub_apply, sub_smul]
    rw [integral_sub ((h.slide s).integrable isCompact_Icc k) (h.integrable isCompact_Icc k),
      ← integral_sub_right_eq_self (fun t => f t • K (t+s)) s]
    simp
  rw [funext q]
  exact grain_bound hp (h.offset_pay hp.le hr ha hd)
end Tone

/-! ## Bounds on the mollified coefficient -/

private theorem dial_exists {I : Set ℝ} (hi : IsCompact I) {f : ℝ → ℝ} (h : Tone I f) :
    ∃ A : ℝ, Dialed A f := by
  obtain ⟨a, ha⟩ := (h.has hi).exists_bound_of_continuous h.cd.continuous
  obtain ⟨b, hb⟩ := (h.has hi).deriv.exists_bound_of_continuous h.continuous_deriv
  exact ⟨max a b, h.cd, fun t => (ha t).trans (le_max_left ..), fun t => (hb t).trans (le_max_right ..)⟩

theorem dial_grain : ∃ A : ℝ, 0 ≤ A ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Dialed (A * δ⁻¹^2) (grain δ) := by
  let g := grain 1
  obtain ⟨A, h⟩ := dial_exists isCompact_Icc (f := g) (grain_tone one_pos)
  refine ⟨A, h.nonneg, fun δ hp hs => ⟨(grain_tone hp).cd, ?_, ?_⟩⟩
  · intro t
    have e : grain δ t = δ⁻¹ * g (t/δ) := by simp [g, grain]
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    aprice [h.val (t/δ), hp, hs]
  · intro t
    have d := ((h.cd.differentiable one_ne_zero (t/δ)).hasDerivAt.comp t
      (h := fun s => s/δ) ((hasDerivAt_id' t).div_const _)).const_mul δ⁻¹
    have e : grain δ = fun y => δ⁻¹ * (g ∘ (· / δ)) y := by funext y; simp [g, grain]
    rw [e, d.deriv]
    aprice [h.der (t/δ), hp]

theorem Dialed.slide {A : ℝ} {f : ℝ → ℝ} (h : Dialed A f) (t : ℝ) :
    Dialed A (fun s => f (s-t)) :=
  ⟨h.cd.comp (contDiff_id.sub contDiff_const), fun _ => h.val _, fun s => by
    rw [deriv_comp_sub_const]; exact h.der _⟩

section
variable {δ B : ℝ} (hp : 0 < δ) (hs : δ ≤ 0.01) (db : Dialed B (grain δ))
    {K : ℝ → ℂ}
include hp hs db

theorem Dual.tuned {A : ℝ} (hd : Dual A K) (ha : 0 ≤ A) (t : ℝ) :
    ‖tune δ K t‖ ≤ A * (B * √δ) := by
  rw [tune_shift]
  have h := (grain_tone hp).slide t
  refine (hd _ t (h.widen (Icc_subset_Icc (by rw [zero_add])
    (by rwa [add_comm, add_le_add_iff_left])))).trans
      (mul_le_mul_of_nonneg_left ?_ ha)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg db.nonneg (Real.sqrt_nonneg _), ?_⟩
  have v : volume.real (Icc (0+t) (δ+t)) = δ := by
    rw [Real.volume_real_Icc, add_sub_add_right_eq_sub, sub_zero, max_eq_left hp.le]
  rw [sq]
  exact mul_le_mul
    (by simpa only [v] using lp_short isCompact_Icc h.supp (db.slide t).val)
    (by simpa only [v] using lp_short isCompact_Icc (h.supp_deriv isClosed_Icc) (db.slide t).der)
    lpNorm_nonneg (mul_nonneg db.nonneg (Real.sqrt_nonneg _))

/-- Time variation on the strip. -/
theorem tune_time {A : ℝ} (k : Continuous K)
    (hk : ∀ s ∈ Icc 0 1, ‖K s‖ ≤ A) {t u : ℝ}
    (ht : t ∈ Icc 0 0.5) (hu : u ∈ Icc 0 0.5) :
    ‖tune δ K t - tune δ K u‖ ≤ B * |t-u| * A := by
  have span {v : ℝ} (hv : v ∈ Icc 0 0.5) :=
    ((grain_tone hp).slide v).widen (Icc_subset_Icc (by simpa using hv.1)
      (show δ+v ≤ 1 by linarith only [hv.2, hs]))
  rw [tune_shift, tune_shift, ← (span ht).sub_hear isCompact_Icc (span hu) k]
  rw [hear, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs => by rw [((span ht).sub (span hu)).off hs, zero_smul])]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := B * |t-u| * A) isCompact_Icc.measure_lt_top ?_).trans ?_
  · intro s hs
    rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
    refine mul_le_mul ((db.lip _ _).trans ?_) (hk _ hs) (norm_nonneg _)
      (mul_nonneg db.nonneg (abs_nonneg _))
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one]

end

theorem cont_bus {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℂ} {I : Set ℝ} (hi : IsCompact I)
    (c : Continuous (Function.uncurry f))
    (h : ∀ x, Function.support (f x) ⊆ I) :
    Continuous (fun x => ∫ t, f x t) :=
  (continuous_parametric_integral_of_continuous c hi).congr
    (fun x => setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hn => not_ne_iff.mp (mt (@h x _) hn)))

theorem tune_cont {δ : ℝ} (hp : 0 < δ) {K : ℝ → ℂ} (k : Continuous K) :
    Continuous (tune δ K) :=
  cont_bus isCompact_Icc
    (((grain_smooth δ).continuous.comp continuous_snd).smul
      (k.comp (continuous_fst.add continuous_snd)))
    (fun _ _ h => grain_supp hp (fun e => h (by simp [e])))

/-! ## Combining the two windows -/

open Years
section
variable [Request] [Design] [Moment]

/-- Kernel used in measurement: smoothed through the opening,
plus the response `x` to one unit of frozen radiation. -/
def listen (δ : ℝ) (K : ℝ → ℂ) (x : ℂ) (t : ℝ) :=
  opening t • tune δ K t + lerp t • x

variable {K : ℝ → ℂ} {x : ℂ} {δ : ℝ}

theorem listen_supp {t : ℝ} (h : listen δ K x t ≠ 0) : t ∈ strip := by
  by_contra ht
  have l : lerp t = 0 := not_ne_iff.mp (fun g => ht (overlap_subset (lerp_supp g)))
  exact h (by simp [listen, l, not_ne_iff.mp (mt opening_supp ht)])

def avg (e : ℝ → ℝ) : ℝ := ∫ t, lerp t * e t

theorem avg_eq {e : ℝ → ℝ} {v : ℝ} (h : ∀ t ∈ overlap, e t = v) : avg e = v := by
  have q (t : ℝ) : lerp t * e t = lerp t * v := by
    by_cases ht : lerp t = 0
    · simp [ht]
    rw [h t (lerp_supp ht)]
  rw [avg, funext q, integral_mul_const, lerp_total, one_mul]

/-- A measurement along one direction, treating the creation profile
and overlap average separately. -/
theorem capture (hs : Short) (hp : 0 < δ) (hd : δ ≤ 0.001)
    {A : ℝ} (ha : 0 ≤ A) (k : Continuous K) (hk : Dual A K)
    {e : ℝ → ℝ} (he : ContDiff ℝ 1 (opening * e))
    (hi : Integrable (fun t => lerp t * e t) volume) :
    ‖hear e (listen δ K x) - (hear (opening*e) K + avg e • x)‖ ≤
      A * √(2 * √δ) * volumeH (opening*e) := by
  have h : Tone (Icc 0 0.001) (opening*e) := by
    refine ⟨he, fun t ht => ?_⟩
    have s := opening_supp (left_ne_zero_of_mul ht)
    exact ⟨(hs.pos s).le, (hs.lt s).le.trans (by norm_num)⟩
  have eq (t : ℝ) : e t • listen δ K x t =
      (opening*e) t • tune δ K t + (lerp t * e t) • x := by
    rw [listen, smul_add, smul_smul, smul_smul, Pi.mul_apply, mul_comm (e t), mul_comm (e t)]
  rw [hear, funext eq, integral_add (h.integrable isCompact_Icc (tune_cont hp k))
      (hi.smul_const x), integral_smul_const, avg, add_sub_add_right_eq_sub]
  exact h.tune_pay hp (by linarith only [hd]) ha k hk

theorem Short.narrow (hs : Short) : strip ⊆ Icc 0 0.5 :=
  fun _ ht => ⟨(hs.pos ht).le, (hs.lt ht).le.trans (by norm_num)⟩

end

/-! ## Window envelopes -/

open Ultra

theorem pay_dial {B : Budget} {f : Hy (ℝ → ℝ)}
    (h : ∀ t : Hy ℝ, AllJetAt B 1 f t) :
    ∃ A : Hy ℝ, A ≲[B] 1 ∧ Ev (Dialed A f) := by
  obtain ⟨A, a, _, g⟩ := jetAt_uniform B (fun _ => True) (fun _ => 1) (fun _ => 1)
    (fun _ => f) (fun t => t) (fun t _ => h t 1)
  refine ⟨A, a, ?_⟩
  simp only [abs_one, mul_one, Nat.cast_one, true_implies] at g
  filter_upwards [g] with i gi
  refine ⟨contDiff_iff_contDiffAt.mpr (fun t => (gi t).1),
    fun t => (norm_le_jnorm _ _ _).trans (gi t).2, fun t => ?_⟩
  rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
  exact (fderiv_le_jnorm le_rfl).trans (gi t).2

/-! ## Reading a smooth sheet -/

open Action Soft RM Micro

private theorem down {f : ℝ × S2 → ℝ} {t : ℝ} {n : S2}
    (h : ContinuousAt (fun p => f (p.1, sph.toSph p.2)) (t, n.1)) :
    ContinuousAt f (t, n) := by
  have e := h.comp (f := fun p : ℝ × S2 => (p.1, sph.incl p.2)) (x := (t, n))
    (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))
  simpa only [Function.comp_def, sph.toSph_incl] using! e

variable [Request] [Design]

section
variable [Scene] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]

def glint [UIdx] (n : S2) (t : ℝ) : ℝ := rho t n.1

theorem Gloss.glint_cts (gl : Gloss) :
    Ev (∀ t ∈ strip, ∀ n : S2, ContinuousAt (fun p => glint p.2 p.1) (t, n)) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun n => ?_
  exact (gl t n ht 0).cd.mono fun c => down c.continuousAt

variable [sp : Sparse]
include sp

theorem Gloss.layer_cts (gl : Gloss) :
    Ev (∀ j, Continuous (Function.uncurry (layer j))) := by
  simp only [continuous_iff_continuousAt]
  exact ev_forall.mpr fun j => ev_forall.mpr fun p =>
    (gl.layer_jet j p.1 p.2 0).cd.mono fun c => down c.continuousAt

theorem Gloss.turn_price (gl : Gloss) (n : Hy S2) : turn n ≲[puff] 1 := by
  have h : ‖turn (sph.toSph (sph.incl n))‖ ≲[puff] 1 := (gl.spray.jets n).val
  simp only [sph.toSph_incl] at h
  aprice [h]

theorem Gloss.glint_price (gl : Gloss) (n : Hy S2) :
    Ev (Tone strip (opening * glint n)) ∧ volumeH (opening * glint n) ≲[puff] 1 := by
  have g (t : Hy ℝ) : AllJetAt puff 1 (opening * glint n) t := by
    intro k
    have v := (gl.init t n k).partial_left
    exact v.congr (.of_forall (.of_forall (fun y => by
      simp only [show sph.toSph n.val = n from sph.toSph_incl n]; rfl)))
  obtain ⟨A, a, h⟩ := pay_dial g
  have ht : Ev (Tone strip (opening * glint n)) :=
    h.mono fun d => ⟨d.cd, fun _ ne => opening_supp (left_ne_zero_of_mul ne)⟩
  refine ⟨ht, ?_⟩
  have u := (h.and ht).mono fun m => m.2.cost isCompact_Icc m.1
  have p : Ev (0 ≤ volumeH (opening * glint n)) := .of_forall (volumeH_nonneg _)
  simp only [strip, Real.volume_real_Icc, Strip.time] at u
  price [u, a, p]

end

/-! ## The long window

Times considered below are within the early (preceding secular
instability) part of the reversal.
-/

open scoped Years.TimePrice
section
variable [Moment] [Tempo]

def noon : ℝ := chi * Real.log N / sigma

def sun := Icc 0 (4*noon)
def after := Icc (0.8*noon) (4*noon)

structure Season : Prop extends Short where
  length : 1000 ≤ noon
  period : 4*noon ≤ Yperiod/4
  rate : 0 < sigma

theorem sun_compact : IsCompact sun := isCompact_Icc

namespace Season
variable (h : Season)
include h

theorem noon_pos : 0 < noon := lt_of_lt_of_le (by norm_num) h.length

theorem dates : noon ≤ date pulseDay ∧ date pulseDay ≤ noon + 10 := by
  unfold date pulseDay
  have hp := mul_pos (show (0:ℝ)<2 by norm_num) Real.pi_pos
  rw [mul_comm (2*π) sigma, ← div_div]
  constructor
  · exact (div_le_iff₀' hp).mp (Nat.le_ceil _)
  · have g := Nat.ceil_lt_add_one (div_pos h.noon_pos hp).le
    have b := (mul_lt_mul_of_pos_left g hp).le
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one] at b
    exact b.trans (add_le_add le_rfl (by linarith only [Real.pi_le_four]))

theorem day_ge : 10 ≤ pulseDay := by
  have m := h.length.trans h.dates.1
  by_contra! hs
  have b := mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four zero_le_two)
    (Nat.cast_le.mpr hs.le) (Nat.cast_nonneg _) (by norm_num)
  exact absurd (m.trans b) (by norm_num)

theorem day_le {j : ℕ} (hj : j ≤ pulseDay) : date j ≤ 4*noon :=
  calc
    _ ≤ date pulseDay := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity)
    _ ≤ _ := by linarith only [h.dates.2, h.length]

theorem day {t : ℝ} (ht : t ∈ sun) : Optic.Day t :=
  ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1, (le_div_iff₀' h.rate).mp
    (by rw [mul_assoc, mul_div_assoc]; exact ht.2)⟩

theorem sun_period {t : ℝ} (ht : t ∈ sun) : |t| ≤ Yperiod/4 :=
  (abs_of_nonneg ht.1).trans_le (ht.2.trans h.period)

theorem wake : Icc (0:ℝ) 1 ⊆ sun :=
  Icc_subset_Icc le_rfl (by linarith only [h.length])

theorem strip_sun : strip ⊆ sun := h.toShort.narrow.trans
  ((Icc_subset_Icc le_rfl (by norm_num)).trans h.wake)

theorem after_sun : after ⊆ sun :=
  Icc_subset_Icc (mul_nonneg (by norm_num) h.noon_pos.le) le_rfl

theorem red {t : ℝ} (ht : t ∈ after) :
    Real.exp (-(sigma*t)) ≤ N ^ (-(0.8*chi)) := by
  rw [Real.rpow_def_of_pos N_pos, Real.exp_le_exp, mul_comm (Real.log N), neg_mul,
    neg_le_neg_iff]
  exact (div_le_iff₀' h.rate).mp (by rw [mul_assoc, mul_div_assoc]; exact ht.1)

variable {w : ℝ → ℝ}

theorem watered (hw : Taper w) {t : ℝ} (ht : t ≤ 0.8*noon) : w t = 1 :=
  hw.one _ ((le_div_iff₀' h.rate).mp (by rw [mul_assoc, mul_div_assoc]; exact ht))

theorem strip_water (hw : Taper w) {t : ℝ} (ht : t ∈ strip) : w t = 1 :=
  h.watered hw ((h.toShort.lt ht).le.trans (by linarith only [h.length]))

theorem melt (hw : Taper w) : Tone sun (enter*w) := by
  refine ⟨(enter_smooth.of_le (by simp)).mul hw.smooth, fun t ne => ?_⟩
  constructor
  · by_contra! n
    apply left_ne_zero_of_mul ne
    exact enter_zero (n.le.trans (h.toShort.pos (overlap_subset
      (left_mem_Icc.mpr (Strip.time_mono.monotone (by norm_num))))).le)
  · by_contra! n
    apply right_ne_zero_of_mul ne
    exact hw.zero _ ((div_le_iff₀' h.rate).mp (by
      rw [mul_assoc, mul_div_assoc, ← noon]; linarith only [h.noon_pos, n]))

theorem train : Tone sun (enter - veil pulseDay) := by
  refine ⟨(enter_smooth.sub (veil_smooth _)).of_le (by simp), fun t ne => ?_⟩
  constructor
  · by_contra! n; exact ne (h.toShort.early h.day_ge n.le)
  · by_contra! n; exact ne (h.toShort.late (by linarith only [n, h.length])
      ((h.day_le le_rfl).trans n.le))

theorem tail (hw : Taper w) : Tone after (enter*w - (enter - veil pulseDay)) := by
  have g := (h.melt hw).sub h.train
  refine ⟨g.cd, fun t ne => ⟨?_, (g.supp ne).2⟩⟩
  by_contra! n
  exact ne (by rw [Pi.sub_apply, Pi.mul_apply, Pi.sub_apply, h.watered hw n.le, mul_one,
    veil_zero (by linarith only [n, h.length, h.dates.1]), sub_zero, sub_self])

end Season
end

section
variable [Scene] [Pace] [sp : Sparse] [tm : Timing]
include sp tm

omit [Pace] tm in
private theorem noon_numer : Ev (1 ≤ chi * Real.log N ∧ chi * Real.log N ≤ M^(-0.001:ℝ)) := by
  price []

private theorem using_rate (x : Hy ℝ) (hx : Ev (1 ≤ x ∧ x ≤ M^(-0.001:ℝ))) :
    Ev (1000 ≤ x / sigma ∧ 4 * (x / sigma) ≤ Yperiod / 4) := by
  price [hx, Timing.rates, Yperiod_bounds]

theorem noon_span : Ev (1000 ≤ noon ∧ 4*noon ≤ Yperiod/4) :=
  using_rate _ noon_numer

theorem season : Ev Season :=
  have p : Ev (0 < sigma) := by price [Timing.rates]
  (short.and (noon_span.and p)).mono fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩

theorem daylight_width : volume.real sun ≲[faint] 1 := by
  have : noon ≲[faint] 1 := by price [noon_span, Yperiod_bounds, passage]
  simp only [sun, Real.volume_real_Icc]
  aprice [this]

end

/-! ## Error accounting -/

variable [Scene]

/-- Discrepancy cost. -/
def Toll (a : Hy ℝ) (x y : Hy ℂ) : Prop := ‖x-y‖ ≲[faint] a

namespace Toll
variable {a b : Hy ℝ} {x y z u : Hy ℂ}

theorem bound (h : Toll a x y) : ‖x-y‖ ≲[faint] a := h

theorem mono (h : Toll a x y) (hab : a ≲[faint] b) : Toll b x y := h.bound.trans hab

theorem symm (h : Toll a x y) : Toll a y x :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (norm_sub_rev _ _))) h.bound

theorem trans (h : Toll a x y) (k : Toll a y z) : Toll a x z :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub x y z))) (h.bound.add k.bound)

theorem eq (h : Ev (x = y)) : Toll a x y :=
  Budget.Bound.trans (.of_ev_eq (h.mono fun e => by exact norm_eq_zero.mpr (sub_eq_zero.mpr e))) .zero

theorem add (h : Toll a x y) (k : Toll a z u) : Toll a (x+z) (y+u) := by
  simp only [Toll, add_sub_add_comm]
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le _ _))) (h.bound.add k.bound)

theorem smul (h : Toll a x y) (r : Hy ℝ) : Toll (r*a) (r • x) (r • y) := by
  simp only [Toll, ← smul_sub, norm_smul, Real.norm_eq_abs]
  aprice [h.bound]

theorem smult (x : Hy ℂ) (p q : Hy ℝ) : Toll ((p-q)*‖x‖) (p • x) (q • x) := by
  simp only [Toll, ← sub_smul, norm_smul, Real.norm_eq_abs]
  aprice []

theorem sum {α : Type*} {s : Hy (Finset α)} (hs : ↑s.card ≲[faint] 1)
    {f g : Hy (α → ℂ)} (h : ∀ i : Hy α, Ev (i ∈ s) → Toll a (f i) (g i)) :
    Toll a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  simp only [Toll, ← Finset.sum_sub_distrib]
  exact Budget.Bound.norm_sum_of_card hs h

theorem integral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : Hy (α → ℂ)} (hf : Ev (Integrable f μ)) (hg : Ev (Integrable g μ))
    (h : ∀ i : Hy α, Toll a (f i) (g i)) :
    Toll a (∫ i, f i ∂μ) (∫ i, g i ∂μ) := by
  refine Budget.Bound.trans (.of_ev_eq ((hf.and hg).mono fun u =>
    congrArg _ (integral_sub u.1 u.2).symm)) ?_
  exact Budget.Bound.norm_integral (s := univ) (.of_forall (measure_lt_top _ _))
    (.of_forall (by simp)) (fun i _ => (Budget.Bound.const _).mul_left (h i).bound)

end Toll

/-! ## Paired error accounting -/

variable [sp : Sparse] [Pace]

section
variable [tm : Timing]
include sp tm

theorem Tone.sun_val {f : Hy (ℝ → ℝ)} (hf : Ev (Tone sun f)) (t : Hy ℝ)
    (ht : Ev (t ∈ sun)) : f t ≲[faint] volumeH f := by
  have v := (hf.and ht).mono fun ⟨h, ht⟩ => h.holder sun_compact
    (show -1 ≤ t from le_trans (by norm_num) ht.1)
  have z : Ev (f (-1) = 0) := hf.mono fun h => h.off (fun g => absurd g.1 (by norm_num))
  have s := ht.left
  have b := ht.right
  price [v, z, s, b, noon_span, Yperiod_bounds, passage]

theorem tollHear {f : Hy (ℝ → ℝ)} (hf : Ev (Tone sun f))
    {K L : Hy (ℝ → ℂ)} (hk : Ev (Continuous K)) (hl : Ev (Continuous L))
    {a : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (f t ≠ 0) → Ev (t ∈ sun) → Toll a (K t) (L t)) :
    Toll (volumeH f * a) (hear f K) (hear f L) := by
  refine Budget.Bound.trans (.of_ev_eq ((hf.and (hk.and hl)).mono fun u =>
    congrArg _ (u.1.hear_sub sun_compact u.2.1 u.2.2).symm)) ?_
  apply Budget.Bound.norm_integral (s := sun) (.of_forall sun_compact.measure_lt_top)
  · exact hf.mono fun ht _ hu => by rw [ht.off hu, zero_smul]
  intro t ht
  simp only [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
  apply daylight_width.mul_left
  by_cases z : Ev (f t ≠ 0)
  · aprice [(h t z ht).bound, Tone.sun_val hf t ht]
  · have z' : Ev (f t = 0) := (ev_not.mpr z).mono fun u => not_ne_iff.mp u
    aprice [z']

end

/-! ## Envelopes for long and short costs -/

section
omit [Request] [Design] [Scene] sp [Pace]
variable {f g : ℝ → ℝ} {A B : ℝ}

private theorem mul_couple {x : ℝ} (d : Dialed A f) (hg : DifferentiableAt ℝ g x)
    (h : |g x| ≤ B ∧ |deriv g x| ≤ B) :
    |(f*g) x| ≤ 2*(A*B) ∧ |deriv (f*g) x| ≤ 2*(A*B) := by
  have b := (abs_nonneg _).trans h.1
  rw [Pi.mul_apply, deriv_mul (d.cd.differentiable one_ne_zero _) hg]
  constructor
  · rw [abs_mul]; aprice [d.val x, h.1]
  · refine (abs_add_le ..).trans ?_
    rw [two_mul, abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (d.der x) h.1 (abs_nonneg _) d.nonneg)
      (mul_le_mul (d.val x) h.2 (abs_nonneg _) d.nonneg)

theorem Dialed.mul (d : Dialed A f) (e : Dialed B g) : Dialed (2*(A*B)) (f*g) :=
  let h x := mul_couple d (e.cd.differentiable one_ne_zero x) ⟨e.val x, e.der x⟩
  ⟨d.cd.mul e.cd, fun x => (h x).1, fun x => (h x).2⟩

theorem Dialed.sub (d : Dialed A f) (e : Dialed B g) : Dialed (A+B) (f-g) :=
  ⟨d.cd.sub e.cd, fun x => (abs_sub ..).trans (add_le_add (d.val x) (e.val x)),
    fun x => by
      rw [deriv_sub (d.cd.differentiable one_ne_zero _) (e.cd.differentiable one_ne_zero _)]
      exact (abs_sub ..).trans (add_le_add (d.der x) (e.der x))⟩

theorem Tone.mul_track {I : Set ℝ} (df : Tone I f) (dg : ContDiff ℝ 1 g) :
    Tone I (f*g) :=
  ⟨df.cd.mul dg, fun _ h => df.supp (left_ne_zero_of_mul h)⟩

theorem Tone.track_cost {I : Set ℝ} (df : Tone I f) (dg : ContDiff ℝ 1 g)
    (hi : IsClosed I) (d : Dialed A f) (b : 0 ≤ B)
    (h : ∀ x ∈ I, |g x| ≤ B ∧ |deriv g x| ≤ B) :
    Dialed (2*(A*B)) (f*g) := by
  have p : 0 ≤ 2*(A*B) := by aprice [b, d.nonneg]
  have m := df.mul_track dg
  have h' (x : ℝ) : |(f*g) x| ≤ 2*(A*B) ∧ |deriv (f*g) x| ≤ 2*(A*B) := by
    by_cases hx : x ∈ I
    · exact mul_couple d (dg.differentiable one_ne_zero x) (h x hx)
    · rw [m.off hx, show deriv (f*g) x = 0 from not_ne_iff.mp (fun h => hx (m.supp_deriv hi h)), abs_zero]
      exact ⟨p, p⟩
  exact ⟨m.cd, fun x => (h' x).1, fun x => (h' x).2⟩

end

def Reg (f : Hy (ℝ → ℝ)) := ∃ A : Hy ℝ, A ≲[faint] 1 ∧ Ev (Dialed A f)

def cruise [UIdx] : ℝ → ℝ := enter - veil pulseDay

namespace Reg
variable {f g : Hy (ℝ → ℝ)}

section
omit sp [Pace]
theorem mul (h : Reg f) (k : Reg g) : Reg (f*g) := by
  obtain ⟨_, a, d⟩ := h
  obtain ⟨_, b, e⟩ := k
  refine ⟨_, ?_, (d.and e).mono fun u => u.1.mul u.2⟩
  aprice [a, b]

theorem sub (h : Reg f) (k : Reg g) : Reg (f-g) := by
  obtain ⟨_, a, d⟩ := h
  obtain ⟨_, b, e⟩ := k
  exact ⟨_, a.add b, (d.and e).mono fun u => u.1.sub u.2⟩

theorem val (h : Reg f) (x : Hy ℝ) : f x ≲[faint] 1 := by
  obtain ⟨_, a, d⟩ := h
  aprice [a, d.mono fun u => u.val x]

theorem lip (h : Reg f) (x y : Hy ℝ) : f x - f y ≲[faint] x-y := by
  obtain ⟨_, a, d⟩ := h
  aprice [a, d.mono fun u => u.lip x y]
end

variable [tm : Timing]
include sp tm

theorem cost (h : Reg f) (hf : Ev (Tone sun f)) : volumeH f ≲[faint] 1 := by
  obtain ⟨_, a, d⟩ := h
  have p : Ev (0 ≤ volumeH f) := .of_forall (volumeH_nonneg _)
  aprice [p, a, daylight_width, (hf.and d).mono fun u => u.1.cost sun_compact u.2]

theorem track (h : Reg f) {I : Hy (Set ℝ)} (hi : Ev (IsClosed I ∧ I ⊆ sun))
    (hf : Ev (Tone I f)) {b : Hy ℝ} (hb : Ev (0 ≤ b))
    (dg : Ev (ContDiff ℝ 1 g)) (k : Ev (∀ x ∈ I, |g x| ≤ b ∧ |deriv g x| ≤ b)) :
    volumeH (f*g) ≲[faint] b := by
  obtain ⟨A, a, d⟩ := h
  have p : Ev (0 ≤ volumeH (f*g)) := .of_forall (volumeH_nonneg _)
  have q : Ev (volumeH (f*g) ≤ 2*((2*(A*b)) * √(volume.real sun))) := by
    filter_upwards [d, hi, hf, dg, hb, k] with _ d hi hf dg b k
    exact ((hf.mul_track dg).widen hi.2).cost sun_compact (hf.track_cost dg hi.1 d b k)
  aprice [p, a, daylight_width, q]

end Reg

omit sp in
theorem taper_reg {w : Hy (ℝ → ℝ)} (hw : Ev (Taper w)) : Reg w := by
  refine ⟨10, .const _, hw.mono fun h => ⟨h.smooth, fun x => ?_, fun x => ?_⟩⟩
  · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (h.bounds x)
  · exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (h.bounds x)

include sp

section
omit [Pace]
theorem opening_reg : Reg opening :=
  pay_dial (fun x => (opening_jet x).mono_budget puff_faint)
theorem lerp_reg : Reg lerp :=
  pay_dial (fun x => (lerp_jet x).mono_budget puff_faint)
theorem enter_reg : Reg enter :=
  pay_dial (fun x => (enter_jet x).mono_budget puff_faint)
end

theorem cruise_reg : Reg cruise :=
  enter_reg.sub (pay_dial (fun _ => veil_jet _ _ _))

/-! ## Comparison along one ray

`Channel` gathers the marked-ray sample (including its energy
factor) and the nearby actual-ray kernel (bare and with energy).
The latter's unweighted version is the one paired with flash energy;
that energy itself uses the *marked* energy factor.
-/

structure Channel where
  raw : ℝ → ℂ
  marked : ℝ → ℂ
  r : ℝ → ℝ
  markedRadius : ℝ → ℝ

namespace Channel

def loud (c : Channel) (t : ℝ) : ℂ := c.r t • c.raw t

def frozen (c : Channel) (t : ℝ) : ℂ := c.markedRadius t • c.raw t

def response [UIdx] (c : Channel) : ℂ := hear cruise c.loud

end Channel

/-- Time step. -/
@[local price_def] def mesh [UIdx] := N ^ (-0.6 * eps)

def Channel.beat [UIdx] (c : Channel) := tune mesh c.raw

/-- Kernel sent to the screen measurement. -/
def Channel.send [UIdx] (c : Channel) := listen mesh c.raw c.response

omit [Pace] in
theorem mesh_size : Ev (0 < mesh ∧ mesh ≤ 0.001) := by price []

open Channel

/-- Low kernel estimates needed here, and geometric comparisons.
All rates include subpower losses. -/
structure ClearLine (q : Hy Channel) : Prop where
  raw_cont : Ev (Continuous q.raw)
  marked_cont : Ev (Continuous q.marked)
  r_smooth : Ev (ContDiff ℝ 1 q.r)
  marked_r : Ev (Continuous q.markedRadius)
  r_bound : Ev (∀ t ∈ sun, |q.r t| ≤ 4 ∧ |deriv q.r t| ≤ 4)
  red : Ev (∀ t ∈ after,
    |q.r t| ≤ N^(-chi/2) ∧ |deriv q.r t| ≤ N^(-chi/2))
  dual : ∃ A : Hy ℝ, (A ≲[faint] 1) ∧ Ev (0 ≤ A ∧ Dual A q.raw)
  long (f : Hy (ℝ → ℝ)) (hf : Ev (Tone sun f)) (hc : volumeH f ≲[faint] 1) :
    ‖hear f q.raw‖ ≲[faint] volumeH f
  early : Ev (∀ t ∈ strip, q.markedRadius t = 1)
  to_loud (t : Hy ℝ) (ht : Ev (t ∈ sun)) :
    Toll N⁻¹ (q.frozen t) (q.loud t)
  to_mark (t : Hy ℝ) (ht : Ev (t ∈ sun)) :
    Toll N⁻¹ (q.frozen t) (q.marked t)

namespace ClearLine
variable {q : Hy Channel} (h : ClearLine q)
include h

omit sp in
theorem loud_cont : Ev (Continuous q.loud) :=
  (h.r_smooth.and h.raw_cont).mono fun u => u.1.continuous.smul u.2

omit sp in
theorem frozen_cont : Ev (Continuous q.frozen) :=
  (h.marked_r.and h.raw_cont).mono fun u => u.1.smul u.2

omit sp in
theorem touch (t : Hy ℝ) (ht : Ev (t ∈ strip)) (ts : Ev (t ∈ sun)) :
    Toll N⁻¹ (q.raw t) (q.marked t) := by
  refine Toll.trans (.eq ?_) (h.to_mark t ts)
  filter_upwards [h.early, ht] with _ he ht
  rw [frozen, he t ht, one_smul]

omit h sp [Request] [Design] [Scene] [Pace] in
theorem hear_loud (q : Channel) (f : ℝ → ℝ) :
    hear f q.loud = hear (f*q.r) q.raw := by
  simp only [hear, loud, smul_smul, Pi.mul_apply]

variable [tm : Timing]
include tm

theorem long_loud {I : Hy (Set ℝ)} (hi : Ev (IsClosed I ∧ I ⊆ sun))
    {b : Hy ℝ} (hb : Ev (0 ≤ b)) (hb' : b ≲[faint] 1)
    (v : Ev (∀ t ∈ I, |q.r t| ≤ b ∧ |deriv q.r t| ≤ b))
    {f : Hy (ℝ → ℝ)} (hf : Ev (Tone I f)) (d : Reg f) :
    ‖hear f q.loud‖ ≲[faint] b := by
  have c := d.track hi hf hb h.r_smooth v
  simp only [hear_loud]
  refine (h.long _ ?_ (c.trans hb')).trans c
  filter_upwards [hf, hi, h.r_smooth] with _ hf hi dr
  exact (hf.widen hi.2).mul_track dr

theorem level : ‖q.response‖ ≲[faint] 1 :=
  (h.long_loud (.of_forall ⟨sun_compact.isClosed, Subset.rfl⟩)
    (.of_forall (by norm_num)) (.const 4) h.r_bound
    (season.mono fun s => s.train) cruise_reg).trans (.const _)

theorem echo :
    Toll N⁻¹ q.response (hear cruise q.marked) := by
  have g : Ev (Tone sun cruise) := season.mono fun s => s.train
  exact (tollHear g h.loud_cont h.marked_cont fun t _ ht =>
    (h.to_loud t ht).symm.trans (h.to_mark t ht)).mono (by aprice [cruise_reg.cost g])

theorem late {w : Hy (ℝ → ℝ)} (hw : Ev (Taper w)) :
    Toll (N ^ (-chi/2)) q.response (hear (enter*w) q.frozen) := by
  have d := enter_reg.mul (taper_reg hw)
  have g : Ev (Tone sun (enter*w)) := (season.and hw).mono fun u => u.1.melt u.2
  apply Toll.symm
  refine ((tollHear g h.frozen_cont h.loud_cont fun t _ ht => h.to_loud t ht).mono
    (by price [d.cost g])).trans ?_
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (h.long_loud (season.mono fun s => ⟨isClosed_Icc, s.after_sun⟩) (by price []) (by price [])
      h.red ((season.and hw).mono fun u => u.1.tail u.2) (d.sub cruise_reg))
  filter_upwards [g, season, h.loud_cont] with _ g s k
  exact congrArg _ (g.sub_hear sun_compact s.train k).symm

omit tm in
theorem capture_toll {e : Hy (ℝ → ℝ)} (he : Ev (Tone sun (opening*e)))
    (hi : Ev (Integrable (fun t => lerp t * e t) volume)) :
    Toll (N ^ (-0.15*eps) * volumeH (opening*e))
      (hear e q.send) (hear (opening*e) q.raw + avg e • q.response) := by
  obtain ⟨A, a, d⟩ := h.dual
  refine Budget.Bound.trans (y := A*√(2*√mesh)*volumeH (opening*e))
    (.of_le (.of_forall (norm_nonneg _)) ?_) (by price [a])
  filter_upwards [short, mesh_size, h.raw_cont, d, he, hi] with _ s m k d e i
  exact capture s m.1 m.2 d.1 k d.2 e.cd i

end ClearLine

omit [Request] [Design] [Scene] sp [Pace] in
theorem stack {I : Set ℝ} (hi : IsCompact I)
    {a b c : ℝ → ℝ} (ha : Tone I a) (hb : Tone I b)
    {K L : ℝ → ℂ} (k : Continuous K) (l : Continuous L) {x : ℝ}
    (h : ∀ t, a t • K t + x • b t • L t = c t • K t) :
    hear a K + x • hear b L = hear c K := by
  have i : Integrable (fun t => x • b t • L t) volume := (hb.integrable hi l).smul x
  unfold hear
  rw [← integral_smul, ← integral_add (ha.integrable hi k) i, funext h]

section
variable [tm : Timing] [Dial] [Fleet] [Strip.Seed] [Stage] [Voyage] [Shot]
include tm

omit tm sp [Pace] in
theorem Gloss.avg_int (g : Gloss) (n : Hy S2) :
    Ev (Integrable (fun t => lerp t * glint n t) volume) := by
  filter_upwards [g.glint_cts] with _ c
  have h : ContinuousOn (glint n) overlap := fun _ ht =>
    ((c _ (overlap_subset ht) _).comp (f := fun t => (t, n))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have s (x : ℝ) (hx : x ∉ overlap) : lerp x * glint n x = 0 :=
    by rw [not_ne_iff.mp (mt lerp_supp hx), zero_mul]
  have i := (lerp_smooth.continuous.continuousOn.mul h).integrableOn_compact (μ := volume) isCompact_Icc
  exact i.integrable_of_forall_notMem_eq_zero s

/-- Replacement on the physical side, for one angle. -/
theorem ClearLine.sheet {q : Hy Channel} (h : ClearLine q) (g : Gloss) (n : Hy S2) :
    Toll (N ^ (-0.15*eps)) (hear (glint n) q.send)
      (hear (fun t => layer pulseDay t n) q.marked) := by
  have f := g.glint_price n
  have s : Ev (Tone sun (opening * glint n)) :=
    (season.and f.left).mono fun u => u.2.widen u.1.strip_sun
  have t : volumeH (opening * glint n) ≲[faint] 1 := f.right.mono puff_faint
  refine ((h.capture_toll s (g.avg_int n)).mono (by aprice [t])).trans ?_
  have e : Toll (N ^ (-0.15*eps)) (hear (opening*glint n) q.raw)
      (hear (opening*glint n) q.marked) :=
    (tollHear s h.raw_cont h.marked_cont
      fun t ne ht => h.touch t (((f.left.and ne).mono fun u => u.1.supp u.2)) ht).mono
      (by price [t])
  have b : avg (glint n) ≲[faint] 1 := (g.turn_price n).mono puff_faint
  refine (e.add ((h.echo.smul _).mono (by price [b]))).trans (.eq ?_)
  filter_upwards [s, season, h.marked_cont] with _ s u c
  refine stack sun_compact s u.train c c (fun t => ?_)
  rw [smul_smul, ← add_smul, mul_comm (avg _)]
  rfl

end

/-- A tapering ray energy. -/
structure Hanging [UIdx] (q : Channel) (w e : ℝ → ℝ) (x : ℝ) : Prop where
  born (t : ℝ) (ht : t < Strip.time (-15)) : e t = 0
  after (t : ℝ) (ht : Strip.time 1 ≤ t) : e t = w t * q.markedRadius t * x
  smooth : ContDiff ℝ 1 e

namespace Hanging
omit sp
variable [UIdx] {q : Channel} {w e : ℝ → ℝ} {x : ℝ}
    (h : Hanging q w e x) (s : Season) (hw : Taper w)
include h

omit [Pace] in
theorem split (t : ℝ) :
    (opening * e) t + x * (enter*w) t * q.markedRadius t = e t := by
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases b : t < Strip.time (-15)
  · rw [h.born t b, enter_zero (b.le.trans (Strip.time_mono.monotone (by norm_num)))]
    ring
  rw [opening_eq ((Strip.time_mono.monotone (by norm_num)).trans (not_lt.mp b))]
  rcases le_total t (Strip.time 1) with r|r
  · rw [enter_zero r]; ring
  rw [h.after t r]; ring

include s hw

theorem tone : Tone sun e := by
  refine ⟨h.smooth, fun t ne => ?_⟩
  by_contra ht
  have f : opening t = 0 := not_ne_iff.mp (fun g => ht (s.strip_sun (opening_supp g)))
  exact ne ((h.split t).symm.trans (by rw [(s.melt hw).off ht, Pi.mul_apply, f]; ring))

variable (early : ∀ t ∈ strip, q.markedRadius t = 1)
include early

theorem read (t : ℝ) (ht : t ∈ overlap) : e t = x := by
  rw [h.after t ht.1, early t (overlap_subset ht), s.strip_water hw (overlap_subset ht), one_mul, one_mul]

theorem hear_eq (k : Continuous q.raw) (k' : Continuous q.frozen) :
    hear (opening*e) q.raw + avg e • hear (enter*w) q.frozen = hear e q.raw := by
  have g : Tone sun (opening*e) :=
    (h.tone s hw).mul_left (opening_smooth.of_le (by simp))
  refine stack sun_compact g (s.melt hw) k k' (fun t => ?_)
  rw [avg_eq (h.read s hw early), frozen, smul_smul, smul_smul, ← add_smul, h.split]

end Hanging

/-- Replacement on the packet-model side, for one ray. -/
theorem ClearLine.flash [tm : Timing] {q : Hy Channel} (h : ClearLine q)
    {w e : Hy (ℝ → ℝ)} {x : Hy ℝ} (hw : Ev (Taper w)) (hf : Ev (Hanging q w e x)) :
    Toll (N ^ (-0.15*eps) * volumeH e) (hear e q.send) (hear e q.raw) := by
  have et : Ev (Tone sun e) :=
    (season.and (hw.and hf)).mono fun u => u.2.2.tone u.1 u.2.1
  have ot : Ev (Tone sun (opening*e)) :=
    et.mono fun u => u.mul_left (opening_smooth.of_le (by simp))
  have hi : Ev (Integrable (fun t => lerp t * e t) volume) := by
    filter_upwards [et] with _ g
    exact (lerp_smooth.continuous.mul g.cd.continuous).integrable_of_hasCompactSupport
      (g.has sun_compact).mul_left
  have avg_bill : avg e ≲[faint] volumeH e := by
    have g : Ev (Strip.time 1 ∈ overlap) := .of_forall
      (left_mem_Icc.mpr (Strip.time_mono.monotone (by norm_num)))
    refine Budget.Bound.trans (.of_ev_eq ?_) (Tone.sun_val et (Strip.time 1)
      ((season.and g).mono fun u => u.1.strip_sun (overlap_subset u.2)))
    filter_upwards [hf, season, hw, g, h.early] with _ f s w g a
    rw [avg_eq (f.read s w a), f.read s w a _ g]
  refine ((h.capture_toll ot hi).mono ?_).trans ?_
  · obtain ⟨_, a, d⟩ := opening_reg
    have p : Ev (0 ≤ volumeH (opening*e)) := .of_forall (volumeH_nonneg _)
    aprice [p, a, (et.and d).mono fun u => u.1.mul_left_pay sun_compact u.2]
  refine ((Toll.eq (.of_forall rfl)).add (((h.late hw).smul (avg e)).mono
    (by price [avg_bill]))).trans (.eq ?_)
  filter_upwards [hf, season, hw, h.early, h.raw_cont, h.frozen_cont] with _ f s w a k l
  exact f.hear_eq s w a k l

/-! ## Variation of the sent kernel -/

/-- Couple two rays. -/
structure Stereo (q r : Hy Channel) (d L : Hy ℝ) : Prop where
  /-- Bare kernel pointwise bound. -/
  volume (t : Hy ℝ) (ht : Ev (t ∈ sun)) : ‖q.raw t‖ ≲[faint] L
  /-- The rays are close. -/
  bare (t : Hy ℝ) (ht : Ev (t ∈ sun)) : Toll (L*d) (q.raw t) (r.raw t)
  full (t : Hy ℝ) (ht : Ev (t ∈ sun)) : Toll (L*d) (q.loud t) (r.loud t)

omit [Pace] in
theorem mesh_dial :
    ∃ A : Hy ℝ, A ≲[faint] mesh⁻¹^2 ∧ Ev (Dialed A (grain mesh)) := by
  obtain ⟨_, _, h⟩ := dial_grain
  refine ⟨_, ?_, mesh_size.mono fun u => h _ u.1 (u.2.trans (by norm_num))⟩
  aprice []

namespace ClearLine
variable {q : Hy Channel} (h : ClearLine q)
include h

theorem beat_price (t : Hy ℝ) : ‖q.beat t‖ ≲[faint] N ^ (0.9*eps) := by
  obtain ⟨_, a, d⟩ := h.dual
  obtain ⟨_, b, e⟩ := mesh_dial
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    ((d.and (e.and mesh_size)).mono fun ⟨⟨ha, k⟩, g, p, s⟩ =>
      k.tuned p (s.trans (by norm_num)) g ha t)) ?_
  price [a, b]

variable [tm : Timing]
include tm

theorem send_price (t : Hy ℝ) : ‖q.send t‖ ≲[faint] N ^ (0.9*eps) := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (norm_add_le (opening t • q.beat t) _))) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  price [opening_reg.val t, h.beat_price t, lerp_reg.val t, h.level]

end ClearLine

omit sp [Pace] in
theorem blanket {I : Hy (Set ℝ)} {k : Hy (ℝ → ℂ)} {a : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ I) → ‖k t‖ ≲[faint] a) :
    ∃ A : Hy ℝ, (A ≲[faint] a) ∧ Ev (∀ t ∈ I, ‖k t‖ ≤ A) := by
  obtain ⟨_, c, _, g⟩ := faint.uniform (fun t => t ∈ I) (fun t => ‖k t‖) (fun _ => a) h
  refine ⟨_, ?_, g.mono fun u t ht => (le_abs_self _).trans (u t ht)⟩
  aprice [c]

namespace Stereo
variable [tm : Timing] {q r : Hy Channel} {d L : Hy ℝ}
    (s : Stereo q r d L) (h : ClearLine q)
include tm s h

/-- Variation of the late part. -/
theorem level (g : ClearLine r) : Toll (L*d) q.response r.response := by
  have u : Ev (Tone sun cruise) := season.mono fun f => f.train
  exact (tollHear u h.loud_cont g.loud_cont fun t _ ht =>
    s.full t ht).mono (by aprice [cruise_reg.cost u])

/-- Moving the angle. -/
theorem sound (g : ClearLine r) {t : Hy ℝ} (ht : Ev (t ∈ strip)) :
    Toll (L*d) (q.beat t) (r.beat t) := by
  obtain ⟨_, a, b⟩ := blanket (k := q.raw - r.raw) s.bare
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) a
  filter_upwards [season, mesh_size, h.raw_cont, g.raw_cont, b, ht] with _ u m k l b ht
  refine tune_compare m.1 k l (fun v hv => b _ <| u.wake ?_)
  have p := u.toShort.narrow ht
  exact ⟨add_nonneg p.1 hv.1, by linarith only [p.2, hv.2, m.2]⟩

theorem angle (g : ClearLine r) (t : Hy ℝ) :
    Toll (L*d) (q.send t) (r.send t) := by
  by_cases ht : Ev (t ∈ strip)
  swap
  · exact .eq <| (ev_not.mpr ht).mono fun v =>
      (not_ne_iff.mp (mt listen_supp v)).trans (not_ne_iff.mp (mt listen_supp v)).symm
  exact (((s.sound h g ht).smul _).mono (by aprice [opening_reg.val t])).add
    (((s.level h g).smul _).mono (by aprice [lerp_reg.val t]))

/-- Moving time. -/
theorem time_core {t u : Hy ℝ} (ht : Ev (t ∈ strip)) (hu : Ev (u ∈ strip)) :
    Toll (mesh⁻¹^2 * L * (t-u)) (q.beat t) (q.beat u) := by
  obtain ⟨A, a, b⟩ := blanket s.volume
  obtain ⟨B, c, e⟩ := mesh_dial
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (y := B * |t-u| * A) ?_
  · filter_upwards [season, mesh_size, e, h.raw_cont, b, ht, hu] with _ se m e k b ht hu
    exact tune_time m.1 (m.2.trans (by norm_num)) e k (fun _ hv => b _ (se.wake hv))
      (se.toShort.narrow ht) (se.toShort.narrow hu)
  · aprice [a, c]

theorem time (hl : 1 ≲[faint] L) (t u : Hy ℝ) :
    Toll (mesh⁻¹^2 * L * (t-u)) (q.send t) (q.send u) := by
  apply Toll.add _ ((Toll.smult q.response (lerp t) (lerp u)).mono
    (by price [hl, h.level, lerp_reg.lip t u]))
  have changeBeat (v : Hy ℝ) := (Toll.smult (q.beat v) (opening t) (opening u)).mono
    (b := mesh⁻¹^2 * L * (t-u)) (by price [hl, h.beat_price v, opening_reg.lip t u])
  by_cases ht : Ev (t ∈ strip)
  · refine (changeBeat t).trans ?_
    by_cases hu : Ev (u ∈ strip)
    · exact ((s.time_core h ht hu).smul _).mono (by aprice [opening_reg.val u])
    · exact .eq ((ev_not.mpr hu).mono fun v => by
        rw [not_ne_iff.mp (mt opening_supp v)]; simp only [zero_smul])
  · refine Toll.trans (.eq ?_) (changeBeat u)
    exact (ev_not.mpr ht).mono fun v => by
      rw [not_ne_iff.mp (mt opening_supp v)]; simp only [zero_smul]

end Stereo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
