module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalTransWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene.MicroClassicalMixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import Mathlib.Analysis.Normed.Module.Connected

-- internal

/-!
# Signed crossing lemma ([V] I4)

Coordinates `(s,t,p)` near a ray crossing. A family of distributions
`w(v,·)`, with equation driven by the s-line (plus smooth terms);
we probe by integration over t-lines with test weight. After the
appropriate angular derivatives, the resulting kernel as a function
of transverse impact attains both signs unboundedly.

This is weaker than the sharp singular asymptotic in [V] I4.2, but
suffices for the controller.

## Two signs from a moment profile

Continuing `Mixed`.
We've found a distribution B, smooth off zero, representing the detector.
Its cos-transform at kξ is asymptotic to k² times a profile H(ξ). This
profile vanishes on a line (first axis), is smooth away from zero but not
at zero. These are all the properties we need here.

If B were bounded below off zero we could use (approximate) positivity
on tests vanishing to sufficiently high order. Use as a factor
`(2 - 2 cos(kx₀))^m`. The scaled moment with that factor has profile
the m-th iterated (second) difference of H. At zero this still vanishes
since H vanishes on the line. Hence, by positivity and |cos| ≤ 1, it
vanishes identically. But a vanishing finite difference would force H
smooth at zero too. Similarly for bounded above.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory Metric
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : Scene ι}

-- begin internal

section

open scoped Accelerate FastAdditive

namespace Sign
open scoped PD

open Real

/-! ### Positivity modulo bounded error -/

variable {t φ : Plane → ℝ}

def clip (t φ : Plane → ℝ) (b : ℝ → ℝ) (n : ℝ) (x : Plane) :=
  b (n * t x) * φ x

-- A family of cutoff factors with controlled cost at any finite order.

lemma clip_val {b : ℝ → ℝ} (hb : Test Set.univ b) (t : Plane → ℝ)
    (hφ : Test Set.univ φ) (m : ℕ) :
    ∃ C, ∀ n, 1 ≤ n → ∀ x, ‖clip t φ b n x‖ ≤ C * n ^ m := by
  obtain ⟨B, c⟩ := hb.cBd 0
  obtain ⟨F, d⟩ := hφ.cBd 0
  refine ⟨B * F, ?_⟩
  intro n hn x
  rw [clip, norm_mul]
  exact (mul_le_mul (c.le _) (d.le _) (norm_nonneg _) c.nonneg).trans
    (le_mul_of_one_le_right (mul_nonneg c.nonneg d.nonneg) (one_le_pow₀ hn))

lemma clip_pd {b : ℝ → ℝ} (hb : Test Set.univ b) (ht : ContDiff ℝ ∞ t)
    (hφ : Test Set.univ φ) (n : ℝ) (i) :
    pd i (clip t φ b n) =
      fun x => n * clip t (fun x => pd i t x * φ x) (pd () b) n x + clip t (pd i φ) b n x := by
  ext x
  unfold clip
  change pd i (fun x => (b ∘ (fun y => n * t y)) x * φ x) x = _
  have a : CAt ⊤ b (n * t x) := hb.smooth.contDiffAt
  have c : CAt ⊤ t x := ht.contDiffAt
  have d : CAt ⊤ φ x := hφ.smooth.contDiffAt
  pdiff
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Axes.coord_real, smul_eq_mul,
    Finset.sum_singleton, Function.comp_apply]
  ring

lemma clip_bd {b : ℝ → ℝ} (hb : Test Set.univ b) (ht : ContDiff ℝ ∞ t)
    (hφ : Test Set.univ φ) (m : ℕ) :
    ∃ C, ∀ n, 1 ≤ n → CBd m (clip t φ b n) (C * n ^ m) := by
  induction m generalizing b φ with
  | zero =>
    obtain ⟨C, c⟩ := clip_val hb t hφ 0
    exact ⟨C, fun n hn => CBd.zero_iff.mpr
      ⟨(hb.smooth.continuous.comp (continuous_const.mul ht.continuous)).mul
        hφ.smooth.continuous, c n hn⟩⟩
  | succ m ih =>
    have D (i) : ∃ B, ∀ n, 1 ≤ n → CBd m (pd i (clip t φ b n)) (B * n ^ (m + 1)) := by
      obtain ⟨U, u⟩ := ih (hb.pd ()) (hφ.mul_left fun _ _ => CAt.pd ht.contDiffAt i le_top)
      obtain ⟨V, v⟩ := ih hb (hφ.pd i)
      refine ⟨U + V, fun n hn => ?_⟩
      rw [clip_pd hb ht hφ]
      apply (((u n hn).const_smul n).add (v n hn)).mono
      rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hn), pow_succ]
      have := le_mul_of_one_le_right (v n hn).nonneg hn
      linarith only [this]
    choose B d using D
    obtain ⟨M, hM⟩ := Finite.exists_le B
    obtain ⟨C, c⟩ := clip_val hb t hφ (m + 1)
    refine ⟨max M C, fun n hn => CBd.succ_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact ((hb.smooth.comp (contDiff_const.mul ht)).mul hφ.smooth).of_le
        (WithTop.coe_le_coe.mpr le_top)
    · exact fun x => (c n hn x).trans (by gcongr; simp)
    · exact fun i => (d i n hn).mono (by gcongr; exact (hM i).trans (le_max_left _ _))

variable {u : 𝒲 (Plane → ℝ)} {g : Plane → ℝ} {e C : ℝ} {K : Set Plane}
  {y : Plane → ℝ}

lemma lower_punctured (h : WEqOn u g {0}ᶜ)
    (hg : ∀ x ∈ K, x ≠ 0 → -C ≤ e * g x) (hc : 0 ≤ C)
    (hy : Integrable y) (hφ : Test K φ) (hz : ∀ᶠ x in 𝓝 0, φ x = 0)
    (hpos : ∀ x, 0 ≤ φ x ∧ φ x ≤ y x) :
    -C * (∫ x, y x) ≤ e * pair u φ := by
  have a : Test {0}ᶜ φ := by
    refine ⟨hφ.smooth, hφ.compact, ?_⟩
    rintro x hx rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  let : Tick := ⟨0⟩
  have b := a.mul (g := g) fun x hx => (h x hx).right.smooth
  rw [h.pair_eq a, pair_fixed, probe, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hy.const_mul _) (b.integrable.const_mul _)
  intro x
  change -C * y x ≤ e * (φ x * g x)
  have lo := mul_le_mul_of_nonpos_left (hpos x).2 (neg_nonpos.mpr hc)
  apply lo.trans
  by_cases z : φ x = 0
  · simp [z]
  · rw [mul_left_comm e, mul_comm (-C)]
    exact mul_le_mul_of_nonneg_left (hg x (hφ.mem z) (a.mem z)) (hpos x).1

-- Large power of t absorbs cost of cutoff: fixed compact fixes
-- the required order by continuity of the distribution there.

lemma clip_small (w : WC u) (hK : IsCompact K) :
    ∃ m : ℕ, ∀ (b : ℝ → ℝ), Test Set.univ b → ∀ t, ContDiff ℝ ∞ t → ∀ φ, Test K φ →
      Tendsto (fun n => pair u (clip t (fun x => t x ^ m * φ x) b n)) atTop (𝓝 0) := by
  obtain ⟨j, B, b0, bd⟩ := w.valid.action.bd hK (Set.subset_univ _)
  let m := j + 1
  refine ⟨m, fun b hb t ht φ hφ => ?_⟩
  let f x := x ^ m * b x
  have hf : Test Set.univ f := hb.mul_left fun _ _ => contDiffAt_id.pow m
  obtain ⟨C, c⟩ := clip_bd hf ht (hφ.mono (Set.subset_univ _)) j
  apply squeeze_zero_norm' (a := fun n => (B * C) / n) _ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have a : Test K (clip t φ f n) :=
    hφ.mul_left fun _ _ => (hf.smooth.comp (contDiff_const.mul ht)).contDiffAt
  have r := zero_lt_one.trans_le hn
  have E : clip t (fun x => t x ^ m * φ x) b n =
      fun x => (n ^ m)⁻¹ * clip t φ f n x := by
    ext
    unfold clip f
    rw [mul_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ r.ne')]
    ring
  rw [E, w.mul a.smooth, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg r.le m))]
  refine (mul_le_mul_of_nonneg_left (bd a (c n hn) ()) (by positivity)).trans_eq ?_
  rw [inv_mul_eq_div, div_eq_div_iff (pow_ne_zero _ r.ne') r.ne', show n ^ m = _ from pow_succ n j]
  ring

-- Thus positivity applies up to that bounded error even without cutoff.

lemma lower (w : WC u) (h : WEqOn u g {0}ᶜ) (hK : IsCompact K)
    (hg : ∀ x ∈ K, x ≠ 0 → -C ≤ e * g x) (hc : 0 ≤ C) :
    ∃ m : ℕ, ∀ t, ContDiff ℝ ∞ t → t 0 = 0 → ∀ φ, Test K φ →
      ∀ y, Integrable y → (∀ x, t x ^ m * φ x ∈ Set.Icc 0 (y x)) →
      -C * (∫ x, y x) ≤ e * pair u (fun x => t x ^ m * φ x) := by
  obtain ⟨m, j⟩ := clip_small w hK
  refine ⟨m, fun t ht z φ hφ y hy a => ?_⟩
  let f x := t x ^ m * φ x
  have hf : Test K f := hφ.mul_left fun _ _ => (ht.pow m).contDiffAt
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : Test Set.univ b := ⟨b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩
  have l := ((tendsto_const_nhds (x := pair u f)).sub
    (j b hb t ht φ hφ)).const_mul e
  rw [sub_zero] at l
  apply ge_of_tendsto' l
  intro n
  have k : Test K (clip t f b n) :=
    hf.mul_left fun _ _ => (hb.smooth.comp (contDiff_const.mul ht)).contDiffAt
  rw [← w.sub hf.smooth k.smooth]
  apply lower_punctured h hg hc hy (hf.sub k)
  · have l : Tendsto (fun x => n * t x) (𝓝 0) (𝓝 0) := by
      simpa [z] using (ht.continuous.tendsto 0).const_mul n
    filter_upwards [l.eventually b.eventuallyEq_one] with x hx
    change f x - b (n * t x) * f x = 0
    rw [show b _ = (1 : ℝ) from hx, one_mul, sub_self]
  · intro x
    have k : clip t f b n x ∈ Set.Icc 0 (f x) :=
      ⟨mul_nonneg b.nonneg (a x).1, mul_le_of_le_one_left (a x).1 b.le_one⟩
    exact ⟨sub_nonneg.mpr k.2, (sub_le_self _ k.1).trans (a x).2⟩

/-- Approximate positivity on nonnegative smooth tests, provided they carry
a sufficiently high power of a vanishing factor. Uniform over the vanishing factors. -/
lemma positivity_bound (w : WC u) (h : WEqOn u g {0}ᶜ)
    (low : ∀ K, IsCompact K → ∃ C, 0 ≤ C ∧ ∀ x ∈ K, x ≠ 0 → -C ≤ e * g x) :
    ∃ m : ℕ, ∀ A : ℝ, ∃ B, ∀ t, ContDiff ℝ ∞ t → t 0 = 0 → ∀ φ, ContDiff ℝ ∞ φ →
      (∀ x, t x ^ m * φ x ∈ Set.Icc 0 A) →
      B ≤ e * pair u (fun x => t x ^ m * φ x) := by
  -- Insert a fixed cutoff equal to one on support of u.
  obtain ⟨S, s, d⟩ := w.supp
  obtain ⟨f, p, o⟩ := exists_test_one (D := Set.univ) s (by simp)
  let χ x := f x * f x
  let K := tsupport χ
  have a : Test Set.univ χ := p.mul fun _ _ => p.smooth.contDiffAt
  have b : Test K χ := ⟨a.smooth, a.compact, Set.Subset.rfl⟩
  obtain ⟨C, c, n⟩ := low K a.compact
  obtain ⟨m, l⟩ := lower w h a.compact n c
  refine ⟨m, fun A => ⟨-C * ∫ x, A * χ x, fun t ht z φ hφ r => ?_⟩⟩
  rw [pair_supp @d (ψ := fun x => t x ^ m * (φ x * χ x))
    (fun x hx => by simp [χ, (o x hx).self_of_nhds])]
  apply l _ ht z _ (b.mul_left fun _ _ => hφ.contDiffAt) _ (a.integrable.const_mul _)
  intro x
  rw [← mul_assoc (t x ^ m)]
  exact ⟨mul_nonneg (r x).1 (mul_self_nonneg _),
    mul_le_mul_of_nonneg_right (r x).2 (mul_self_nonneg _)⟩

/-! ### Finite differences -/

def shift : Plane := axis Plane 0

lemma shift_zero : shift 0 = 1 := by simp [shift]

def step (H : Plane → ℝ) (ξ : Plane) :=
  2 * H ξ - H (ξ + shift) - H (ξ - shift)

def delta (H : Plane → ℝ) : ℕ → Plane → ℝ
  | 0 => H
  | m + 1 => step (delta H m)

variable {H : Plane → ℝ}

lemma axis_zero (ha : ∀ ξ : Plane, ξ 1 = 0 → H ξ = 0) (m : ℕ) (ξ : Plane) (hx : ξ 1 = 0) :
    delta H m ξ = 0 := by
  induction m generalizing ξ with
  | zero => exact ha ξ hx
  | succ m ih =>
    rw [delta, step, ih _ hx, ih _ (by simp [hx, shift, axis_pi]),
      ih _ (by simp [hx, shift, axis_pi])]
    ring

lemma beyond (h : ∀ ξ, ξ ≠ 0 → CAt ⊤ H ξ) (m : ℕ) (ξ : Plane) (hx : m < ξ 0) :
    CAt ⊤ (delta H m) ξ := by
  induction m generalizing ξ with
  | zero =>
    apply h
    rintro rfl
    simp at hx
  | succ m ih =>
    push_cast at hx
    have a := ih (ξ + shift) (by rw [Pi.add_apply, shift_zero]; linarith only [hx])
    have b := ih (ξ - shift) (by rw [Pi.sub_apply, shift_zero]; linarith only [hx])
    exact ((contDiffAt_const.mul (ih ξ (by linarith))).sub
      (a.comp ξ (contDiffAt_id.add contDiffAt_const))).sub
      (b.comp ξ (contDiffAt_id.sub contDiffAt_const))

-- The rightmost singularity cannot cancel.

lemma singular (h : ∀ ξ, ξ ≠ 0 → CAt ⊤ H ξ) (s : ¬ CAt ⊤ H 0) (m : ℕ) :
    ¬ CAt ⊤ (delta H m) ((m : ℝ) • shift) := by
  induction m with
  | zero => simpa [delta] using s
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    intro c
    apply ih
    let z := (m : ℝ) • shift
    have e : z 0 = m := by simp [z, shift_zero]
    have a := beyond h m (z + shift) (by simp [e, shift_zero])
    have b := beyond h m (z + shift + shift) (by
      rw [Pi.add_apply, Pi.add_apply, e, shift_zero]; linarith only)
    have d : CAt ⊤ (fun x => 2 * delta H m x - delta H m (x + shift) - delta H (m + 1) x)
        (z + shift) :=
      ((contDiffAt_const.mul a).sub (b.comp (z + shift) (contDiffAt_id.add contDiffAt_const))).sub c
    apply (d.comp z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by simp [delta, step]

def factor (k : ℝ) (x : Plane) := 2 - 2 * tone (k • shift) 0 x

lemma factor_smooth (k) : ContDiff ℝ ∞ (factor k) :=
  contDiff_const.sub (contDiff_const.mul (smooth_tone _ _))

def buzz (m : ℕ) (k : ℝ) (ξ x : Plane) :=
  factor k x ^ m * tone (k • ξ) 0 x

lemma buzz_smooth (m k ξ) : ContDiff ℝ ∞ (buzz m k ξ) :=
  ((factor_smooth _).pow _).mul (smooth_tone _ _)

lemma buzz_step (w : WC u) (m k ξ) :
    pair u (buzz (m + 1) k ξ) =
      2 * pair u (buzz m k ξ) - pair u (buzz m k (ξ + shift)) - pair u (buzz m k (ξ - shift)) := by
  have a := buzz_smooth m k ξ
  have b := buzz_smooth m k (ξ + shift)
  rw [← w.mul a, ← w.sub (contDiff_const.mul a) b,
    ← w.sub ((contDiff_const.mul a).sub b) (buzz_smooth _ _ _)]
  congr 1
  ext
  unfold buzz factor tone
  rw [pow_succ]
  simp only [add_zero, smul_add, smul_sub, Axes.add_dot, Axes.sub_dot, cos_add, cos_sub]
  ring

def Moments (u : 𝒲 (Plane → ℝ)) (H : Plane → ℝ) : Prop :=
  ∀ ξ, Tendsto (fun k : ℝ => pair u (tone (k • ξ) 0) / k ^ 2) atTop (𝓝 (H ξ))

lemma buzz_limit (w : WC u) (p : Moments u H) (m ξ) :
    Tendsto (fun k : ℝ => pair u (buzz m k ξ) / k ^ 2) atTop (𝓝 (delta H m ξ)) := by
  induction m generalizing ξ with
  | zero => unfold buzz; simpa [delta] using p ξ
  | succ m ih =>
    apply ((((ih ξ).const_mul 2).sub (ih (ξ + shift))).sub (ih (ξ - shift))).congr
    intro k
    rw [buzz_step w]
    ring

lemma buzz_range (m : ℕ) (k : ℝ) (ξ : Plane) (r : ℝ) (hr : |r| ≤ 1)
    (x : Plane) :
    factor k x ^ m * (1 + r * tone (k • ξ) 0 x) ∈ Set.Icc 0 (4 ^ m * 2) := by
  have v : factor k x ∈ Set.Icc 0 4 := by
    have : |tone (k • shift) 0 x| ≤ 1 := abs_cos_le_one _
    rw [factor]
    rw [abs_le] at this
    constructor <;> linarith
  have q : |r * tone (k • ξ) 0 x| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hr (show |tone (k • ξ) 0 x| ≤ 1 from abs_cos_le_one _)
      (abs_nonneg _) zero_le_one
  rw [abs_le] at q
  have t : 0 ≤ 1 + r * tone (k • ξ) 0 x := by linarith only [q]
  exact ⟨mul_nonneg (pow_nonneg v.1 _) t,
    mul_le_mul (pow_le_pow_left₀ v.1 v.2 m)
      (by linarith only [q]) t (by positivity)⟩

-- Positivity would annihilate a finite difference.

lemma smooth_profile (w : WC u) (p : Moments u H) (h : WEqOn u g {0}ᶜ)
    (ha : ∀ ξ : Plane, ξ 1 = 0 → H ξ = 0)
    (hoff : ∀ ξ, ξ ≠ 0 → CAt ⊤ H ξ) (he : e ≠ 0)
    (low : ∀ K, IsCompact K → ∃ C, 0 ≤ C ∧ ∀ x ∈ K, x ≠ 0 → -C ≤ e * g x) :
    CAt ⊤ H 0 := by
  obtain ⟨m, a⟩ := positivity_bound w h low
  obtain ⟨B, b⟩ := a (4 ^ m * 2)
  have pos (ξ r) (hr : |r| ≤ 1) : 0 ≤ e * (delta H m 0 + r * delta H m ξ) := by
    apply le_of_tendsto_of_tendsto (show Tendsto (fun k : ℝ => B / k ^ 2)
      atTop (𝓝 0) from tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide)))
      (((buzz_limit w p m 0).add ((buzz_limit w p m ξ).const_mul r)).const_mul e)
    refine Eventually.of_forall fun k => ?_
    have j := b _ (factor_smooth k) (by simp [factor, tone]) _
      (contDiff_const.add (contDiff_const.mul (smooth_tone _ _)))
      (buzz_range _ _ ξ _ hr)
    dsimp only
    rw [← mul_div_assoc, ← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [← w.mul (buzz_smooth m k ξ), ← w.add (buzz_smooth m k 0)
      (contDiff_const.mul (buzz_smooth m k ξ))]
    refine j.trans_eq ?_
    congr 2
    ext
    simp only [buzz, tone, add_zero, smul_zero, Axes.zero_dot, cos_zero]
    ring
  have z : delta H m = fun _ => 0 := by
    funext ξ
    have u1 := pos ξ 1 (by simp)
    have u2 := pos ξ (-1) (by simp)
    rw [axis_zero ha m 0 rfl] at u1 u2
    exact (mul_eq_zero.mp (by linarith only [u1, u2] : e * delta H m ξ = 0)).resolve_left he
  by_contra r
  apply singular hoff r m
  rw [z]
  exact contDiffAt_const

end Sign

/-! ### Concluding the crossing argument -/

lemma Good.detect_cont (h : S.Good) : ContinuousOn S.detect {0}ᶜ := by
  let : Tick := ⟨0⟩
  exact fun x hx => (h.mixed_off x hx).right.smooth.continuousAt.continuousWithinAt

lemma Good.both_signs (h : S.Good) {e r : ℝ} (he : e ≠ 0) (hr : 0 < r) (b : ℝ) :
    ∃ x ∈ closedBall 0 r, x ≠ 0 ∧ e * S.detect x < b := by
  by_contra! bound
  apply h.shape_singular
  apply Sign.smooth_profile h.mixedWC h.moment h.mixed_off
    (fun ξ hξ => by simp [shape, hξ]) (fun ξ => h.shape_off) he
  intro K c
  have sub : K \ ball 0 r ⊆ {0}ᶜ := by
    rintro x hx rfl
    exact hx.2 (mem_ball_self hr)
  obtain ⟨a, j⟩ := (c.diff isOpen_ball).bddBelow_image
    (continuousOn_const (c := e) |>.mul (h.detect_cont.mono sub))
  refine ⟨|a| + |b|, by positivity, fun x hx hn => ?_⟩
  by_cases u : x ∈ ball 0 r
  · exact le_trans (by linarith only [neg_abs_le b, abs_nonneg a])
      (bound x (ball_subset_closedBall u) hn)
  · exact le_trans (by linarith only [neg_abs_le a, abs_nonneg b]) (j ⟨x, ⟨hx, u⟩, rfl⟩)

lemma punctured {r : ℝ} (hr : 0 < r) :
    IsPreconnected (closedBall (0 : Plane) r \ {0}) := by
  let f (x : Plane) := (r / max r ‖x‖) • x
  have c : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
  have rank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    simp [Plane, X]
  have p := (isConnected_compl_singleton_of_one_lt_rank rank 0).isPreconnected
  convert p.image f c.continuousOn using 1
  apply Set.Subset.antisymm
  · intro x hx
    have w : ‖x‖ ≤ r := by simpa [mem_closedBall] using hx.1
    exact ⟨x, hx.2, by simp [f, max_eq_left w, hr.ne']⟩
  · rintro _ ⟨x, hx, rfl⟩
    have b : 0 < max r ‖x‖ := by positivity
    refine ⟨?_, show f x ≠ 0 from smul_ne_zero (div_ne_zero hr.ne' b.ne') hx⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le b.le),
      div_mul_eq_mul_div, div_le_iff₀ b]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

end

-- end internal

/-- Crossing instability: the detector hits any (even smoothly moving)
target arbitrarily close to zero. -/
public theorem Good.hits (h : S.Good)
    {target : Plane → ℝ} (ht : CAt ⊤ target 0)
    {U : Set Plane} (hU : U ∈ 𝓝 0) :
    ∃ u ∈ U, u ≠ 0 ∧ S.detect u = target u := /-impl-/ by
  -- Continuity comparison on a punctured disc.
  have t : ∀ᶠ x in 𝓝 0, ContinuousAt target x := by
    filter_upwards [(CAt.lower ht (show 0 ≤ _ from le_top)).ev (by simp)]
      with x hx
    exact hx.continuousAt
  obtain ⟨r, hr, s⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hU t)
  have ct : ContinuousOn target (closedBall 0 r) :=
    fun _ hx => (s hx).2.continuousWithinAt
  obtain ⟨B, b⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn ct
  obtain ⟨x, hx, nx, l⟩ := h.both_signs one_ne_zero hr (-B)
  obtain ⟨y, hy, ny, hi⟩ := h.both_signs (neg_ne_zero.mpr one_ne_zero) hr (-B)
  obtain ⟨z, hz, e⟩ := (punctured hr).intermediate_value₂ (a := x) (b := y) ⟨hx, nx⟩ ⟨hy, ny⟩
    (h.detect_cont.mono fun _ hw => hw.2) (ct.mono Set.sdiff_subset)
    (by linarith only [l, (abs_le.mp (b x hx)).1]) (by linarith only [hi, (abs_le.mp (b y hy)).2])
  exact ⟨z, (s hz.1).1, hz.2, e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene
