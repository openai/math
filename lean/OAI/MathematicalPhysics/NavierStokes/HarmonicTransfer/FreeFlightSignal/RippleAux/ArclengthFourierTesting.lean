module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.RippleAux.RippleArc
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlaneAv

/-!
# Ripple, II: arclength Fourier testing; choosing the pulse

Although the rank statement concerns an arclength parametrization, we work
in the original parameter, with integrated speed as phase.

We get rapid decay for the curve before pulsing. This allows choosing the
pulse: much narrower than all our target wavelengths; amplitude smaller
than any power of width, yet dominating the pre-pulse background on the
whole band.

Cf. Paper II A3.4; instead of aiming variations at individual frequencies
we will compute the response of this pulse on all frequencies at once.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set Meridian
open scoped FastCol

variable [Scale]

namespace RippleAux
open Filter Function Topology

variable {m : ℕ} {L ε : 𝓡} {Y X Z : 𝓡 → Plane}

/-! ## Review of speed and arclength -/

def speed (X : 𝓡 → Plane) (s : 𝓡) := rad (deriv X s)
def arc (X : 𝓡 → Plane) (s : 𝓡) := intervalIntegral 0 s (speed X)

/-- A good parametrization at a poly-log sized length. -/
structure Fine (L : 𝓡) (X : 𝓡 → Plane) : Prop extends Loop L X where
  Lpos : 0 < L
  Lbig : 1 ≼ₚ L
  Lsmall : L ≼ₚ 1
  unit : ∀ s, speed X s - 1 ≺ₐ 1

theorem fine (h : Sites m L ε) (hs : ∀ s, rsq (deriv Y s) = 1)
    (hx : Loop L X) (he : Edit L ε Y X) : Fine L X := by
  refine ⟨hx, h.Lpos, h.Lbig, h.Lsmall, fun s => ?_⟩
  have y : rad (deriv Y s) = 1 := by rw [rad, hs, csqrt_one]
  rw [speed, ← y]
  ptrop [abs_rad_sub_rad_le (deriv X s) (deriv Y s), he.der s, h.esmall, y]

namespace Fine
variable (h : Fine L X)
include h

theorem speed_big (s) : 1 ≼ₐ speed X s := by ctrop [h.unit s]
theorem speed_small (s) : speed X s ≼ₐ 1 := by ctrop [h.unit s]

theorem speed_pos (s) : 0 < speed X s := by
  ctrop [show 0 ≤ speed X s from csqrt_nonneg _, h.speed_big s]

theorem run : Loop L (speed X) := by
  have d := h.toLoop.der
  have ne s : deriv X s ≠ 0 := rad_pos.mp (h.speed_pos s)
  exact ⟨Asymptotic.RegOn.rad d.reg (fun s _ => ne s),
    fun s => Asymptotic.VJet.rad (d.smooth s) (ne s) (show 1 ≼ₚ speed X s by ctrop [h.speed_big s]),
    d.periodic.comp rad⟩

theorem ni_arc : NearlyInternal (arc X) :=
  ni_intervalIntegral_right h.run.reg.ni _

theorem arc_deriv (s) : HasDerivAt (arc X) (speed X s) s :=
  hasDerivAt_intervalIntegral h.run.reg.ni _ _

theorem arc_gap (s t) : arc X s - arc X t ≼ₐ s - t ∧ s - t ≼ₐ arc X s - arc X t := by
  obtain ⟨x, _, hx⟩ := h.ni_arc.onSet.mvt (a := t) (b := s) fun _ _ => h.arc_deriv _
  rw [hx]
  constructor
  · ctrop [h.speed_small x]
  · ctrop [h.speed_big x]

omit h in
@[simp] theorem arc_zero (X : 𝓡 → Plane) : arc X 0 = 0 := intervalIntegral_same ..

theorem arc_size (s) : arc X s ≼ₐ s ∧ s ≼ₐ arc X s := by simpa using h.arc_gap s 0

theorem arc_big : 1 ≼ₚ arc X L := by ctrop [h.Lbig, h.arc_size L]

theorem arc_small : arc X L ≼ₚ 1 := by ctrop [h.Lsmall, h.arc_size L]

theorem arc_ne : arc X L ≠ 0 := by ctrop (mode := polylog) [h.arc_big]

end Fine

/-! ## Moment jets -/

namespace Smooth
variable {f g : 𝓡 → 𝓡} {s : 𝓡}

theorem times (hf : Smooth f s) (hg : Smooth g s) : Smooth (fun t => f t * g t) s :=
  (hf.mul hg).mono (by ctrop)

theorem power (hf : Smooth f s) (n : ℕ) : Smooth (fun t => f t ^ n) s :=
  (hf.pow n).mono (by rw [one_pow]; ctrop)

theorem moment_jet (hx : Smooth X s) (k i j : ℕ) :
    Smooth (fun t => moment k i j (X t)) s := by
  simp_rw [moment_eq]
  refine VJet.sum fun h _ => times (times ?_ (power hx.fst _)) (power hx.snd _)
  exact VJet.const (by actrop [coef_small k i j h])

theorem hess_jet (hx : Smooth X s) (hy : Smooth Y s) (hz : Smooth Z s) (k : ℕ) :
    Smooth (fun t => hess k (X t) (Y t) (Z t)) s :=
  ((times (hx.moment_jet _ _ _) (times hy.fst hz.fst)).add
    (times (hx.moment_jet _ _ _) (times hy.snd hz.snd))).add
    (times (hx.moment_jet _ _ _) ((times hy.fst hz.snd).add (times hy.snd hz.fst)))

end Smooth

def normal (X : 𝓡 → Plane) (s : 𝓡) := perp (deriv X s)

/-- Function giving the samples. -/
def mixed (X : 𝓡 → Plane) (i : ℕ) (s : 𝓡) :=
  hess (i + 1) (X s) (deriv X s) (normal X s)

theorem regular_test (hy : Regular Y) (i) : Regular (test Y i) :=
  regularOn_hess _ hy (regular_deriv hy) (regular_deriv hy)

theorem periodic_test (hy : Periodic Y L) (i) : Periodic (test Y i) L := by
  intro s
  rw [test, hy, periodic_deriv hy]
  rfl

namespace Loop

theorem test_loop (hx : Loop L X) (i) : Loop L (test X i) :=
  ⟨regular_test hx.reg i,
    fun s => (hx.smooth s).hess_jet (hx.der.smooth s) (hx.der.smooth s) _,
    periodic_test hx.periodic i⟩

theorem normal_loop (hx : Loop L X) : Loop L (normal X) :=
  ⟨Asymptotic.RegOn.perp hx.der.reg, fun s => Asymptotic.VJet.perp
    (hx.der.smooth s), hx.der.periodic.comp perp⟩

theorem mixed_loop (hx : Loop L X) (i) : Loop L (mixed X i) :=
  ⟨regularOn_hess _ hx.reg hx.der.reg hx.normal_loop.reg,
    fun s => (hx.smooth s).hess_jet (hx.der.smooth s) (hx.normal_loop.smooth s) _,
    fun s => by rw [mixed, hx.periodic, hx.der.periodic, hx.normal_loop.periodic]; rfl⟩

end Loop

/-! ## Waves -/

theorem mvt {F F₀ : Type} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [Model F (fun _ => F₀)] [ModelNorm F (fun _ => F₀)] [FiniteDimensional ℝ F₀]
    {f : 𝓡 → F} (hf : Regular f) (a b : 𝓡) :
    ∃ s ∈ uIcc a b, cmag (f b - f a) ≤ |b - a| * cmag (deriv f s) :=
  NearlyInternalOn.exists_cmag_sub_le hf.ni.onSet fun s _ =>
    (diff hf s).hasDerivAt.hasDerivWithinAt

theorem mag_abs (z : 𝓒) : cmag z = cabs z :=
  (represents_reprSeq z).cmag.eq (represents_reprSeq z).cabs

theorem mag_mul (z w : 𝓒) : cmag (z * w) = cmag z * cmag w := by
  simp only [mag_abs, cabs_mul]

theorem mag_ofReal (x : 𝓡) : cmag (x : 𝓒) = |x| := by rw [mag_abs, cabs_ofReal]

theorem mag_div (z w : 𝓒) : cmag (z / w) = cmag z / cmag w := by
  simp only [mag_abs, cabs_div]

theorem mag_I : cmag cI = 1 := by rw [mag_abs, cabs_cI]

theorem mag_wave (x : 𝓡) : cmag (wave x) = 1 := by
  rw [mag_abs, cabs_wave]

theorem wave_lip (x y) : cmag (wave x - wave y) ≤ |x - y| := by
  obtain ⟨s, _, h⟩ := mvt regular_wave y x
  rwa [(hasDerivAt_wave s).deriv, mag_mul, mag_wave, mag_I, one_mul, mul_one] at h

theorem wave_lower {x y : 𝓡} (ht : x - y ≺ₐ 1) : x - y ≼ₐ cmag (wave x - wave y) := by
  let u := cI * wave y
  have rf : Regular (fun t => wave t - t • u) := regular_wave.sub (by fun_prop)
  obtain ⟨s, hs, h⟩ := mvt rf y x
  rw [deriv_fun_sub (diff regular_wave s) (by fun_prop), deriv_smul_const (by fun_prop),
    deriv_id'', one_smul, (hasDerivAt_wave s).deriv, sub_sub_sub_comm, ← sub_smul] at h
  have e : cmag (cI * wave s - u) ≺ₐ 1 := by
    unfold u
    rw [← mul_sub, mag_mul, mag_I, one_mul]
    actrop [wave_lip s y, abs_sub_left_of_mem_uIcc hs, ht]
  have hu : cmag u = 1 := by unfold u; rw [mag_mul, mag_I, mag_wave, one_mul]
  actrop [h, e, hu]

/-- Phase using the actual total length. -/
def phase (L : 𝓡) (X : 𝓡 → Plane) (k s : 𝓡) :=
  cchar (arc X L) k (arc X s)

def freq (L : 𝓡) (X : 𝓡 → Plane) (k : 𝓡) := cfreq (arc X L) k

def osc (L : 𝓡) (X : 𝓡 → Plane) (k : 𝓡) (f : 𝓡 → 𝓡) :=
  intervalIntegral 0 L fun s => f s • phase L X k s

/-- Density in the original parameter. -/
def density (X : 𝓡 → Plane) (i : ℕ) (s) := test X i s / speed X s

/-- Test in the original parameter. -/
def coeff (L : 𝓡) (X : 𝓡 → Plane) (i : ℕ) (k) :=
  osc L X k (density X i)

theorem mag_phase (L X k s) : cmag (phase L X k s) = 1 := mag_wave _

namespace Fine
variable (h : Fine L X) {k : 𝓡} {f : 𝓡 → 𝓡}
include h

theorem freq_size (k) : cmag (freq L X k) ≼ₚ k ∧ k ≼ₚ cmag (freq L X k) := by
  rw [freq, cfreq, cmag_smul, mag_I]
  constructor <;> ptrop [h.arc_big, h.arc_small]

theorem ni_phase (k) : NearlyInternal (phase L X k) :=
  (NearlyInternalOn.const k).cchar _ h.ni_arc

theorem phase_deriv (k s) :
    HasDerivAt (phase L X k) (speed X s • (freq L X k * phase L X k s)) s :=
  (hasDerivAt_cchar (arc X L) k _).scomp s (h.arc_deriv s)

theorem phase_lip (k s t) : cmag (phase L X k s - phase L X k t) ≼ₚ k * (s - t) := by
  have w := wave_lip (2 * cpi * k / arc X L * arc X s) (2 * cpi * k / arc X L * arc X t)
  rw [← mul_sub] at w
  unfold phase cchar
  ptrop [w, h.arc_gap s t, h.arc_big]

theorem phase_gap (p : Sites m L ε) {i j} (hne : i ≠ j) :
    1 ≼ₚ cmag (phase L X 1 (p.c i) - phase L X 1 (p.c j)) := by
  let a r := 2 * cpi * 1 / arc X L * arc X (p.c r)
  have tiny : a i - a j ≺ₐ 1 := by
    unfold a
    rw [← mul_sub]
    ptrop [p.short i j, h.arc_gap (p.c i) (p.c j), h.arc_size L]
  have big : 1 ≼ₚ a i - a j := by
    unfold a
    rw [← mul_sub]
    ptrop [p.gap hne, p.pos, p.big, h.arc_gap (p.c i) (p.c j), h.arc_big, h.arc_small]
  change 1 ≼ₚ cmag (wave (a i) - wave (a j))
  ctrop [big, wave_lower tiny]

theorem ni_osc (hf : NearlyInternal f) (k) :
    NearlyInternalOn (fun s => f s • phase L X k s) (uIcc 0 L) :=
  (hf.smul (h.ni_phase k)).onSet

theorem ibp (hf : Regular f) (he : f L = f 0) (hk : k ∈ cInt) :
    osc L X k (deriv f) = -(freq L X k * osc L X k (fun s => f s * speed X s)) := by
  have hn := h.ni_osc (hf.mul h.run.reg).ni k
  have hd := h.ni_osc (regular_deriv hf).ni k
  unfold osc
  rw [← intervalIntegral_const_mul hn, eq_neg_iff_add_eq_zero,
    add_comm, ← intervalIntegral_add ((NearlyInternalOn.const _).mul hn) hd,
    intervalIntegral_eq_sub (h.ni_osc hf.ni k)]
  · rw [he, phase, phase, arc_zero, cchar_zero, cchar_period _ hk, sub_self]
  · intro s _
    apply HasDerivAt.hasDerivWithinAt
    rw [mul_smul_comm, mul_smul]
    exact (diff hf s).hasDerivAt.smul (h.phase_deriv k s)

theorem osc_sub {g : 𝓡 → 𝓡} (hf : Regular f) (hg : Regular g) (k) :
    osc L X k (fun s => f s - g s) = osc L X k f - osc L X k g := by
  unfold osc
  simp_rw [sub_smul]
  exact intervalIntegral_sub (h.ni_osc hf.ni k) (h.ni_osc hg.ni k)

/-- Divide any loop by the speed. -/
theorem divide (hf : Loop L f) : Loop L (fun s => f s / speed X s) where
  reg := hf.reg.div h.run.reg (fun s _ => (h.speed_pos s).ne')
  smooth s := ((hf.smooth s).div (h.run.smooth s) (h.speed_pos s).ne'
    (by ctrop [h.speed_big s])).mono (by ctrop)
  periodic := hf.periodic.div h.run.periodic

theorem ibp_div (hf : Loop L f) (hk : k ∈ cInt) :
    osc L X k (deriv (fun s => f s / speed X s)) = -(freq L X k * osc L X k f) := by
  have d := h.divide hf
  have he := d.periodic 0
  rw [zero_add] at he
  rw [h.ibp d.reg he hk]
  simp_rw [div_mul_cancel₀ _ (h.speed_pos _).ne']

theorem density_loop (i) : Loop L (density X i) := h.divide (h.toLoop.test_loop i)

private theorem decay_osc (hf : Loop L f) (hk : k ∈ cInt) (n : ℕ) :
    k ^ n * cmag (osc L X k f) ≼ₚ 1 := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    obtain ⟨s, _, he⟩ := NearlyInternalOn.exists_cmag_intervalIntegral_le (h.ni_osc hf.reg.ni k)
    unfold osc
    rw [sub_zero] at he
    actrop [he, h.Lsmall, mag_phase L X k s, (hf.smooth s).scalar]
  | succ n ih =>
    have hb := ih (h.divide hf).der
    rw [h.ibp_div hf hk, cmag_neg, mag_mul] at hb
    rw [pow_succ]
    ctrop [hb, h.freq_size k]

theorem decay (i) (hk : k ∈ cInt) (n : ℕ) :
    k ^ n * cmag (coeff L X i k) ≼ₚ 1 :=
  h.decay_osc (h.density_loop i) hk n

theorem ni_coeff (i) : NearlyInternal (coeff L X i) := by
  unfold coeff osc phase
  apply NearlyInternalOn.intervalIntegral_const
  exact ((h.density_loop i).reg.ni.after NearlyInternalOn.id.snd).smul
    (NearlyInternalOn.id.fst.cchar _ (h.ni_arc.after NearlyInternalOn.id.snd))

/-- Rank computed on this representative suffices. -/
theorem ripple (hr : ∀ k ∈ cInt, k ∈ Icc modeMin (modeMin ^ 2) →
    ‖(Matrix.of fun i j : Fin m => coeff L X i.val (k + j.val)).det‖ = 1) :
    Ripple m L X := by
  intro l W a _ rw' pw uw ra da e eqn k hk hk'
  have dx s : deriv X s = deriv a s • deriv W (a s) := by
    rw [eqn]
    exact ((diff rw' _).hasDerivAt.scomp s (diff ra _).hasDerivAt).deriv
  have ds s : deriv a s = speed X s := by
    apply (sq_eq_sq₀ (da s).le (h.speed_pos s).le).mp
    rw [speed, sq_rad, dx, rsq_smul, uw, mul_one]
  have dens i s : density X i s = speed X s * test W i (a s) := by
    rw [density, test, dx, ds, hess_diag_smul, sq, mul_assoc,
      mul_div_cancel_left₀ _ (h.speed_pos s).ne']
    rw [test, eqn]
    rfl
  have arc_a s : arc X s = a s - a 0 := by
    refine intervalIntegral_eq_sub ra.ni.onSet fun t _ => ?_
    rw [← ds]
    exact (diff ra t).hasDerivAt.hasDerivWithinAt
  have len : arc X L = l := by rw [arc_a, e, add_sub_cancel_left]
  have val i j (hj : j ∈ cInt) :
      waveTest l W i j = cchar l j (a 0) * coeff L X i j := by
    have nf := (regular_test rw' i).ni.smul (regular_cchar l j).ni
    have pf : Periodic (fun s => test W i s • cchar l j s) l :=
      fun s => by dsimp only; rw [periodic_test pw i, cchar_periodic l hj]
    unfold waveTest coeff osc
    rw [← intervalIntegral_const_mul (h.ni_osc (h.density_loop i).reg.ni j),
      ← intervalIntegral_period nf pf (a 0), ← e, ← intervalIntegral_substitution ordConnected_univ nf
        ra.ni.onSet (mapsTo_univ _ _)
        (fun t _ => (diff ra t).hasDerivAt.hasDerivWithinAt)]
    refine congrArg _ (funext fun s => ?_)
    rw [ds, dens, phase, len, mul_smul_comm, ← cchar_add, arc_a, add_sub_cancel,
      mul_smul]
  have matrix : testMatrix m l W k =
      (Matrix.of fun i j => coeff L X i.val (k + j.val)) *
        Matrix.diagonal (fun j => cchar l (k + j.val) (a 0)) := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact val _ _ (cInt.add_mem hk (natCast_mem cInt _))
  rw [matrix, Matrix.det_mul, norm_mul, hr k hk hk', Matrix.det_diagonal, norm_prod]
  simp_rw [norm_cchar, Finset.prod_const_one, mul_one]

end Fine

/-! ## Choosing an amplitude -/

/-- Pulse window width, much narrower than the wavelengths in `band`. -/
def δ : 𝓡 := (modeMin ^ 4)⁻¹

theorem δpos : 0 < δ := inv_pos.mpr (pow_pos modeMin_pos _)

theorem δtiny : δ ≺ₚ 1 := by unfold δ; ctrop [modeMin_big]

theorem δnorm : ‖δ‖ = 1 := by simp [δ, norm_modeMin]

def band : Set 𝓡 := irange modeMin (2 * modeMin ^ 2)

structure Mode (k : 𝓡) : Prop where
  int : k ∈ cInt
  big : 1 ≺ₚ k
  tiny : δ * k ≺ₚ 1
  norm : ‖k‖ = 1

theorem mode {k} (hk : k ∈ band) : Mode k := by
  obtain ⟨int, le, ge⟩ := mem_irange.mp hk
  have pos := modeMin_pos.trans_le le
  exact ⟨int, by ctrop [modeMin_big, modeMin_pos, le],
    by unfold δ; ctrop [ge, pos, modeMin_big],
    by ctrop (mode := fine) [modeMin_pos, norm_modeMin, le, ge]⟩

theorem band_add {k : 𝓡} (hk : k ∈ cInt) (hr : k ∈ Icc modeMin (modeMin ^ 2))
    (n : ℕ) : k + n ∈ band := by
  refine mem_irange.mpr ⟨cInt.add_mem hk (natCast_mem _ _),
    hr.1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  rw [two_mul]
  exact add_le_add hr.2 (by ctrop (mode := polylog) [modeMin_big])

/-- A positive floor of sharp norm one. -/
private theorem floor_exists : ∃ f : 𝓡, 0 < f ∧ ‖f‖ = 1 ∧
    ∀ n : ℕ, modeMin ^ n * f ≼ₚ 1 := by
  obtain ⟨hp, hl, hn⟩ := small_exp (x := -crpow clogN 0.4) (by ctrop)
  refine ⟨_, hp, hn, fun n => ?_⟩
  have pos := pow_pos modeMin_pos n
  have le : modeMin ^ n * cexp (-crpow clogN 0.4) ≤ 1 := by
    rw [← clog_le_clog_iff (mul_pos pos hp) zero_lt_one, clog_mul pos.ne' hp.ne', hl,
      clog_pow modeMin_pos.ne', clog_modeMin, clog_one, ← sub_eq_add_neg, sub_nonpos]
    ctrop [crpow_pos clogN_pos.ne' (0.4 : ℝ)]
  ctrop [le, mul_pos pos hp]

/-- Oscillatory integrals prior to pulsing are negligible even at
the scale of the expected response (size `a*k*δ`). -/
structure Amplitude (m : ℕ) (L : 𝓡) (X : 𝓡 → Plane) (a : 𝓡) : Prop where
  norm : ‖a‖ = 1
  tiny : ∀ n : ℕ, a ≼ₚ δ ^ n
  low : ∀ k ∈ band, ∀ i : Fin m, cmag (coeff L X i.val k) ≼ₚ a * δ

theorem amplitude (h : Fine L X) (m : ℕ) : ∃ a, Amplitude m L X a := by
  obtain ⟨f, hp, hn, hf⟩ := floor_exists
  -- Maximum over the floor and all coefficients on the band.
  let S := {f} ∪ ⋃ i : Fin m, (fun k => cmag (coeff L X i.val k)) '' band
  have ks : KSet S := kSet_singleton.union (KSet.iUnion fun i =>
    kSet_irange.image (ni_cmag.after (h.ni_coeff i.val)).onSet)
  obtain ⟨b, hb, hi⟩ := ks.exists_isMaxOn ⟨f, .inl rfl⟩ NearlyInternalOn.id
  have hd (n : ℕ) : modeMin ^ n * b ≼ₚ 1 := by
    rcases hb with eq | hb
    · exact (show b = f from eq) ▸ hf n
    obtain ⟨i, k, hk, rfl⟩ := mem_iUnion.mp hb
    obtain ⟨int, le, -⟩ := mem_irange.mp hk
    actrop [pow_le_pow_left₀ modeMin_pos.le le n, h.decay i.val int n, pow_pos modeMin_pos n]
  refine ⟨b / δ, ?_, fun n => ?_, fun k hk i => ?_⟩
  · have bd : b ≼ₚ 1 := by simpa using hd 0
    ctrop (mode := fine) [bd, hn, hp, δnorm, show f ≤ b from hi (.inl rfl)]
  · unfold δ
    rw [inv_pow, ← pow_mul]
    have t := hd (4 * n + 4)
    rw [pow_add] at t
    ctrop [t, pow_pos modeMin_pos (4 * n)]
  · have le : cmag (coeff L X i.val k) ≤ b := hi (.inr (mem_iUnion.mpr ⟨i, k, hk, rfl⟩))
    actrop [le, δpos]

/-! ## The pulse, and its weight for integration -/

namespace Sites
variable (p : Sites m L ε)

def windows (s : 𝓡) := ∑ i, bump (p.c i) δ s

def weight (s : 𝓡) := δ + p.windows s

def pulse (a s : 𝓡) := a * p.windows s

private theorem reg : Regular p.windows := RegularOn.sum fun _ _ => regular_bump _ _

theorem regular_pulse (a) : Regular (p.pulse a) := (RegularOn.const a).mul p.reg

private theorem nonneg (s) : 0 ≤ p.windows s := Finset.sum_nonneg fun _ _ => bump_nonneg ..

private theorem fit : δ ≼ₐ p.r := by ctrop (mode := polylog) [δtiny, p.big]

private theorem jet (s) : VJet .poly {δ} p.windows s 1 := VJet.sum fun _ _ => jet_bump ..

theorem mass (i) : intervalIntegral 0 L (bump (p.c i) δ) = δ :=
  bump_mass δpos (p.mem i) (by ctrop [p.fit, p.left i]) (by ctrop [p.fit, p.edge (.inr p.end_le) i])

theorem weight_ge (s) : δ ≤ p.weight s := le_add_of_nonneg_right (p.nonneg s)

theorem weight_small (s) : p.weight s ≼ₚ 1 := by
  unfold weight
  ctrop [δtiny, (p.jet s).scalar]

theorem bump_le (i s) : bump (p.c i) δ s ≤ p.weight s :=
  (Finset.single_le_sum (f := fun i => bump (p.c i) δ s)
    (fun _ _ => bump_nonneg ..) (Finset.mem_univ i)).trans (le_add_of_nonneg_left δpos.le)

theorem off (a) {s} (hs : Edge ε s) :
    p.pulse a =ᶠ[𝓝 s] fun _ => 0 := by
  have h := eventually_all.mpr fun i =>
    bump_off δpos (show δ ≺ₐ s - p.c i by ctrop [p.fit, p.edge hs i])
  filter_upwards [h] with t ht
  rw [pulse, windows, Finset.sum_eq_zero (fun i _ => ht i), mul_zero]

theorem pulse_bound (a s) : p.pulse a s ≼ₚ a * p.weight s := by
  unfold pulse weight
  ctrop [δpos, p.nonneg s]

private theorem pulse_jet (a s) : VJet .poly {δ} (p.pulse a) s a := by
  have j : VJet .poly {δ} (fun _ => a) s a := VJet.const (by actrop)
  exact (j.mul (p.jet s)).mono (by ctrop)

theorem deriv_bound (a s) : deriv (p.pulse a) s ≼ₚ a / δ := by
  have h := ((p.pulse_jet a s).cd (mem_singleton δ)).scalar
  rw [dirDerivWithin, fderivWithin_univ, fderiv_eq_smul_deriv, smul_eq_mul] at h
  ctrop [h, δpos]

/-- Smooth despite narrow width, by the choice of amplitude. -/
theorem smooth {a} (ha : ∀ n : ℕ, a ≼ₚ δ ^ n) (s) : Smooth (p.pulse a) s := by
  have jet := p.pulse_jet a s
  refine ⟨jet.reg, fun ds hs => ?_⟩
  have h := jet.bound (ds.map (δ • ·)) (by
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    rw [show e = 1 from hs e he, smul_eq_mul, mul_one]; exact rfl)
  rw [jet.reg.cdr.cds_smul_dirs] at h
  actrop [h, ha ds.length, pow_pos δpos ds.length]

/-- Weight pays for localization: we gain a factor of δ. -/
theorem paid {F F₀ : Type} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [Model F (fun _ => F₀)] [ModelNorm F (fun _ => F₀)] [FiniteDimensional ℝ F₀]
    {f : 𝓡 → F} {x b : 𝓡} (hx : x ∈ Icc 0 L)
    (hf : NearlyInternal f) (h : ∀ s ∈ Icc 0 L, cmag (f s) ≼ₚ b * p.weight s) :
    cmag (intervalIntegral 0 x f) ≼ₚ b * δ := by
  -- Average of weight.
  have avg : intervalIntegral 0 L p.weight ≼ₚ δ := by
    unfold weight
    rw [intervalIntegral_add (NearlyInternalOn.const _) p.reg.ni.onSet, intervalIntegral_const,
      smul_eq_mul, sub_zero]
    unfold windows
    rw [intervalIntegral_sum (fun _ _ => (regular_bump _ _).ni.onSet)]
    simp_rw [p.mass, Finset.sum_const, nsmul_eq_mul]
    ctrop [p.Lsmall]
  -- Bound by the mass on the full interval; then Cauchy mean value.
  have nf := ni_cmag.after hf
  have bd : cmag (intervalIntegral 0 x f) ≤ intervalIntegral 0 L (fun s => cmag (f s)) := by
    rw [← intervalIntegral_add_adjacent (b := x) nf.onSet nf.onSet]
    exact (NearlyInternalOn.cmag_intervalIntegral_le_intervalIntegral hf.onSet hx.1).trans
      (le_add_of_nonneg_right
      (intervalIntegral_nonneg hx.2 nf.onSet (fun _ _ => cmag_nonneg _)))
  have nw : NearlyInternal p.weight := (NearlyInternalOn.const δ).add p.reg.ni
  obtain ⟨t, ht, eq⟩ := (ni_intervalIntegral_right nf 0).onSet.cauchy_mvt_Ioo
    (ni_intervalIntegral_right nw 0).onSet p.Lpos
    (fun _ _ => hasDerivAt_intervalIntegral nf _ _) (fun _ _ => hasDerivAt_intervalIntegral nw _ _)
  simp only [intervalIntegral_same, sub_zero] at eq
  actrop [bd, avg, eq, h t (Ioo_subset_Icc_self ht), δpos.trans_le (p.weight_ge t)]

end Sites

/-! ## Inserting the pulse -/

/-- The pair of curves before and after pulsing. -/
structure Train (p : Sites m L ε) (X Z : 𝓡 → Plane) (a : 𝓡) : Prop
    extends Amplitude m L X a where
  old : Fine L X
  new : Fine L Z
  det : 1 ≼ₚ (sampleMatrix p X).det
  move : ∀ s ∈ Icc 0 L, Z s = X s + p.pulse a s • normal X s
  vel : ∀ s ∈ Icc 0 L, deriv Z s =
    deriv X s + deriv (p.pulse a) s • normal X s + p.pulse a s • deriv (normal X) s

theorem train (p : Sites m L ε) (hy : Loop L Y) (hs : ∀ s, rsq (deriv Y s) = 1) :
    ∃ X Z a, Edit L ε Y Z ∧ Train p X Z a := by
  obtain ⟨X, hx, he, det⟩ := sample_edit p hy
  have old := fine p hs hx he
  obtain ⟨a, ha⟩ := amplitude old m
  let D s := p.pulse a s • normal X s
  have n := hx.normal_loop
  have der s : deriv D s =
      deriv (p.pulse a) s • normal X s + p.pulse a s • deriv (normal X) s := by
    unfold D
    rw [deriv_fun_smul (diff (p.regular_pulse a) s) (diff n.reg s), add_comm]
  have smooth s : Smooth D s :=
    ((p.smooth ha.tiny s).smul (n.smooth s)).mono (by ctrop)
  have close s : cmag (D s) ≺ₐ ε ∧ cmag (deriv D s) ≺ₐ ε := by
    have tiny : p.pulse a s ≺ₚ ε := by
      ctrop [p.pulse_bound a s, p.weight_small s, ha.tiny 1, δtiny, p.ebig]
    rw [der]
    constructor
    · actrop (mode := polylog) [tiny, (n.smooth s).eval]
    · actrop (mode := polylog) [tiny, (n.smooth s).eval, (n.der.smooth s).eval,
        p.deriv_bound a s, ha.tiny 2, δtiny, p.ebig]
  have off s (hs : Edge ε s) : D =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [p.off a hs] with t ht
    unfold D
    rw [ht, zero_smul]
  obtain ⟨Z, hz, step, eq⟩ := edit p.Lpos p.end_le hx D ((p.regular_pulse a).smul n.reg)
    (fun s _ => smooth s) (fun s _ => close s) off
  have both := he.trans step
  exact ⟨X, Z, a, both, ha, old, fine p hs hz both, det,
    (fun s h => (eq s h).1), fun s h => by rw [(eq s h).2, der, add_assoc]⟩

end RippleAux
end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
