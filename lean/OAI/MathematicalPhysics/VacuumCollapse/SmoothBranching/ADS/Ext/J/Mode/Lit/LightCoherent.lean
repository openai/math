module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLightGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The coherent circle

Towards the Floquet decomposition of F E2. Use coherent states to
develop Hermite analysis over K, including the ladder identities
at arbitrary levels. This file develops the unnormalized states:
widths, differential relations and estimates on the norms.
Finally deduce normalized ladder equations, width and completeness.

* `circle`: oscillator coherent state, Gaussian times modulation,
  centered on a circle in phase space. The exponent is polynomial
  in the unit complex phase.
* `tone r h`: real Fourier coefficient in angle. Ladder equations
  by differentiation; norm recursion by integration by parts.
* Matched tone at radius √h is never zero: its norm dominates
  all the others at this radius, and thus cannot be too small
  (by Parseval and frequency cutoff).
* Each level propagates radially, by a first-order ODE, from
  the matched tone. Thus ≥0 multiple of the normalized Hermite
  function `H h` at all nonnegative radii.
* `H_complete`: orthogonality to all levels implies orthogonality
  to all modulated Gaussians. Completeness then follows by Fourier
  uniqueness.
* We use P for spatial width here, so level cost is 2P.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KRing
open ZoomCalc Hermite
open scoped ComplexConjugate

variable [Zoom]

/-- Unnormalized ground Gaussian. -/
def bell (x : K) := K.exp (-(x^2 / 2))

theorem bell_ok (x : K) : ExpOK (-(x^2 / 2)) :=
  ExpOK.zero.of_le (neg_nonpos.mpr (by positivity))

theorem bell_nn (x : K) : 0 ≤ bell x := K.exp_nonneg (bell_ok x)

theorem bell_le (x : K) : bell x ≤ 1 :=
  (K.exp_le_exp ExpOK.zero (neg_nonpos.mpr (by positivity))).trans K.exp_zero.le

theorem bell_price (x : K) : Price 0 (bell x) :=
  Price.one.of_le (bell_nn x) (bell_le x)

@[simp] theorem bell_zero : bell 0 = 1 := by simp [bell]

theorem bell_short {x : K} (hx : bell x ≠ 0) : Price 0 x := by
  have e := K.log_exp (bell_ok x) (lt_of_le_of_ne (bell_nn x) (Ne.symm hx))
  have h := Price.log ((-(x^2 / 2)).exp)
  rw [e] at h
  zprice [h]

theorem Step.arc_bell [ElemTheory] {f : K → K} (hf : Step 0 f) :
    Arc (fun t => bell (f t)) := by
  by_cases h : ∃ t ∈ delta, bell (f t) ≠ 0
  · obtain ⟨t, ht, hn⟩ := h
    have F := (hf.mono (by simp : (0:ℝ)+0 ≤ 0)).flex le_rfl ht (bell_short hn)
    refine Arc.exp ?_ (bell_ok _) fun u hu => ?_
    · simp only [div_eq_mul_inv]
      exact ((hf.arc.pow _).mul (.const _)).neg
    · zprice [F.price u hu, F.price 0 zero_mem_delta]
  · push Not at h
    exact (Arc.const 0).congr fun _ ht => (h _ ht).symm

variable {A S : Type} [Reps A S] {U : Set A} {P : ℝ}

theorem lifts_bell {x : A → K} (hx : LiftsOn x U) :
    LiftsOn (fun z => bell (x z)) U := by
  refine LiftsOn.exp ?_ fun _ _ => bell_ok _
  simp only [div_eq_mul_inv]
  exact ((hx.pow _).mul (.const _)).neg

local notation "rt" => K.sqrt 2
local notation "τ" => 2 * K.pi

def recoil (r t : K) := rt * r * K.cos (τ * t)
def kick (r t : K) := rt * r * K.sin (τ * t)

theorem circle_eq (r t x : K) :
    circle r t x = bell (x - recoil r t) •
      KC.phase (kick r t * (x - recoil r t / 2)) := rfl

theorem lifts_circle {r t x : A → K}
    (hr : LiftsOn r U) (ht : LiftsOn t U) (hx : LiftsOn x U) :
    LiftsOn (fun z => circle (r z) (t z) (x z)) U := by
  have a := (LiftsOn.const τ).mul ht
  have b := (LiftsOn.const rt).mul hr
  have c := b.mul a.cos
  simp only [circle_eq, div_eq_mul_inv]
  exact (lifts_bell (hx.sub c)).smul
    ((b.mul a.sin).mul (hx.sub (c.mul (.const _)))).phase

theorem circle_price (r t x : K) : Price 0 (circle r t x) := by
  simpa only [circle_eq, add_zero] using (bell_price (x - recoil r t)).smul
    (.phase (kick r t * (x - recoil r t / 2)))

theorem circle_short (hP : 0 ≤ P) {r t x} (hr : Price (-P) r)
    (hn : circle r t x ≠ 0) : Price (-P) x := by
  have d := bell_short (x := x - recoil r t) (by
    intro e; apply hn; rw [circle_eq, e, zero_smul])
  have c : Price (-P) (recoil r t) := by
    unfold recoil
    zprice [hr, Price.cos (τ*t)]
  exact sub_add_cancel x _ ▸ (d.mono (neg_nonpos.mpr hP)).add c

section
variable [ElemTheory] [ArcTheory]

theorem circle_arc (hP : 0 ≤ P) {r t x : K → K}
    (hr : Flex (2*P) (-P) r) (ht : Step (2*P) t) (hx : Step P x) :
    Arc (fun z => circle (r z) (t z) (x z)) := by
  by_cases h : ∃ z ∈ delta, circle (r z) (t z) (x z) ≠ 0
  · obtain ⟨z, hz, hn⟩ := h
    have X : Flex (2*P) (-P) x := (hx.mono (by linarith)).flex (by positivity)
      hz (circle_short hP (hr.price z hz) hn)
    have a := ht.scale0 (c := τ) (by zprice [])
    have b := (Flex.const (by zprice [] : Price 0 rt)).pre hr
    have c := a.through ⟨.cos .id, hol_cos⟩ (fun s => by
      rw [(hasDifZ_cos s 1).difZ, mul_one]; exact (Price.sin _).neg) (by positivity)
    have d := a.through ⟨.sin .id, hol_sin⟩ (fun s => by
      rw [(hasDifZ_sin s 1).difZ, mul_one]; exact Price.cos _) (by positivity)
    have C := b.post ⟨(zero_add (2*P)).symm ▸ c, fun _ _ => .cos _⟩
    have D := b.post ⟨(zero_add (2*P)).symm ▸ d, fun _ _ => .sin _⟩
    have phase := D.mul (X.sub (C.post (.const (by zprice [] : Price 0 (2:K)⁻¹))))
    simp only [circle_eq, div_eq_mul_inv]
    exact ((X.sub C).toStep.mono (by linarith)).arc_bell.smul
      (phase.toStep.mono (by linarith)).phase
  · push Not at h
    exact (Arc.const 0).congr fun _ hz => (h _ hz).symm

theorem circle_t (hP : 0 ≤ P) {r} (hr : Price (-P) r) (x : K) :
    UniformZ (2*P) (fun t => circle r t x) :=
  ⟨lifts_circle (.const _) .id (.const _), fun _ _ a m =>
    circle_arc hP (.const hr) (.of_maps a m) (.const _)⟩

theorem circle_x (hP : 0 ≤ P) {r} (hr : Price (-P) r) (t : K) :
    UniformZ P (circle r t) :=
  ⟨lifts_circle (.const _) (.const _) .id, fun _ _ a m =>
    circle_arc hP (.const hr) (.const _) (.of_maps a m)⟩

end

/-! ## The exponent polynomial -/

def packet (r x z : KC) :=
  ((-x*x - r*r - (r*z)*(r*z)) * 2⁻¹ + rt * (r*z) * x)

theorem rt_sq : rt ^ 2 = 2 := K.sq_sqrt (by positivity)

theorem packet_re (r t x : K) :
    (packet r x (KC.wave t)).re = -((x - recoil r t)^2 / 2) := by
  unfold packet recoil
  have h : (KC.wave t).re = K.cos (τ*t) := KC.phase_re _
  kring +merge [h, rt_sq, KC.normSq_apply (KC.wave t), KC.normSq_wave t]

theorem circle_packet (r t x : K) :
    circle r t x = (packet r x (KC.wave t)).exp := by
  have i : (packet r x (KC.wave t)).im = kick r t * (x - recoil r t / 2) := by
    unfold packet kick recoil
    have h : (KC.wave t).re = K.cos (τ*t) := KC.phase_re _
    have k : (KC.wave t).im = K.sin (τ*t) := KC.phase_im _
    kring +merge [h, k, rt_sq]
  rw [KC.exp, i, packet_re, circle_eq, bell]
  kring +merge

theorem circle_per (r x : K) : PeriodicZ (fun t => circle r t x) := by
  intro t y hy
  have i : IntK y := hy ()
  dsimp only
  rw [circle_packet, circle_packet, KC.wave_add, i.wave_eq_one, mul_one]

theorem circle_refl (r t x : K) :
    conj (circle r t x) = circle r (-t) x := by
  rw [circle_packet, circle_packet, KC.conj_exp, ← KC.conj_wave]
  congr 1
  unfold packet
  kring +merge

theorem circle_flip (r t x : K) : circle r t (-x) = circle r (t+1/2) x := by
  have h : KC.wave (1/2) = -1 := by
    rw [KC.wave, show τ * (1/2) = K.pi by kring, KC.phase_pi]
  rw [circle_packet, circle_packet, KC.wave_add, h]
  congr 1
  unfold packet
  kring +merge

def stretch (r t x : K) :=
  (↑rt / 2 * KC.wave t) *
    ((2*(x:KC) - rt * (r:KC) * KC.wave t) * circle r t x)

theorem wire_cast {x : K → K} {u v : K} (h : HasDifZ x u 1 v) :
    HasDifZ (fun z => (x z : KC)) u 1 v := by
  simpa only [smul_zero, add_zero, KC.smul_def, mul_one] using h.smul (.const (1:KC))

section
variable [ElemTheory]

theorem wire_circle {r t x : K → K} {u dr dt dx : K}
    (hr : HasDifZ r u 1 dr) (ht : HasDifZ t u 1 dt) (hx : HasDifZ x u 1 dx) :
    HasDifZ (fun v => circle (r v) (t v) (x v)) u 1
      (((dr:KC) + KC.I * (τ:K) * dt * r u) * stretch (r u) (t u) (x u)
        + (dx * ((rt:KC) * r u * KC.wave (t u) - x u) - (dr:KC) * r u) *
          circle (r u) (t u) (x u)) := by
  have X := wire_cast hx
  have R := wire_cast hr
  have Z := R.mul ht.wave
  have g := ((((X.neg.mul X).sub (R.mul R)).sub (Z.mul Z)).mul (.const 2⁻¹)).add
    (((HasDifZ.const (rt:KC)).mul Z).mul X)
  change HasDifZ (fun z => packet (r z) (x z) (KC.wave (t z))) _ _ _ at g
  have e := g.cexp (by rw [packet_re]; exact bell_ok _)
  simp only [← circle_packet] at e
  convert e using 1
  unfold stretch
  kring +merge [rt_sq]

theorem circle_dx (r t x : K) :
    HasDifZ (circle r t) x 1
      (((rt:KC) * r * KC.wave t - x) * circle r t x) := by
  convert wire_circle (u := x) (.const r) (.const t) .id using 1
  kring +merge

theorem circle_dr (r t x : K) :
    HasDifZ (fun v => circle v t x) r 1 (stretch r t x - r * circle r t x) := by
  convert wire_circle (u := r) .id (.const t) (.const x) using 1
  kring +merge

theorem circle_dt (r t x : K) :
    HasDifZ (fun v => circle r v x) t 1
      (KC.I * (τ:K) * r * stretch r t x) := by
  convert wire_circle (u := t) (.const r) .id (.const x) using 1
  kring +merge

end

/-! ## Circle Fourier coefficients -/

def rotor (r x : K) (t : K) := circle r t x
def tone (r h x : K) := (coeff r h x).re

theorem coeff_eq (r h x : K) : coeff r h x = fourierCoeffZ (rotor r x) h := by
  simp only [fourierCoeffZ_apply, waveZ, pairZ_k, neg_mul, smul_eq_mul]
  unfold coeff
  exact integralZ_congr fun _ _ => mul_comm _ _

theorem lifts_rotor (r x : K) : Lifts (rotor r x) :=
  lifts_circle (.const _) .id (.const _)

theorem coeff_short (hP : 0 ≤ P) {r h x} (hr : Price (-P) r)
    (hn : coeff r h x ≠ 0) : Price (-P) x := by
  by_contra g
  have z : rotor r x = (fun _ => 0) :=
    funext fun _ => not_ne_iff.mp fun n => g (circle_short hP hr n)
  exact hn (by rw [coeff_eq, z, fourierCoeffZ_zero])

theorem tone_short (hP : 0 ≤ P) {r h x} (hr : Price (-P) r)
    (hn : tone r h x ≠ 0) : Price (-P) x :=
  coeff_short hP hr (h := h) (fun e => hn (by simp [tone, e]))

section
variable [FourierTheory]

theorem cast_tone (r : K) {h} (hi : IntK h) (x : K) : (tone r h x : KC) = coeff r h x := by
  have s : conj (coeff r h x) = coeff r h x := by
    rw [coeff_eq, conj_fourierCoeffZ,
      show (fun t => conj (rotor r x t)) = fun t => rotor r x (-t) from
        funext fun _ => circle_refl ..,
      fourierCoeffZ_reflect (lifts_rotor r x) (circle_per r x) (k := -h) (fun _ => hi.neg), neg_neg]
  unfold tone
  kring +merge [s]

theorem coeff_price (r h x : K) : Price 0 (coeff r h x) := by
  rw [coeff_eq]
  exact price_fourierCoeffZ ((lifts_rotor r x).mono (Set.subset_univ _))
    (fun t _ => circle_price r t x) h

theorem tone_price (r h x : K) : Price 0 (tone r h x) := (coeff_price r h x).re

theorem tone_flip (r : K) {h} (hi : IntK h) (x : K) :
    tone r h (-x) = K.cos (K.pi*h) * tone r h x := by
  have e : coeff r h (-x) = KC.phase (K.pi*h) * (tone r h x : KC) := by
    rw [cast_tone r hi, coeff_eq,
      show rotor r (-x) = fun t => rotor r x (t+1/2) from funext fun _ => circle_flip ..,
      fourierCoeffZ_translate (lifts_rotor r x) (circle_per r x) _ (fun _ => hi),
      ← coeff_eq, smul_eq_mul, waveZ, pairZ_k, KC.wave,
      show τ * (h * (1/2)) = K.pi*h by kring]
  rw [tone, e, ← KC.phase_re]
  kring +merge

theorem tone_ground (x : K) : tone 0 0 x = bell x := by
  have e : rotor 0 x = (fun _ => (bell x : KC)) := by
    funext t
    simp [rotor, circle_eq, kick, recoil, KC.smul_def]
  rw [tone, coeff_eq, e, fourierCoeffZ_const _ (fun _ => IntK.zero), ite_eq_left rfl]
  kring

variable [ElemTheory] [ArcTheory]

theorem coeff_band (hP : 0 ≤ P) {r} (hr : Price (-P) r) {h} (hi : IntK h)
    {x} (hn : coeff r h x ≠ 0) : Price (-(2*P)) h := by
  rw [coeff_eq] at hn
  exact (hol_iff_fourierCoeffZ (lifts_rotor r x) (circle_per r x)).mp
    (circle_t hP hr x).hol h (fun _ => hi) hn

end

section
variable [IntegrationTheory] [GenericTheory]

theorem lifts_coeff {r h x : A → K}
    (hr : LiftsOn r U) (hh : LiftsOn h U) (hx : LiftsOn x U) :
    LiftsOn (fun z => coeff (r z) (h z) (x z)) U := by
  unfold coeff
  apply LiftsOn.integralZ_finite
  have i : LiftsOn id (U ×ˢ (unitZ : MeasureZ K).set) := .id
  have m : Set.MapsTo Prod.fst (U ×ˢ (unitZ : MeasureZ K).set) U := fun _ h => h.1
  exact (lifts_circle (hr.comp i.fst m) i.snd (hx.comp i.fst m)).mul
    ((hh.comp i.fst m).mul i.snd).neg.wave

theorem lifts_tone {r h x : A → K}
    (hr : LiftsOn r U) (hh : LiftsOn h U) (hx : LiftsOn x U) :
    LiftsOn (fun z => tone (r z) (h z) (x z)) U :=
  (lifts_coeff hr hh hx).re

theorem tone_x [ElemTheory] [ArcTheory] (hP : 0 ≤ P) {r} (hr : Price (-P) r) (h : K) :
    UniformZ P (tone r h) := by
  refine ⟨lifts_tone (.const _) (.const _) .id, fun x f a m => Arc.re ?_⟩
  unfold coeff
  exact arc_integralZ_finite
    (fun t _ => ((circle_x hP hr t).hol x a m).mul (.const _))
    (fun _ _ => (lifts_circle (.const _) .id (.const _)).mul
      ((LiftsOn.const _).mul .id).neg.wave)

end

theorem wire_fourier [IntegrationTheory] (h x : K) {f g : K → K → KC}
    (lf : Lifts (Function.uncurry f)) (lg : Lifts (Function.uncurry g))
    (d : ∀ y t, HasDifZ (fun z => f z t) y 1 (g y t)) :
    HasDifZ (fun y => fourierCoeffZ (f y) h) x 1 (fourierCoeffZ (g x) h) := by
  have w : LiftsOn (fun z : K × K => KC.wave (-h * z.2))
      (Set.univ ×ˢ unitZ.set) := ((LiftsOn.const _).mul (.snd .id)).wave
  simp only [fourierCoeffZ_apply, waveZ, pairZ_k, smul_eq_mul]
  refine hasDifZ_integralZ (f := fun y t => KC.wave (-h*t) * f y t)
    (g := fun y t => KC.wave (-h*t) * g y t) NearZ.univ
    (w.mul (lf.mono (Set.subset_univ _))) (w.mul (lg.mono (Set.subset_univ _))) ?_
  intro y _ t _
  simpa only [zero_mul, zero_add] using (HasDifZ.const (KC.wave (-h*t))).mul (d y t)

theorem fourier_const (a : KC) (f : K → KC) (h : K) :
    fourierCoeffZ (fun t => a * f t) h = a * fourierCoeffZ f h := fourierCoeffZ_smul ..

theorem fourier_wave (f : K → KC) (h : K) :
    fourierCoeffZ (fun t => KC.wave t * f t) h = fourierCoeffZ f (h-1) := by
  rw [← fourierCoeffZ_modulate]
  simp only [waveZ, pairZ_k, one_mul, smul_eq_mul]

theorem lifts_stretch {r t x : A → K}
    (hr : LiftsOn r U) (ht : LiftsOn t U) (hx : LiftsOn x U) :
    LiftsOn (fun z => stretch (r z) (t z) (x z)) U :=
  let w := ht.wave
  ((LiftsOn.const _).mul w).mul
    ((((LiftsOn.const _).mul hx.ofK).sub (((LiftsOn.const _).mul hr.ofK).mul w)).mul
      (lifts_circle hr ht hx))

theorem flex_re {f : K → KC} {x v} (h : HasDifZ f x 1 v) :
    HasDifZ (fun y => (f y).re) x 1 v.re := h.linear KC.reₗ

def thrust (r h x : K) := fourierCoeffZ (fun t => stretch r t x) h

theorem thrust_re (r h x : K) :
    (thrust r h x).re =
      rt/2 * (2*x*tone r (h-1) x - rt*r * tone r (h-1-1) x) := by
  have e : (fun t => stretch r t x) = (fun t => ↑rt / 2 * (KC.wave t *
      (2*(x:KC) * rotor r x t - ((rt:KC)*r) * (KC.wave t * rotor r x t)))) := by
    funext; unfold stretch rotor; kring +merge
  rw [thrust, e, fourier_const, fourier_wave, fourierCoeffZ_sub, fourier_const,
    fourier_const, fourier_wave, ← coeff_eq, ← coeff_eq]
  unfold tone
  kring +merge

section
variable [ElemTheory] [IntegrationTheory]

theorem tone_dx (r h x : K) :
    HasDifZ (tone r h) x 1 (rt*r*tone r (h-1) x - x*tone r h x) := by
  let g (y t : K) := (rt:KC)*r * (KC.wave t * rotor r y t) - y * rotor r y t
  have i : Lifts (id : K × K → _) := .id
  have f := lifts_circle (.const r) i.snd i.fst
  have d := wire_fourier h x (f := rotor r) (g := g) f
    (((LiftsOn.const _).mul (i.snd.wave.mul f)).sub (i.fst.ofK.mul f))
    (fun y t => (circle_dx r t y).congr_value (by unfold g rotor; kring +merge))
  simp only [g, fourierCoeffZ_sub, fourier_const, fourier_wave, ← coeff_eq] at d
  exact (flex_re d).congr_value (by unfold tone; kring +merge)

theorem tone_dr (r h x : K) :
    HasDifZ (fun v => tone v h x) r 1 ((thrust r h x).re - r*tone r h x) := by
  have i : Lifts (id : K × K → _) := .id
  have f := lifts_circle i.fst i.snd (.const x)
  have d := wire_fourier h r (f := fun v => rotor v x)
    (g := fun v t => stretch v t x - v * rotor v x t) f
    ((lifts_stretch i.fst i.snd (.const x)).sub (i.fst.ofK.mul f))
    (fun v t => circle_dr v t x)
  simp only [fourierCoeffZ_sub, fourier_const, ← coeff_eq] at d
  exact (flex_re d).congr_value (by unfold tone thrust; kring +merge)

end

theorem tone_thrust [ElemTheory] [FourierTheory] (r : K) {h} (hi : IntK h) (x : K) :
    h * tone r h x = r * (thrust r h x).re := by
  have d := fourierCoeffZ_of_hasDifZ (lifts_rotor r x) (circle_per r x)
    (g := fun t => KC.I * (τ:K) * r * stretch r t x)
    ((LiftsOn.const _).mul (lifts_stretch (.const r) .id (.const x)))
    (fun t => circle_dt r t x) (k := h) (fun _ => hi)
  rw [fourier_const, pairZ_k, ← coeff_eq, smul_eq_mul] at d
  unfold tone thrust
  kring +merge [d, congrArg conj d, K.pi_pos.ne']

theorem tone_ladder [ElemTheory] [FourierTheory] (r : K) {h} (hi : IntK h) (x : K) :
    h * tone r h x =
      rt * r/2 * (2*x*tone r (h-1) x - rt*r*tone r (h-1-1) x) := by
  rw [tone_thrust r hi, thrust_re]; kring

/-! ## Norms -/

def mass (r h : K) := ∫ᶻ x, tone r h x ^ 2

theorem price_loss (x : K) : ∃ P, 0 ≤ P ∧ Price (-P) x :=
  let ⟨p, hp⟩ := exists_price x
  ⟨max 0 (-p), le_max_left .., hp.mono (by have := le_max_right 0 (-p); linarith)⟩

variable [IntegrationTheory] [GenericTheory]

theorem tone_integrable (r h : K) : IntegrableZ (tone r h) volumeZ :=
  let ⟨_, hp, hr⟩ := price_loss r
  (lifts_tone (.const _) (.const _) .id).integrable_volumeZ
    ⟨_, fun _ => tone_short hp hr⟩

theorem charge_integrable (r h : K) :
    IntegrableZ (fun x => tone r h x ^ 2) volumeZ := by
  simp only [sq]
  exact (tone_integrable ..).mul (tone_integrable ..)

theorem mass_nn (r h : K) : 0 ≤ mass r h :=
  volumeZ_nonneg (charge_integrable r h) fun _ => sq_nonneg _

theorem mass_pos {r h x : K} (hn : tone r h x ≠ 0) : 0 < mass r h :=
  volumeZ_pos (charge_integrable r h) (fun _ => sq_nonneg _) (sq_pos_of_ne_zero hn)

theorem size_sq (r h : K) : size r h ^ 2 = mass r h := K.sq_sqrt (mass_nn r h)

section
variable [ElemTheory] [FourierTheory]

theorem mass_step (r : K) {h} (hi : IntK h) :
    r^2 * mass r (h-1) = h * mass r h := by
  rw [mass, mass, ← sub_eq_zero, ← integralZ_const_mul, ← integralZ_const_mul,
    ← integralZ_sub]
  have p := ((tone_integrable r h).mul (tone_integrable r (h-1))).mul_left
    (.const (rt*r/2))
  apply volumeZ_dif (v := 1) p
    (((charge_integrable ..).mul_left (.const _)).sub
      ((charge_integrable ..).mul_left (.const _)))
  intro x
  exact ((HasDifZ.const _).mul ((tone_dx r h x).mul (tone_dx r (h-1) x))).congr_value
    (by kring +merge [rt_sq, tone_ladder r hi x])

theorem tone_dead (r : K) {h} (hi : IntK h) (dn : h < 0) (x : K) :
    tone r h x = 0 := by
  by_contra n
  exact not_lt_of_ge (mul_nonneg (sq_nonneg r) (mass_nn r (h-1)))
    ((mass_step r hi).trans_lt (mul_neg_of_neg_of_pos dn (mass_pos n)))

theorem mass_dead (r : K) {h} (hi : IntK h) (dn : h < 0) : mass r h = 0 := by
  simp [mass, tone_dead r hi dn]

/-- Off center the coefficients are exponential multiples (possibly
zero) of the central one, by this ODE. -/
theorem stretch_drift (r : K) {h} (hi : IntK h) (hp : h ≠ 0 → r ≠ 0) (x : K) :
    HasDifZ (fun v => tone v h x) r 1 ((h/r-r) * tone r h x) := by
  refine (tone_dr r h x).congr_value ?_
  by_cases z : h = 0
  · subst h
    rw [thrust_re, tone_dead _ (IntK.zero.sub .one) (by simp),
      tone_dead _ ((IntK.zero.sub .one).sub .one) (by norm_num)]
    kring
  · kring +merge [hp z, tone_thrust r hi x]

end

section

omit [GenericTheory]

variable {D T : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]

omit [IntegrationTheory] in
theorem cube_contains {p : ℝ} {x : D} (h : Price p x) :
    Cart.LE (Cart.const (-mon (p-1))) x ∧ Cart.LE x (Cart.const (mon (p-1))) := by
  have e i := abs_le.mp (((Cart.price_iff.mp h) i).high (sub_lt_self p one_pos)).abs_lt_mon.le
  constructor <;> intro i <;> rw [Cart.coord_const]
  exact (e i).1
  exact (e i).2

variable [Reps D T] [AddCommGroup T] [Module ℝ T] [RepsCart D T]
  {B R : Type}

omit [IntegrationTheory] in
theorem lift_by_cost [Reps B R] {d : A → D} (hd : LiftsOn d U)
    {f : A → B}
    (h : ∀ (V : Set A), V ⊆ U → ∀ P, 0 ≤ P →
      (∀ a ∈ V, Price (-P) (d a)) → LiftsOn f V) :
    LiftsOn f U := by
  apply LiftsOn.glue (fun n : ℕ => fun a => High (-n) (d a)) (fun _ => .high hd _)
  · intro a _
    obtain ⟨p, hp⟩ := exists_price (d a)
    obtain ⟨n, hn⟩ := exists_nat_gt (-p)
    exact ⟨n, hp.high (by linarith)⟩
  · exact fun n => h _ (fun _ e => e.1) n (by positivity) fun _ e => e.2.price

omit [Reps A S]
variable [Zero B] {f : A → D → B} {p : ℝ}

theorem support_vol
    (h : ∀ a ∈ U, ∀ x, f a x ≠ 0 → Price p x) :
    SupportFamilyZ f U volumeZ.set := by
  let m : MeasureZ D := boxZ (Cart.const (-mon (p-1))) (Cart.const (mon (p-1)))
  refine ⟨_, m.compact_set, Set.subset_univ _, fun a ha x _ hn i => ?_⟩
  have e := cube_contains (h a ha x hn)
  exact Set.mem_uIcc_of_le (e.1 i) (e.2 i)

theorem support_grid
    (h : ∀ a ∈ U, ∀ x, CartInt x → f a x ≠ 0 → Price p x) :
    SupportFamilyZ f U gridZ.set :=
  let m : MeasureZ D := gridBoxZ (Cart.const (-mon (p-1))) (Cart.const (mon (p-1)))
  ⟨_, m.compact_set, fun _ hx => hx.1, fun a ha x hx hn =>
    ⟨hx, cube_contains (h a ha x hx hn)⟩⟩

end

theorem lifts_mass {r h : A → K} (hr : LiftsOn r U) (hh : LiftsOn h U) :
    LiftsOn (fun z => mass (r z) (h z)) U := by
  apply lift_by_cost hr
  intro V v P p b
  have i : LiftsOn id (V ×ˢ (volumeZ : MeasureZ K).set) := .id
  have m : Set.MapsTo Prod.fst (V ×ˢ (volumeZ : MeasureZ K).set) U := fun _ g => v g.1
  unfold mass
  apply LiftsOn.integralZ
    ((lifts_tone (hr.comp i.fst m) (hh.comp i.fst m) i.snd).pow 2)
  exact support_vol fun a ha _ n => tone_short p (b a ha) (mt (sq_eq_zero_iff.mpr) n)

theorem climb {f : K → K} (hf : Lifts f) {a b} (ia : IntK a) (ib : IntK b)
    (ab : a ≤ b)
    (d : ∀ x, IntK x → a ≤ x → x+1 ≤ b → f x ≤ f (x+1)) :
    f a ≤ f b := by
  rw [← sub_nonneg, ← gridBoxZ_telescope ia ib ab (hf.mono (Set.subset_univ _))]
  apply integralZ_nonneg
  · exact ((hf.comp (LiftsOn.id.add (.const _)) (fun _ _ => trivial)).sub
      (hf.mono (Set.subset_univ _))).integrableZ
  · intro x hx
    exact sub_nonneg.mpr
      (d x (hx.1 ()) (hx.2.1 ()) (le_sub_iff_add_le.mp (hx.2.2 ())))

theorem mass_peak [ElemTheory] [FourierTheory]
    {h k : K} (hi : IntK h) (hp : 0 ≤ h) (ki : IntK k) :
    mass h.sqrt k ≤ mass h.sqrt h := by
  by_cases kp : k < 0
  · rw [mass_dead _ ki kp]; exact mass_nn ..
  have step (x : K) (i : IntK x) :
      (x+1) * mass h.sqrt (x+1) = h * mass h.sqrt x := by
    rw [← mass_step _ (i.add .one), K.sq_sqrt hp, add_sub_cancel_right]
  have l : Lifts (mass h.sqrt) := lifts_mass (.const _) .id
  rcases le_total k h with le|le
  · refine climb l ki hi le (fun x i a b => ?_)
    apply le_of_mul_le_mul_left _ (show 0 < x+1 by linarith)
    rw [step x i]
    exact mul_le_mul_of_nonneg_right b (mass_nn ..)
  · refine neg_le_neg_iff.mp (climb l.neg hi ki le fun x i a _ => neg_le_neg ?_)
    apply le_of_mul_le_mul_left _ (show 0 < x+1 by linarith)
    rw [step x i]
    exact mul_le_mul_of_nonneg_right (by linarith) (mass_nn ..)

/-! ## Lower bound by Parseval -/

theorem bell_weight : ExactPrice 0 (∫ᶻ x, bell x ^ 2) := by
  let g (x : K) := bell x ^ 2
  have l : Lifts g := (lifts_bell .id).pow _
  have s (x) (n : g x ≠ 0) := bell_short (mt sq_eq_zero_iff.mpr n)
  have pos (a b : K) (h : a ≤ b) : 0 ≤ integralZ (boxZ a b) g :=
    haveI := boxZ_pos_of_le (a := a) (b := b) (fun _ => h)
    integralZ_nonneg (l.mono (Set.subset_univ _)).integrableZ fun _ _ => sq_nonneg _
  have u : 1/4 ≤ integralZ (boxZ 0 1) g := by
    have := boxZ_pos_of_le (a := (0 : K)) (b := 1) (fun _ => zero_le_one)
    calc
      _ = ∫ᶻ _x : K, (1/4 : K) ∂boxZ 0 1 := by
        rw [integralZ_const, boxZ_mass_k, sub_zero, one_smul]
      _ ≤ _ := integralZ_mono (LiftsOn.const _).integrableZ
        (l.mono (Set.subset_univ _)).integrableZ fun x hx => by
          have b : x ∈ Set.Icc (0:K) 1 := (Set.uIcc_of_le (zero_le_one (α := K))) ▸
            (show x ∈ Set.uIcc (0:K) 1 from hx ())
          have e : 1/2 ≤ bell x :=
            le_trans (by nlinarith [b.1, b.2]) (K.add_one_le_exp (bell_ok x))
          unfold g; nlinarith
  let m := mon (-1)
  have large (x : K) (hx : Price 0 x) : -m ≤ x ∧ x ≤ m :=
    abs_le.mp (hx.high (by norm_num : (-1:ℝ) < 0)).abs_lt_mon.le
  have m0 := large 0 .zero
  have add a b c := boxZ_add_k (a := a) (b := b) (c := c)
    (l.mono (Set.subset_univ _))
  have lower : 1/4 ≤ integralZ volumeZ g := by
    rw [volumeZ_eq_boxZ (a := -m) (b := m) l (fun _ => m0.1.trans m0.2),
      ← add _ 0, ← add 0 1 m]
    · exact le_add_of_nonneg_of_le (pos _ _ m0.1)
        (le_add_of_le_of_nonneg u (pos _ _ (large 1 .one).2))
    · intro x n i
      exact Set.mem_uIcc_of_le (large x (s x n)).1 (large x (s x n)).2
  change ExactPrice 0 (integralZ volumeZ g)
  constructor
  · simpa only [mul_zero, add_zero] using price_volumeZ (b := 0) l
      (fun x => by unfold g; zprice [bell_price x]) s
  · have low : Low 0 (1/4 : K) := by zprice []
    exact low.of_abs_le (by rw [abs_of_pos (by positivity : (0:K)<1/4)]
                            exact lower.trans (le_abs_self _))

variable [ElemTheory] [ArcTheory] [FourierTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem tone_band (hP : 0 ≤ P) {r} (hr : Price (-P) r) {h} (hi : IntK h)
    {x} (n : tone r h x ≠ 0) : Price (-(2*P)) h :=
  coeff_band hP hr hi (x := x) fun e => n (by simp [tone, e])

omit [IntegrationTheory] [GenericTheory] in
theorem circle_score (r x : K) :
    (∫ᶻ h, tone r h x ^ 2 ∂gridZ) =
    ∫ᶻ t, bell (x - recoil r t)^2 ∂unitZ := by
  have l := lifts_rotor r x
  have p := circle_per r x
  obtain ⟨_, nn, hr⟩ := price_loss r
  have e := congrArg KC.reₗ (parseval_fourierCoeffZ_kc l p l p
    (gridSupportZ_fourierCoeffZ l p (circle_t nn hr x).hol)).symm
  rw [map_integralZ, map_integralZ] at e
  refine Eq.trans (integralZ_congr ?_) (e.trans (integralZ_congr ?_))
  · intro h hi
    dsimp only
    rw [← coeff_eq, ← cast_tone r (cartInt_k.mp hi)]
    change _ = KC.re _
    kring +merge
  · intro t _
    change KC.re (conj (circle r t x) * circle r t x) = _
    rw [circle_eq]
    let a := kick r t * (x - recoil r t/2)
    kring +merge [KC.normSq_apply (KC.phase a), KC.normSq_phase a]

theorem mass_sum (r : K) : (∫ᶻ h, mass r h ∂gridZ) = ∫ᶻ x, bell x ^ 2 := by
  obtain ⟨P, nn, hr⟩ := price_loss r
  unfold mass
  rw [integralZ_swap]
  · simp only [circle_score]
    rw [integralZ_swap]
    · have b := (lifts_bell .id).integrable_volumeZ ⟨_, fun _ => bell_short⟩
      have i : IntegrableZ (fun x => bell x ^ 2) volumeZ := by
        simp only [sq]; exact b.mul b
      simp only [sub_eq_add_neg, volumeZ_translate _ i, unitZ_const]
    · exact (lifts_bell ((LiftsOn.id.fst).sub
        ((LiftsOn.const _).mul ((LiftsOn.const _).mul (.snd .id)).cos))).pow 2
    · apply SupportFamilyZ.uncurry (.of_compact unitZ.compact_set _ _)
      refine support_vol (p := -P) fun t _ x n => ?_
      have d := bell_short (mt sq_eq_zero_iff.mpr n)
      have c : Price (-P) (recoil r t) := by
        unfold recoil; zprice [hr, Price.cos (τ*t)]
      exact sub_add_cancel x _ ▸ (d.mono (neg_nonpos.mpr nn)).add c
  · exact (lifts_tone (.const _) (.fst .id) (.snd .id)).pow 2
  · exact (support_vol fun _ _ _ n =>
        tone_short nn hr (mt sq_eq_zero_iff.mpr n)).uncurry
      (support_grid fun _ _ _ i n =>
        tone_band nn hr (cartInt_k.mp i) (mt sq_eq_zero_iff.mpr n))

omit [IntegrationTheory] [GenericTheory] in
theorem mass_band (hP : 0 ≤ P) {r} (hr : Price (-P) r) {h} (hi : IntK h)
    (n : mass r h ≠ 0) : Price (-(2*P)) h := by
  by_contra e
  have z x : tone r h x = 0 := not_ne_iff.mp fun hx => e (tone_band hP hr hi hx)
  exact n (by simp [mass, z])

theorem mass_floor (hP : 0 ≤ P) {h : K} (hi : IntK h) (hp : 0 ≤ h)
    (hl : Price (-(2*P)) h) : Low (2*P) (mass h.sqrt h) := by
  rintro ⟨p, a, b⟩
  have hr : Price (-P) h.sqrt := by zprice [hl]
  have peak (k) (ik : CartInt k) : Price p (mass h.sqrt k) :=
    b.of_le (mass_nn ..) (mass_peak hi hp (cartInt_k.mp ik))
  have e := price_gridZ (lifts_mass (.const _) .id) peak
    (fun _ i => mass_band hP hr (cartInt_k.mp i))
  rw [mass_sum, min_eq_left (by linarith)] at e
  have dim : Nat.card (Cart.Index K) = 1 := Nat.card_unique (α := Unit)
  rw [dim, Nat.cast_one, one_mul] at e
  exact bell_weight.low (e.high (by linarith))

theorem size_low (hP : 0 ≤ P) {h : K} (hi : IntK h) (hp : 0 ≤ h)
    (hl : Price (-(2*P)) h) : Low P (size h.sqrt h) := by
  have e := mass_floor hP hi hp hl
  rw [← size_sq] at e
  zprice [e]

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem rPrice (h : K) : ∃ P, 0 ≤ P ∧ Price (-(2*P)) h :=
  let ⟨p, a, b⟩ := price_loss h
  ⟨p, a, b.mono (by linarith)⟩

theorem size_pos {h : K} (hi : IntK h) (hp : 0 ≤ h) : 0 < size h.sqrt h :=
  let ⟨_, a, b⟩ := rPrice h
  (K.sqrt_nonneg _).lt_of_ne' (size_low a hi hp b).ne_zero

theorem sizeLaw : SizeLaw where
  positive := size_pos
  inverse hi hp p hP hl :=
    (size_low (P := p/2) (by positivity) hi hp
      (by rw [mul_div_cancel₀ _ (by norm_num)]; exact hl)).inv
  lifts := (lifts_mass (LiftsOn.id.sqrt) .id).sqrt.inv
    (fun _ hx => (size_pos hx.1 hx.2).ne')

/-! ## The radial ODE

At level h, propagate *from* the central radius √h to any positive
radius. The exponential only needs to be taken on the negative side.
Thus the proportionality factor at other radii may be zero, but it
cannot be negative.
-/

section
omit [GenericTheory] [ArcTheory] [FourierTheory]

def loadAt (h r : K) := r*r * 2⁻¹ - h * r.log

omit [IntegrationTheory] [ElemTheory] in
theorem load_lifts {h : K} {U : Set K} (hU : h ≠ 0 → ∀ r ∈ U, r ≠ 0) :
    LiftsOn (loadAt h) U := by
  by_cases z : h = 0
  · subst h; unfold loadAt; simp only [ zero_mul, sub_zero]
    exact (LiftsOn.id.mul .id).mul (.const _)
  · exact ((LiftsOn.id.mul .id).mul (.const _)).sub
      ((LiftsOn.const _).mul (LiftsOn.id.log (hU z)))

omit [IntegrationTheory] in
theorem load_drift (h : K) {x} (hx : x ≠ 0) :
    HasDifZ (loadAt h) x 1 (x-h/x) :=
  ((((HasDifZ.id (x := x) (v := 1)).mul .id).mul (.const 2⁻¹)).sub
    ((HasDifZ.const h).mul (HasDifZ.id.log hx))).congr_value (by kring +merge)

omit [IntegrationTheory] [ElemTheory] in
theorem load_lifts_run {h r : K} (hp : 0 ≤ h) (hr : 0 < r) :
    LiftsOn (loadAt h) (Set.uIcc h.sqrt r) := by
  refine load_lifts fun n x hx => ?_
  exact ((lt_min (K.sqrt_pos.mpr (hp.lt_of_ne' n)) hr).trans_le hx.1).ne'

theorem load_runs {h r : K} (hp : 0 ≤ h) (hr : 0 < r) {x}
    (hx : x ∈ Set.uIcc h.sqrt r) : ExpOK (loadAt h x - loadAt h r) := by
  apply ExpOK.zero.of_le
  have l := load_lifts_run hp hr
  have nn := K.sqrt_nonneg h
  have sq := K.sq_sqrt hp
  by_cases e : x = r
  · rw [e, sub_self]
  rcases Set.mem_uIcc.mp hx with a|b
  · rw [Set.uIcc_of_le (a.1.trans a.2)] at l
    obtain ⟨y, hy, d⟩ := mean_valueZ (a.2.lt_of_ne e)
      (l.mono (Set.Icc_subset_Icc_left a.1)) (f' := fun y => y-h/y)
      (fun y hy => load_drift h (((nn.trans a.1).trans_lt hy.1).ne'))
    have sy := a.1.trans hy.1.le
    have yy := (nn.trans a.1).trans_lt hy.1
    rw [sub_nonpos, ← sub_nonneg, d]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ yy).mpr (by nlinarith)))
      (sub_nonneg.mpr a.2)
  · rw [Set.uIcc_of_ge (b.1.trans b.2)] at l
    obtain ⟨y, hy, d⟩ := mean_valueZ (b.1.lt_of_ne' e)
      (l.mono (Set.Icc_subset_Icc_right b.2)) (f' := fun y => y-h/y)
      (fun y hy => load_drift h (hr.trans hy.1).ne')
    have sy := hy.2.le.trans b.2
    have yy := hr.trans hy.1
    rw [d]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_div_iff₀ yy).mpr (by nlinarith))) (sub_nonneg.mpr b.1)

end

omit [ArcTheory] in
theorem tone_runs {h r : K} (hi : IntK h) (hp : 0 ≤ h) (hr : 0 < r) :
    ∃ c, 0 ≤ c ∧ ∀ x, tone r h x = c * tone h.sqrt h x := by
  refine ⟨_, K.exp_nonneg (load_runs hp hr Set.left_mem_uIcc), fun x => ?_⟩
  have l := ((load_lifts_run hp hr).sub (.const (loadAt h r))).exp
    (fun _ => load_runs hp hr)
  have d := l.mul (lifts_tone .id (.const h) (.const x))
  have e := eq_of_hasDifZ_zero d (by
    intro v hv
    have nv := ((le_min (K.sqrt_nonneg h) hr.le).trans_lt hv.1).ne'
    have a := ((load_drift h nv).sub (.const (loadAt h r))).exp
      (load_runs hp hr ⟨hv.1.le, hv.2.le⟩)
    exact (a.mul (stretch_drift v hi (fun _ => nv) x)).congr_value (by kring +merge))
  simpa only [sub_self, K.exp_zero, one_mul] using e

/-! ## Normalization and Hermite laws -/

variable {h : K}

theorem center (hi : IntK h) (hp : 0 ≤ h) (x : K) :
    tone h.sqrt h x = size h.sqrt h * H h x := by
  rw [H, ite_eq_right hp.not_gt, mul_div_cancel₀ _ (size_pos hi hp).ne']
  rfl

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem H_center (hp : 0 ≤ h) :
    H h = (fun x => (size h.sqrt h)⁻¹ * tone h.sqrt h x) := by
  funext x
  rw [H, ite_eq_right hp.not_gt, div_eq_inv_mul]; rfl

theorem H_unit (hi : IntK h) (hp : 0 ≤ h) :
    (∫ᶻ x, H h x ^ 2) = 1 := by
  rw [H_center hp]
  simp only [mul_pow, integralZ_const_mul]
  rw [← mass, ← size_sq]
  kring +merge [(size_pos hi hp).ne']

theorem tone_all (hi : IntK h) {r} (hr : 0 ≤ r) (x : K) :
    tone r h x = size r h * H h x := by
  rcases lt_or_ge h 0 with n|p
  · rw [tone_dead _ hi n, H, ite_eq_left n, mul_zero]
  rcases hr.eq_or_lt with e|pos
  · subst r
    by_cases n : h = 0
    · subst h; simpa using center hi p x
    have t (y) : tone 0 h y = 0 := by kring +merge [show h ≠ 0 from n, tone_thrust 0 hi y]
    have z : size 0 h = 0 := sq_eq_zero_iff.mp (by rw [size_sq]; simp [mass, t])
    rw [t, z, zero_mul]
  obtain ⟨c, nn, g⟩ := tone_runs hi p pos
  have m : mass r h = (c * size h.sqrt h)^2 := by
    rw [mass]; simp only [g, mul_pow, integralZ_const_mul, size_sq]; rfl
  have s : size r h = c * size h.sqrt h := by
    change (mass r h).sqrt = _
    rw [m, K.sqrt_sq (mul_nonneg nn (size_pos hi p).le)]
  rw [g, center hi p, s, mul_assoc]

omit [ArcTheory] in
theorem size_step {r} (hr : 0 ≤ r) (hi : IntK h) (hp : 0 ≤ h) :
    r * size r (h-1) = h.sqrt * size r h := by
  have e := congrArg K.sqrt (mass_step r hi)
  rw [K.sqrt_mul (sq_nonneg _), K.sqrt_mul hp, K.sqrt_sq hr] at e
  exact e

theorem H_dx (hi : IntK h) (hp : 0 ≤ h) (x : K) :
    HasDifZ (H h) x 1 (K.sqrt (2*h)*H (h-1) x - x*H h x) := by
  let r := h.sqrt
  have p : 0 ≤ r := K.sqrt_nonneg _
  nth_rw 1 [H_center hp]
  apply ((HasDifZ.const (size r h)⁻¹).mul (tone_dx r h x)).congr_value
  rw [show r = h.sqrt by rfl, tone_all hi p, tone_all (hi.sub .one) p,
      K.sqrt_mul (by norm_num : (0:K) ≤ 2)]
  kring +merge [size_step p hi hp, (size_pos hi hp).ne']

theorem H_sum (hi : IntK h) (hp : 0 ≤ h) (x : K) :
    K.sqrt (2*(h+1))*H (h+1) x = 2*x*H h x - K.sqrt (2*h)*H (h-1) x := by
  let r := (h+1).sqrt
  have n : 0 < h+1 := by positivity
  have p : 0 ≤ r := K.sqrt_nonneg _
  have i := hi.add IntK.one
  have e := tone_ladder r i x
  rw [add_sub_cancel_right, tone_all i p, tone_all hi p, tone_all (hi.sub .one) p] at e
  have d := size_step p i n.le
  rw [add_sub_cancel_right] at d
  simp only [K.sqrt_mul (by norm_num : (0:K) ≤ 2)]
  kring +merge [size_step p hi hp, rt_sq, K.sq_sqrt n.le, d, e,
    n.ne', (size_pos i n.le).ne']

theorem H_up (hi : IntK h) (hp : 0 ≤ h) (x : K) :
    HasDifZ (H h) x 1 (x*H h x - K.sqrt (2*(h+1))*H (h+1) x) :=
  (H_dx hi hp x).congr_value (by kring +merge [H_sum hi hp x])

theorem H_eigen (hi : IntK h) (hp : 0 ≤ h) (x : K) :
    HasDifZ (fun y => difZ (H h) y 1) x 1 ((x^2 - (2*h+1))*H h x) := by
  simp only [(H_up hi hp _).difZ]
  have d := H_dx (hi.add .one) (by positivity) x
  rw [add_sub_cancel_right] at d
  have w := (HasDifZ.id.mul (H_up hi hp x)).sub
    ((HasDifZ.const (K.sqrt (2*(h+1)))).mul d)
  exact w.congr_value (by kring +merge [K.sq_sqrt (by positivity : 0 ≤ 2*(h+1))])

section
omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]

theorem H_flip (hi : IntK h) (hp : 0 ≤ h) (x : K) :
    H h (-x) = K.cos (K.pi*h)*H h x := by
  rw [H_center hp]
  dsimp only
  rw [tone_flip _ hi]
  kring

theorem H_ground (x : K) : H 0 x = (size 0 0)⁻¹ * bell x := by
  rw [H_center le_rfl]
  simp only [K.sqrt_zero, tone_ground]

end

theorem H_bright : 0 < H 0 0 ∧ ExactPrice 0 (H 0 0) := by
  rw [H_ground, bell_zero, mul_one]
  have p := size_pos IntK.zero le_rfl
  rw [K.sqrt_zero] at p
  have e : ExactPrice 0 (size 0 0 ^ 2) := by
    rw [size_sq, mass]
    simpa only [tone_ground] using bell_weight
  exact ⟨inv_pos.mpr p, by zprice [e]⟩

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem H_dead (n : h < 0) : H h = fun _ => 0 :=
  funext fun _ => ite_eq_left n

theorem lifts_H {k x : A → K}
    (hk : LiftsOn k U) (hx : LiftsOn x U) (hi : ∀ z ∈ U, IntK (k z)) :
    LiftsOn (fun z => H (k z) (x z)) U := by
  have a := hk.max (.const 0)
  have i := sizeLaw.lifts.comp a (fun z hz => by
    refine ⟨?_, le_max_right _ _⟩
    rcases le_total 0 (k z) with p|p
    · rw [max_eq_left p]; exact hi z hz
    · rw [max_eq_right p]; exact IntK.zero)
  refine (i.mul (lifts_tone hk.sqrt hk hx)).congr fun z hz => ?_
  dsimp only
  rcases lt_or_ge (k z) 0 with n|p
  · rw [tone_dead _ (hi z hz) n, mul_zero, H_dead n]
  · rw [H_center p, max_eq_left p]

omit [FourierTheory] in
theorem H_width (hP : 0 ≤ P) (hl : Price (-(2*P)) h) : PhaseBand P P (H h) := by
  rcases lt_or_ge h 0 with n|p
  · rw [H_dead n]
    exact ⟨.const _, fun _ n => (n rfl).elim, fun _ => .const _⟩
  rw [H_center p]
  have r : Price (-P) h.sqrt := by zprice [hl]
  have u := (UniformZ.const (size h.sqrt h)⁻¹).mul' (tone_x hP r h)
  exact ⟨u.lifts, fun x n => tone_short hP r (right_ne_zero_of_mul n), u.hol⟩

theorem H_price (hP : 0 ≤ P) (hi : IntK h) (hl : Price (-(2*P)) h) :
    Price (-P) (H h) := by
  rcases lt_or_ge h 0 with n|p
  · rw [H_dead n]; exact fun _ => .zero
  rw [H_center p]
  intro x
  simpa only [add_zero] using (size_low hP hi p hl).inv.mul (tone_price h.sqrt h x)

/-! ## Completeness -/

omit [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem circle_polar (a b : K) :
    ∃ r, 0 ≤ r ∧ ∃ t, recoil r t = a ∧ kick r t = b := by
  let p := K.sqrt (a^2 + b^2)
  have pn : 0 ≤ p := K.sqrt_nonneg _
  have ps : p^2 = a^2 + b^2 := K.sq_sqrt (by positivity)
  obtain ⟨s, _, e⟩ := intermediate_valueZ (a := K.pi) (b := 0) (y := a)
    ((LiftsOn.const p).mul LiftsOn.id.cos) (by
      simp only [K.cos_pi, K.cos_zero, mul_one]
      apply Set.mem_uIcc_of_le <;> nlinarith)
  have sq : (p * s.sin)^2 = b^2 := by kring +merge [ps, e, K.sin_sq_add_cos_sq s]
  obtain ⟨t, ta, tb⟩ : ∃ t : K, p * t.cos = a ∧ p * t.sin = b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with y|y
    · exact ⟨_, e, y⟩
    · exact ⟨-s, by rw [K.cos_neg, e], by rw [K.sin_neg, mul_neg, y, neg_neg]⟩
  refine ⟨p/rt, div_nonneg pn (K.sqrt_nonneg _), t/τ, ?_⟩
  rw [recoil, kick, show rt*(p/rt) = p by kring +merge [rt_sq],
    show τ * (t/τ) = t by kring +merge [K.pi_pos.ne']]
  exact ⟨ta, tb⟩

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem int_mul {α : Type} (μ : MeasureZ α) (c : KC) (f : α → KC) :
    (∫ᶻ x, c * f x ∂μ) = c * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mul K KC c)).symm

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem int_mul_right {α : Type} (μ : MeasureZ α) (f : α → KC) (c : KC) :
    (∫ᶻ x, f x * c ∂μ) = integralZ μ f * c := by
  simpa only [mul_comm c] using int_mul μ c f

variable {f : K → KC}

theorem sweep_coef (hf : Lifts f) {r} (hr : 0 ≤ r) (i : IntK h) :
    fourierCoeffZ (fun t => ∫ᶻ x, circle r t x * f x) h =
      size r h • ∫ᶻ x, H h x • f x := by
  obtain ⟨P, p, loss⟩ := price_loss r
  rw [fourierCoeffZ_apply, ← integralZ_smul]
  simp only [smul_eq_mul, ← int_mul, ← mul_assoc]
  rw [integralZ_swap]
  · simp only [int_mul_right]
    apply integralZ_congr
    intro x _
    have eq := fourierCoeffZ_apply (rotor r x) h
    simp only [rotor, smul_eq_mul] at eq
    dsimp only
    rw [← eq]
    change fourierCoeffZ (rotor r x) h * f x = _
    rw [← coeff_eq, ← cast_tone r i, tone_all i hr]
    kring +merge
  · simp only [waveZ, pairZ_k]
    exact ((((LiftsOn.const _).mul (.fst .id)).wave).mul
      (lifts_circle (.const _) (.fst .id) (.snd .id))).mul
        (hf.comp (.snd .id) (fun _ _ => trivial))
  · apply SupportFamilyZ.uncurry_of_compact _ unitZ.compact_set
    exact support_vol fun _ _ _ n => circle_short p loss
      (right_ne_zero_of_mul (left_ne_zero_of_mul n))

theorem via_circle (hf : Lifts f)
    (d : ∀ h : K, IntK h → (∫ᶻ x, H h x • f x) = 0)
    {r : K} (hr : 0 ≤ r) :
    (fun t => ∫ᶻ x, circle r t x * f x) = fun _ => 0 := by
  obtain ⟨P, p, loss⟩ := price_loss r
  apply fourierCoeffZ_inj _ _ (.const _) (fun _ _ _ => rfl)
  · intro h i
    rw [fourierCoeffZ_zero, sweep_coef hf hr (cartInt_k.mp i), d h (cartInt_k.mp i), smul_zero]
  · apply LiftsOn.integralZ
    · exact (lifts_circle (.const _) (.fst .id) (.snd .id)).mul
        (hf.comp (.snd .id) (fun _ _ => trivial))
    · exact support_vol fun _ _ _ n => circle_short p loss (left_ne_zero_of_mul n)
  · intro t y i
    exact integralZ_congr fun x _ =>
      congrArg (· * f x) (circle_per r x t y i)

omit [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory] [FourierTheory] in
theorem sweep_fft {a b r t} (ta : recoil r t = a) (tb : kick r t = -b) :
    fourierZ (fun x => bell (x-a) • f x) b =
      fourierScale K • (KC.phase (-(b*a/2)) * (∫ᶻ x, circle r t x * f x)) := by
  rw [fourierZ_apply]
  congr 1
  rw [← int_mul]
  apply integralZ_congr; intro x _
  dsimp only
  rw [circle_eq, ta, tb, pairZ_k,
    show -(b*x) = -(b*a/2)+(-b)*(x-a/2) by kring, KC.phase_add]
  kring +merge

/-- Coherent states give Hermite uniqueness even with no support
bound on the unknown, as long as it is liftable. -/
theorem H_complete (hf : Lifts f)
    (d : ∀ h : K, IntK h → (∫ᶻ x, H h x • f x) = 0) : f = 0 := by
  funext a
  let g (x : K) := bell (x-a) • f x
  have z : g = (fun _ => 0) := by
    apply fourierZ_inj ((lifts_bell (.sub .id (.const a))).smul hf)
      _ (.const _) ⟨0, fun _ n => (n rfl).elim⟩
    · funext b
      obtain ⟨r, hr, t, ta, tb⟩ := circle_polar a (-b)
      have e := congrFun (via_circle hf d hr) t
      rw [fourierZ_zero, sweep_fft ta tb, e, mul_zero, smul_zero]
    · obtain ⟨p, P, h⟩ := price_loss a
      refine ⟨-p, fun x n => ?_⟩
      have ne : bell (x-a) ≠ 0 := fun e => n (by simp [e])
      exact sub_add_cancel x a ▸ ((bell_short ne).mono (neg_nonpos.mpr P)).add h
  simpa [g] using congrFun z a

/-! ## Radial cutoff

Pairing with a phase-band input can detect the circle only if both
its center and momentum fit the band (use Fourier holomorphy
equivalence on the bell-weighted input). Therefore level cutoff.
-/

omit [IntegrationTheory] [GenericTheory] [ArcTheory] in
theorem sweep_cut (hp : 0 ≤ P) (hf : PhaseBand P P f) {r t}
    (ne : (∫ᶻ x, circle r t x * f x) ≠ 0) :
    Price (-P) (recoil r t) ∧ Price (-P) (kick r t) := by
  constructor
  · by_contra bad
    refine ne ((integralZ_congr ?_).trans (integralZ_zero _))
    intro x _
    dsimp only
    rw [circle_eq]
    by_cases z : bell (x - recoil r t) = 0
    · rw [z, zero_smul, zero_mul]
    by_cases y : f x = 0
    · rw [y, mul_zero]
    exact (bad (sub_sub_cancel x (recoil r t) ▸
      (hf.support x y).sub ((bell_short z).mono (neg_nonpos.mpr hp)))).elim
  · let a := recoil r t
    have g : PhaseBand P P (fun x => bell (x-a) • f x) :=
      ⟨(lifts_bell (.sub .id (.const _))).smul hf.lifts,
        fun x n => hf.support x (fun z => n (by simp [z])),
        fun x f' arc m =>
          (((Step.of_maps arc m).mono hp).sub (.const _)).arc_bell.smul (hf.hol x arc m)⟩
    have b := sweep_fft (f := f) (a := a) rfl (neg_neg (kick r t)).symm
    rw [← price_neg_iff]
    apply g.fourierZ.support
    rw [b]
    exact smul_ne_zero (fourierScale_pos _).ne' (mul_ne_zero (KC.phase_ne_zero _) ne)

theorem H_cut (hp : 0 ≤ P) (hf : PhaseBand P P f) (i : IntK h)
    (n : (∫ᶻ x, H h x • f x) ≠ 0) : Price (-(2*P)) h := by
  rcases lt_or_ge h 0 with dead|p
  · exact (n (by simp [H_dead dead])).elim
  obtain ⟨t, ne⟩ : ∃ t, (∫ᶻ x, circle h.sqrt t x * f x) ≠ 0 := by
    by_contra! z
    have e := sweep_coef hf.lifts (K.sqrt_nonneg h) i
    rw [funext z, fourierCoeffZ_zero] at e
    exact smul_ne_zero (size_pos i p).ne' n e.symm
  obtain ⟨a, b⟩ := sweep_cut hp hf ne
  have e : recoil h.sqrt t ^ 2 + kick h.sqrt t ^ 2 = 2*h := by
    unfold recoil kick
    kring +merge [rt_sq, K.sq_sqrt p, K.sin_sq_add_cos_sq (τ*t)]
  zprice [a, b, e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit
