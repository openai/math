module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ThroughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band.SecondTailKeys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Real plots of panel residuals

Compute through a given tick. Equation normalization, and all
cancellation estimates, can now be done on real pencils: for each
fixed angular sample we have a smooth plotted pencil whose Taylor
coefficients encode the corresponding real trigonometric sums for
the panel slots. This bridge passes to the polynomial residuals;
we then use finite Fourier extraction.

Here we work with the panel itself, unlike `UnitThrough` (a
similar bridge using sheets). And we allow **independent**
plotted lanes even for different formal angular derivatives:
we can test one frequency coefficient at a time, without budgeting
to take angular derivatives. This leads to a compact sampling
calculus. `Sample.diff` moves a Sample identity through a spacetime
derivative; `Fits.slot` assembles these into the full pencil.

Results to use with `WaveTest`:
* `Fits.mean_wave`: if all lower ticks of the wave residual
  vanish, the normalized mean coefficient is read by averaging
  the **divided** wave. Indeed on each angular sample we can
  multiply the full wave by the inverse weight, paying only the
  base value of that weight. Here and below we take as many
  samples as needed for discrete Fourier extraction; no integral.
* `Fits.fast_wave`: for a nonzero harmonic, we read the
  **undivided** wave and need only test it up to changes
  independent of the angle.
* `Fits.optic`: eikonal residual by the same quadrature.

The last part has some helpers for provisioning samples:
`sample_cold` checks by ordinary ticks and odd parity;
`sample_packets` is realization by finite sums. We also check
that a hot amplitude so realized averages to zero (not merely
its tick coefficients).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Focus.Band

open ER Rows Set Filter Topology
open scoped Accelerate FastAdditive

open Veil
local notation "𝔓" => ℝ × ℝ

abbrev Lane (E : Type) := (𝔓) → Pt → E

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def tc (t : Tick) (f : Lane E) (x : Pt) := plotCoeff t (fun p => f p x)

/-- Coding on a single lane at a single angle. `M` decides how much
of each tone is to be read out at that angle. -/
structure Sample (z : Tick) (x : Pt) (M : Tone → E →L[ℝ] F)
    (a : Tone → Pt → E) (f : Lane F) : Prop where
  smooth : CAt ⊤ (Function.uncurry f) (0, x)
  source (i : Tone) (_ : i.tick ≤ z) : CAt ⊤ (a i) x
  eq (t : Tick) (_ : t ≤ z) :
    tc t f =ᶠ[𝓝 x] fun y => ∑ i ∈ t.tones, M i (a i y)

variable {z : Tick} {x : Pt}

lemma at_p {f : Lane E} (h : CAt ⊤ (Function.uncurry f) (0, x)) :
    CAt ⊤ (fun p => f p x) 0 :=
  h.left

variable {M : Tone → E →L[ℝ] F} {a : Tone → Pt → E} {f : Lane F} in
lemma Sample.diff (h : Sample z x M a f) (j : Fin 4) :
    Sample z x M (fun i => pd j (a i)) (fun p => pd j (f p)) where
  smooth := h.smooth.pd_snd j le_top
  source i hi := (h.source i hi).pd j le_top
  eq t ht := by
    have near : ∀ᶠ y in 𝓝 x, ∀ i ∈ t.tones, CAt 1 (a i) y :=
      (eventually_all_finset t.tones).mpr fun i hi =>
        ((h.source i ((Tick.mem_tones.mp hi).le.trans ht)).lower le_top).ev_nat
    have top : CAt ⊤ (fun y => f y.2 y.1) (x, 0) :=
      h.smooth.chain (x := (x, 0)) (contDiffAt_snd.prodMk contDiffAt_fst)
    refine (plotCoeff_pd_germ t j (g := fun x p => f p x) top).trans
      ((pd_congr_ev j (h.eq t ht)).trans ?_)
    exact near.mono fun _ hy => (pd_sum j (fun i hi => ((hy i hi).clm (M i)).diff1)).trans
      (Finset.sum_congr rfl fun i hi => pd_clm j _ (hy i hi).diff1)

lemma Sample.add {M : Tone → E →L[ℝ] F} {a b : Tone → Pt → E} {f g : Lane F}
    (ha : Sample z x M a f) (hb : Sample z x M b g) :
    Sample z x M (a+b) (f+g) where
  smooth := ha.smooth.add hb.smooth
  source i hi := (ha.source i hi).add (hb.source i hi)
  eq t ht := by
    have near {u : Lane F} (h : CAt ⊤ (Function.uncurry u) (0, x)) :
        ∀ᶠ y in 𝓝 x, CAt t.word.length (fun p => u p y) 0 :=
      ((continuousAt_const.prodMk_nhds continuousAt_id).eventually
        (h.lower (l := t.word.length) le_top).ev_nat).mono fun _ h => h.left
    filter_upwards [ha.eq t ht, hb.eq t ht, near ha.smooth, near hb.smooth] with y ea eb cf cg
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, ← ea, ← eb]
    simp only [tc, plotCoeff, Pi.add_apply]
    rw [pds_add _ cf cg, smul_add]

def cold (i : Tone) : E →L[ℝ] E :=
  if i.k = 0 then .id ℝ E else 0

def realPart : Ten ℂ →L[ℝ] Ten ℝ := .piMap fun _ => Complex.reCLM

/-- Scalar angular multiplier. -/
def punch (n : ℕ) (θ : ℝ) (r : ℤ) : ℂ →L[ℝ] ℝ :=
  if r = 0 then 0 else Complex.reCLM.comp
    (Complex.exp (Complex.I * r * θ) • (Complex.I * r)^n • .id ℝ ℂ)

/-- Angle projection on nonzero harmonics; optionally after
`n` formal angular derivatives. -/
def hot (n : ℕ) (θ : ℝ) (i : Tone) : Ten ℂ →L[ℝ] Ten ℝ :=
  .piMap fun _ => punch n θ i.k

lemma hot_apply (n : ℕ) (θ : ℝ) (i : Tone) (v : Ten ℂ) (l : IdS) :
    hot n θ i v l =
      if i.k = 0 then 0 else
        (i.cis θ * ((Complex.I * i.k)^n * v l)).re := by
  change punch n θ i.k (v l) = _
  unfold punch
  split <;> rfl

/-- The real plots; each amp lane is indexed by an angular
derivative order and the sampling angle. -/
structure Plot where
  metric : Lane (Ten ℝ)
  phase : Lane ℝ
  ink : Lane (Ports ℝ)
  amp : ℕ → ℝ → Lane (Ten ℝ)

def period (p : 𝔓) : ℝ := p.1 ^ 4

/-- Through tick z, at point x, B samples P.
Carries full `Actual` for convenience (`star_harm`); its smoothness
condition already holds sample-by-sample. -/
structure Fits (z : Tick) (x : Pt) (P : Panel) (B : Plot) : Prop
    extends P.Actual x z where
  metric : Sample z x cold P.g B.metric
  phase : Sample z x cold P.φ B.phase
  ink : Sample z x cold P.d B.ink
  amp (n : ℕ) (θ : ℝ) : Sample z x (hot n θ) P.a (B.amp n θ)

def Plot.pen (B : Plot) (θ : ℝ) : Lane (Pencil ℝ) := fun p y =>
  fun
  | .p => period p
  | .port i => B.ink p y i
  | .G i => B.metric p y i
  | .G1 s i => grad4 (B.metric p) y s i
  | .G2 s t i => hes4 (B.metric p) y s t i
  | .q s => grad4 (B.phase p) y s
  | .q1 s t => hes4 (B.phase p) y s t
  | .A i => B.amp 0 θ p y i
  | .A1 s i => grad4 (B.amp 0 θ p) y s i
  | .A2 s t i => hes4 (B.amp 0 θ p) y s t i
  | .dot i => B.amp 1 θ p y i
  | .dot1 s i => grad4 (B.amp 1 θ p) y s i
  | .ddot i => B.amp 2 θ p y i

/-- Clearing weight for the wave pencil. -/
def weight (P : Pencil ℝ) :=
  Raw.det P.G * P.regular.den

def Plot.wave (B : Plot) (θ : ℝ) : Lane (Ten ℝ) :=
  fun p x => (B.pen θ p x).wave

def Plot.divided (B : Plot) (θ : ℝ) : Lane (Ten ℝ) :=
  fun p x => (weight (B.pen θ p x))⁻¹ • B.wave θ p x

def Plot.eik (B : Plot) : Lane ℝ :=
  fun p x => (B.pen 0 p x).eik

namespace Fits
variable {P : Panel} {B : Plot} (h : Fits z x P B)
include h

private lemma star_harm {t : Tick} (ht : t ≤ z) (θ : ℝ) (s : Slot) :
    star (harmonic t θ (P.pen x s)) = harmonic t θ (P.pen x s) := by
  rw [← harmonic_dagger]
  apply harmonic_congr
  intro i hi
  change star (P.jet x i.opp s) = P.jet x i s
  rw [h.toActual.jet_opp (hi.le.trans ht), Pi.star_apply, star_star]

private lemma sampled (s : Slot) (M : ℝ → Tone → E →L[ℝ] F)
    {a : Tone → Pt → E} {f : ℝ → Lane F}
    (hf : ∀ θ, Sample z x (M θ) a (f θ)) (L : F →L[ℝ] ℝ)
    (he : ∀ θ i, L (M θ i (a i x)) = (i.cis θ * P.jet x i s).re) :
    Through z (P.pen x s) (fun θ p => L (f θ p x)) where
  reg θ := (at_p (hf θ).smooth).clm L
  eq t ht θ := by
    rw [plotCoeff_clm _ _ (at_p (hf θ).smooth)]
    change Complex.ofReal (L (tc t (f θ) x)) = _
    rw [← Complex.conj_eq_iff_re.mp (h.star_harm ht θ s)]
    rw [((hf θ).eq t ht).self_of_nhds, map_sum]
    unfold harmonic
    rw [Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => he ..)

private lemma slow (s : Slot) {a : Tone → Pt → E} {f : Lane E}
    (hf : Sample z x cold a f) (L : E →L[ℝ] ℝ)
    (he : ∀ i, L (a i x) = P.mean x i s)
    (hz : ∀ i, Panel.hot (P.a i) i.k x s = 0) :
    Through z (P.pen x s) (fun _ p => L (f p x)) := by
  refine h.sampled s _ (f := fun _ => f) (fun _ => hf) L ?_
  intro θ i
  by_cases hi : i.k = 0
  · rw [P.jet_mean x hi, cold, ite_eq_left hi]
    simp [Tone.cis, hi, he]
  · rw [P.jet_hot x hi, cold, ite_eq_right hi, hz]
    simp

private lemma fast (s : Slot) {a : Tone → Pt → Ten ℂ} {f : ℝ → Lane (Ten ℝ)}
    (n : ℕ) (hf : ∀ θ, Sample z x (hot n θ) a (f θ)) (l : IdS)
    (he : ∀ i, (Complex.I * i.k * ·)^[n] (a i x l) = Panel.hot (P.a i) i.k x s)
    (hz : ∀ i, P.mean x i s = 0) :
    Through z (P.pen x s) (fun θ p => f θ p x l) := by
  refine h.sampled s _ hf (.proj l) ?_
  intro θ i
  change hot n θ i (a i x) l = _
  rw [hot_apply]
  split
  · rw [P.jet_mean x ‹_›, Function.comp_apply, hz]
    simp
  · rw [P.jet_hot x ‹_›, ← he, mul_left_iterate]

lemma slot (s : Slot) :
    Through z (P.pen x s) (fun θ p => B.pen θ p x s) := by
  cases s
  case p =>
    apply Through.period.congr_row
    intro i _
    change (if i = ⟨2, 2, false⟩ then 1 else 0) = P.jet x i .p
    by_cases hi : i.k = 0
    · rw [P.jet_mean x hi, Function.comp_apply]
      change _ = Complex.ofRealHom (Panel.p i)
      unfold Panel.p
      split <;> simp
    · rw [P.jet_hot x hi, ite_eq_right (by rintro rfl; exact hi rfl)]
      rfl
  case' port l => refine h.slow _ h.ink (.proj l) ?_ ?_
  case' G l => refine h.slow _ h.metric (.proj l) ?_ ?_
  case' G1 s l => refine h.slow _ (h.metric.diff s) (.proj l) ?_ ?_
  case' G2 s t l => refine h.slow _ ((h.metric.diff t).diff s) (.proj l) ?_ ?_
  case' q s => refine h.slow _ (h.phase.diff s) (.id ℝ ℝ) ?_ ?_
  case' q1 s t => refine h.slow _ ((h.phase.diff t).diff s) (.id ℝ ℝ) ?_ ?_
  case' A l => refine h.fast _ 0 (h.amp _) l ?_ ?_
  case' A1 s l => refine h.fast _ 0 (fun θ => (h.amp _ θ).diff s) l ?_ ?_
  case' A2 s t l => refine h.fast _ 0 (fun θ => ((h.amp _ θ).diff t).diff s) l ?_ ?_
  case' dot l => refine h.fast _ 1 (h.amp _) l ?_ ?_
  case' dot1 s l => refine h.fast _ 1 (fun θ => (h.amp _ θ).diff s) l ?_ ?_
  case' ddot l => refine h.fast _ 2 (h.amp _) l ?_ ?_
  all_goals intro; rfl

private def read (θ : ℝ) (p : 𝔓) : (ℝ → 𝔓 → ℝ) →+* ℝ :=
  (Pi.evalRingHom (fun _ => ℝ) p).comp (Pi.evalRingHom (fun _ => (𝔓) → ℝ) θ)

lemma wave (l : IdS) :
    Through z ((P.pen x).wave l) (fun θ p => B.wave θ p x l) := by
  let R : Pencil (ℝ → 𝔓 → ℝ) := fun i θ p => B.pen θ p x i
  have he : R.wave l = fun θ p => B.wave θ p x l :=
    funext fun θ => funext fun p => R.map_wave (read θ p) l
  rw [← he]
  exact Pencil.wave.polyrel (Through.poly z) (fun _ => P.pen x) R h.slot l

lemma eik :
    Through z (P.pen x).eik (fun _ p => B.eik p x) := by
  let R : Pencil (ℝ → 𝔓 → ℝ) := fun i θ p => B.pen θ p x i
  have he : R.eik = fun _ p => B.eik p x :=
    funext fun θ => funext fun p => R.map_eik (read θ p)
  rw [← he]
  exact Pencil.eik.polyrel (Through.poly z) (fun _ => P.pen x) R h.slot

lemma wave_reg (θ : ℝ) : CAt ⊤ (fun p => B.wave θ p x) 0 :=
  CAt.pi_iff.mpr fun l => (h.wave l).reg θ

lemma wave_harm (t : Tick) (ht : t ≤ z) (θ : ℝ) (l : IdS) :
    harmonic t θ ((P.pen x).wave l) = (tc t (B.wave θ) x l : ℂ) := by
  rw [← (h.wave l).eq t ht θ]
  exact congrArg _ (plotCoeff_clm _ (.proj l) (h.wave_reg θ))

lemma wave_zero (t : Tick) (ht : t ≤ z)
    (hl : ∀ i : Tone, i.tick = t → P.wave i x = 0) (θ : ℝ) :
    tc t (B.wave θ) x = 0 := by
  ext l
  rw [← Complex.ofReal_inj, ← h.wave_harm t ht θ, Pi.zero_apply, Complex.ofReal_zero]
  apply Finset.sum_eq_zero
  intro i hi
  exact smul_eq_zero_of_right _ (congrFun (hl i (Tick.mem_tones.mp hi)) l)

end Fits

/-! ### A simple Fourier quadrature -/

def samples (z : Tick) := 2*z.n+1

def angle (z : Tick) (j : ℕ) : ℝ := 2 * Real.pi * j / samples z

/-- Average at tick resolution: enough angles to extract
any harmonic at this tick. -/
def avg (z : Tick) (f : ℝ → E) : E :=
  (samples z : ℝ)⁻¹ • ∑ j ∈ Finset.range (samples z), f (angle z j)

lemma sum_cis {i : Tone} (hi : i.k ≠ 0) (hm : i.tick ≤ z) :
    ∑ j ∈ Finset.range (samples z), i.cis (angle z j) = 0 := by
  have hn : i.n ≤ z.n := hm.1
  have ha : |i.k| < samples z := by
    obtain ⟨_, _, _⟩ := i.admits
    rw [abs_lt]
    unfold samples; omega
  have h := Tone.dft_orth (m := samples z) (Nat.succ_pos _) i.k ha
  rw [ite_eq_right hi] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h
  unfold Tone.cis angle
  push_cast
  congr 1
  ring

lemma avg_const (z : Tick) (c : E) : avg z (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by unfold samples; positivity)]

lemma avg_sub (z : Tick) (f g : ℝ → E) :
    avg z (fun θ => f θ - g θ) = avg z f - avg z g := by
  rw [avg, Finset.sum_sub_distrib, smul_sub]
  rfl

lemma map_avg (z : Tick) (f : ℝ → E) (L : E →L[ℝ] F) :
    L (avg z f) = avg z (fun θ => L (f θ)) := by
  simp only [avg, map_smul, map_sum]

lemma tc_avg (z : Tick) (t : Tick) {f : ℝ → Lane E}
    (hf : ∀ θ, CAt ⊤ (fun p => f θ p x) 0) :
    tc t (fun p x => avg z (fun θ => f θ p x)) x = avg z (fun θ => tc t (f θ) x) := by
  unfold tc avg
  rw [plotCoeff_const_smul _ _ (.sum (fun _ _ => hf _)),
    plotCoeff_sum _ (fun _ _ => hf _)]

lemma avg_sum {ι : Type} (z : Tick) (s : Finset ι) (f : ℝ → ι → E) :
    avg z (fun θ => ∑ i ∈ s, f θ i) = ∑ i ∈ s, avg z (fun θ => f θ i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.smul_sum]

lemma avg_smul (z : Tick) (r : ℝ) (f : ℝ → E) :
    avg z (fun θ => r • f θ) = r • avg z f := by
  rw [avg, ← Finset.smul_sum, smul_comm]
  rfl

def twirl (i : Tone) (θ : ℝ) : Ten ℝ →L[ℝ] Ten ℂ :=
  star (i.cis θ) • .piMap (fun _ => Complex.ofRealCLM)

lemma avg_twirl {z : Tick} {i : Tone} (hi : i.k ≠ 0) (hm : i.tick ≤ z) (v : Ten ℝ) :
    avg z (fun θ => twirl i θ v) = 0 := by
  change avg z (fun θ => star (i.cis θ) • (fun l => (v l : ℂ))) = 0
  rw [avg, ← Finset.sum_smul, ← star_sum, sum_cis hi hm,
      star_zero, zero_smul, smul_zero]

lemma avg_hot {z : Tick} (i : Tone) (hm : i.tick ≤ z) (n : ℕ) (v : Ten ℂ) :
    avg z (fun θ => hot n θ i v) = 0 := by
  unfold hot punch
  split
  · change avg z (fun _ => (0 : Ten ℝ)) = _
    exact avg_const z _
  change avg z (fun θ => realPart (i.cis θ • ((Complex.I * i.k)^n • v))) = 0
  rw [← map_avg, avg, ← Finset.sum_smul, sum_cis ‹_› hm, zero_smul, smul_zero, map_zero]

private lemma extract (i : Tone) (r : Rows ℂ) (f : ℝ → ℂ)
    (he : ∀ θ, harmonic i.tick θ r = f θ) :
    coef i r = avg i.tick (fun θ => star (i.cis θ) * f θ) := by
  rw [coef_eq_dft _ _ (show 2*i.n < samples i.tick from Nat.lt_succ_self _)]
  simp only [he, avg, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rfl

/-! ### Read the residuals -/

namespace Fits
variable {P : Panel} {B : Plot} {i : Tone} (h : Fits i.tick x P B)
include h

lemma base (θ : ℝ) : B.pen θ 0 x = P.base x := by
  ext s
  have e := (h.slot s).eq 0 (Tick.zero_le _) θ
  rw [zero_harmonic, plotCoeff_origin] at e
  change Complex.ofReal _ = P.jet x 0 s at e
  rw [Panel.jet_base] at e
  exact Complex.ofReal_injective e

lemma optic : P.eik i x = avg i.tick (fun θ =>
    star (i.cis θ) * tc i.tick B.eik x) := by
  exact extract i _ _ fun θ => (h.eik.eq i.tick le_rfl θ).symm

lemma read_wave : P.wave i x =
    avg i.tick (fun θ => twirl i θ (tc i.tick (B.wave θ) x)) := by
  ext l
  refine (extract i _ _ (fun θ => h.wave_harm _ le_rfl θ l)).trans ?_
  exact (map_avg i.tick (fun θ => twirl i θ (tc i.tick (B.wave θ) x)) (.proj l)).symm

lemma fast_wave (hi : i.k ≠ 0) :
    P.wave i x = avg i.tick (fun θ => twirl i θ (tc i.tick (B.wave θ - B.wave 0) x)) := by
  have sub θ : tc i.tick (B.wave θ - B.wave 0) x =
      tc i.tick (B.wave θ) x - tc i.tick (B.wave 0) x :=
    plotCoeff_sub _ (h.wave_reg _) (h.wave_reg _)
  simp_rw [sub, map_sub]
  rw [avg_sub, avg_twirl hi le_rfl, sub_zero, h.read_wave]

lemma real_wave (hi : i.k = 0) :
    (fun l => (P.wave i x l).re) = avg i.tick (fun θ => tc i.tick (B.wave θ) x) := by
  change realPart (P.wave i x) = _
  rw [h.read_wave, map_avg]
  simp only [twirl, Tone.cis, hi, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    star_one, one_smul]
  rfl

lemma mean_point (θ : ℝ) (hl : ∀ j : Tone, j.tick < i.tick → P.wave j x = 0)
    (hq : CAt ⊤ (fun p => (weight (B.pen θ p x))⁻¹) 0) :
    tc i.tick (B.divided θ) x = (weight (P.base x))⁻¹ • tc i.tick (B.wave θ) x := by
  unfold tc Plot.divided
  rw [plotCoeff_smul _ hq (h.wave_reg θ), Finset.sum_eq_single_of_mem (0, i.tick) (by simp)]
  · rw [plotCoeff_origin, h.base]
  · intro p hp hn
    have ht := Tick.mem_splits.mp hp
    have hy : p.2 < i.tick := ht.lt_right fun e => hn (Prod.ext e (by
      rw [e] at ht
      exact Tick.mix_zero_left.mp ht))
    exact smul_eq_zero_of_right _ (h.wave_zero _ hy.le (fun _ he => hl _ (he.trans_lt hy)) θ)

/-- Read the normalized mean, relative to any angle-independent reference `F`. -/
lemma mean_wave (hi : i.k = 0) (hl : ∀ j : Tone, j.tick < i.tick → P.wave j x = 0)
    (hq : ∀ θ, CAt ⊤ (fun p => (weight (B.pen θ p x))⁻¹) 0)
    {F : Lane (Ten ℝ)} (hf : CAt ⊤ (fun p => F p x) 0) :
    (weight (P.base x))⁻¹ • (fun l => (P.wave i x l).re) - tc i.tick F x =
      tc i.tick (fun p x => avg i.tick (fun θ => (B.divided θ - F) p x)) x := by
  have reg (θ) : CAt ⊤ (fun p => B.divided θ p x) 0 :=
    (hq θ).smul (h.wave_reg θ)
  have sub θ : tc i.tick (B.divided θ - F) x = tc i.tick (B.divided θ) x - tc i.tick F x :=
    plotCoeff_sub _ (reg θ) hf
  rw [tc_avg _ _ (fun θ => (reg θ).sub hf), h.real_wave hi]
  simp_rw [sub, h.mean_point _ hl (hq _)]
  rw [avg_sub, avg_smul, avg_const]

end Fits

/-! ### Realization by finite sums -/

def steps (z : Tick) (a : Tick → Pt → E) : Lane E := fun p x =>
  ∑ t ∈ Finset.Iic z, t.mono p • a t x

def packets (z : Tick) (M : Tone → E →L[ℝ] F)
    (a : Tone → Pt → E) : Lane F :=
  steps z (fun t y => ∑ i ∈ t.tones, M i (a i y))

lemma steps_smooth (a : Tick → Pt → E) (ha : ∀ t ≤ z, CAt ⊤ (a t) x) :
    CAt ⊤ (Function.uncurry (steps z a)) (0, x) := by
  unfold steps Function.uncurry
  apply ContDiffAt.sum
  intro t ht
  exact (t.mono_c.contDiffAt.comp _ contDiffAt_id.fst).smul
    ((ha t (Finset.mem_Iic.mp ht)).comp _ contDiffAt_id.snd)

lemma tc_steps {t : Tick} (ht : t ≤ z) (a : Tick → Pt → E) (x : Pt) :
    tc t (steps z a) x = a t x := by
  unfold tc steps
  rw [plotCoeff_sum _ (fun i _ => i.mono_c.contDiffAt.smul contDiffAt_const)]
  simp [plotCoeff_mono_const, ht]

lemma sample_packets (M : Tone → E →L[ℝ] F) (a : Tone → Pt → E)
    (ha : ∀ i : Tone, i.tick ≤ z → CAt ⊤ (a i) x) :
    Sample z x M a (packets z M a) where
  smooth := steps_smooth _ fun _ ht => .sum fun i hi =>
    (ha i ((Tick.mem_tones.mp hi).le.trans ht)).clm _
  source := ha
  eq _ ht := Eventually.of_forall fun _ => tc_steps ht _ _

lemma sample_cold (a : Tick → Pt → E) {f : Lane E}
    (ha : ∀ t ≤ z, CAt ⊤ (a t) x) (ho : ∀ t ≤ z, Odd t.n → a t = 0)
    (hf : CAt ⊤ (Function.uncurry f) (0, x))
    (he : ∀ t ≤ z, tc t f =ᶠ[𝓝 x] a t) :
    Sample z x cold (fun i => a i.tick) f where
  smooth := hf
  source i hi := ha i.tick hi
  eq t ht := by
    refine (he t ht).trans (Eventually.of_forall fun y => ?_)
    refine Eq.trans ?_ (sum_keys t (fun r => if r = 0 then a t y else 0) ?_)
    · simp only [Finset.sum_ite_eq', mem_keys]
      split
      · rfl
      next hk =>
        rw [ho t ht (by rw [Nat.odd_iff]; unfold Tone.Admits at hk; omega)]
        rfl
    · intro i hi
      rw [hi, cold]; split <;> rfl

lemma avg_packets_hot (n : ℕ) (a : Tone → Pt → Ten ℂ)
    (p : 𝔓) (x : Pt) :
    avg z (fun θ => packets z (hot n θ) a p x) = 0 := by
  unfold packets steps
  rw [avg_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [avg_smul, avg_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => avg_hot i ?_ _ _)
  exact (Tick.mem_tones.mp hi).le.trans (Finset.mem_Iic.mp ht)

/-! ### Uniform bounds

Carry symbolic bounds into lanes built from finite packets; read
them out coefficientwise (use `plot_est`).
-/

open Gauge

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
  {G : Gauge} {x : ℋ X} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.prefixed
    {a : ℋ (X → ℝ)} {v : ℋ (X → E)} (ha : G.Sym ⊤ a x c 1) (hv : G.Sym ⊤ v x c s) :
    G.Sym ⊤ (fun y => a y • v y) x c s := by
  simpa only [one_mul] using ha.smul hv

lemma avg_sym (k : Tick)
    {a : ℋ (ℝ → X → E)} (ha : ∀ θ, G.Sym ⊤ (a θ) x c s) :
    G.Sym ⊤ (fun y => avg k (fun θ => a θ y)) x c s := by
  have h : G.Sym ⊤ (fun y => ∑ j ∈ Finset.range (samples k), a (angle k j) y) x c s :=
    Sym.sum _ fun _ _ => ha _
  exact (Sym.fixed (samples k : ℝ)⁻¹).prefixed h

variable {x : ℋ Pt} {c : ℋ (Fin 4 → ℝ)}

lemma step_order {a : ℋ (Tick → Pt → E)} (h : ∀ t ≤ z, G.Sym ⊤ (a t) x c s) :
    G.Sym ⊤ (Function.uncurry (steps z a)) (0, x) (Sum.elim 1 c) s := by
  unfold Function.uncurry steps
  refine Sym.sum _ ?_
  intro t ht
  have mono : G.Sym ⊤ t.mono 0 1 1 :=
    (Gauge.Safe.const (mem_univ _)).sym (fun _ _ => t.mono_c.contDiffAt)
  exact (Sym.comp (f := Prod.fst) (x := (0, x)) mono Gauge.Fits.fst_proj).prefixed
    (Sym.comp (f := Prod.snd) (h t (Finset.mem_Iic.mp ht)) Gauge.Fits.snd_proj)

lemma packet_order (M : Tone → E →L[ℝ] F)
    {a : ℋ (Tone → Pt → E)} (h : ∀ t : Tone, t.tick ≤ z → G.Sym ⊤ (a t) x c s) :
    G.Sym ⊤ (Function.uncurry (packets z M a)) (0, x) (Sum.elim 1 c) s :=
  step_order fun _ ht => Sym.sum _ fun _ hi =>
    (h _ ((Tick.mem_tones.mp hi).le.trans ht)).clm _

end Focus.Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
