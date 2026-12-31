module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song.SecondKernelAfter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelAerial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelThrough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride.Pass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff

/-!
# Reading an axis passage

The WKB contradiction at an axis exit, part [V] I2. Here we estimate
readings across the finite passage window. In the late-reading regime this
involves testing the WKB field on a curve going arbitrarily deep past the
axis, not just near smooth points. The momentum cost is a negative power
of depth, so one only does this while the echo delay is at most
logarithmic in frequency; the other case is covered by exponential fading
of the subtracted measurements.

We start with the depth estimates for rate and path. On specializing to
the one-dimensional tests, the weighted cost for the phase is the same
depth-weighted cost covered by the sliding test of M. And the longitudinal
frequency is bounded below because late paths are nearly tangent to the
axis generator, while the exit in question is transverse.

Road map:

* Conclusion: `channel`, near a transverse axis event.
* Main WKB estimate: `tune`, given the geometric setup. The last section
  applies this estimate in an open neighborhood of launches.
* Ingredients: `Performance.early`, `Performance.late` get quiet
  test readings on a WKB passage, by disjointness or by the sliding test;
  `Ring.alto`, `Ring.treble` get quiet actual readings, using the after-passage
  estimates or (very late) fading.

The `Song` is the brief WKB performance. We want to silence its microlocal
signature on all output channels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song

set_option autoImplicit false

noncomputable section

open scoped Dominance

open scoped Accelerate FastAdditive

open Cyl Ray Wedge Listening Kernel ER Set Filter Topology Gauge MeasureTheory Aug

variable {c : Source.Config} {s : Station c} {D : Drum} {p₀ : Port} {R : ℝ}

/-! ## Microlocal conclusion -/

@[expose] public section

open Pinned

/-- The three negligible responses at a given input. If the receiver
isn't needed, `mic` can be false to keep just the bass conclusion. -/
def Mute (s : Station c) (η : ℝ) (mic : Prop) (N : ℤ) (K : Scale) (p₀ : Port)
    (f : ℋ TenF) : Prop :=
  K.Negl (s.bass f) ∧
  (mic → ∀ p : ℋ Port, Cv p p₀ →
    K.Negl (s.alto p f) ∧
    ∀ n : ℋ ℤ, Ev (N ≤ n) → K.Negl (s.treble η n p f))

/-- Silence at every (finite-budget) burst aimed at `(x, ξ)`. -/
def Tuned (s : Station c) (η : ℝ) (mic : Prop) (N : ℤ) (p₀ : Port)
    (x ξ : X 4) : Prop :=
  ∀ (K : Scale) (B : Burst), B.Aimed K x ξ →
    Payable c K.g true (s.labForce (real B.force)) →
    Mute s η mic N K p₀ (real B.force)

/-- All nearby receivers tuned for all nearby ray launches. -/
def Channel (s : Station c) (η : ℝ) (mic : Prop) (N : ℤ) (p₀ : Port)
    (t : ℝ) (z : Phase 3) : Prop :=
  ∀ᶠ v : Port × ℝ × Phase 3 in 𝓝 p₀ ×ˢ 𝓝 (t, z),
    Tuned s η mic N v.1 (event v.2.1 v.2.2) (Ray.momentum s.glass 0 v.2.1 v.2.2)

end

/-! ## Costs at late passages -/

/- A `Tap` is a movable port near a base port. For echo n the actual
readout is at the shifted port q; y is the hit path.

Play the `Listening` estimates in a new context: rather than the
integrable contact estimate there, use the crude d⁻¹ bound, for the
gain itself (dual tensor giving the reading density), with all
derivatives along the path. `d` is the comoving depth parameter. -/

def gainSample (s : Station c) (n : ℤ) (a : Sample) : Ten ℝ →L[ℝ] ℝ :=
  -(note (s.glass (eventAt s n a)) (fly s a).2).comp ER.unpackCLM

def sample (s : Station c) (p : Port) (n : ℤ) (t : ℝ) : Sample :=
  (t - n*s.L, point s p)

def gain (s : Station c) (p : Port) (n : ℤ) (t : ℝ) : Ten ℝ →L[ℝ] ℝ :=
  gainSample s n (sample s p n t)

lemma sample_drift (p : ℋ Port) (n : ℋ ℤ) (t : ℋ ℝ) :
    ordinary.Drift ⊤ (sample s p n) t 1 1 :=
  (Drift.id.sub (.const _)).prodMk (.const _)

variable [c.Ready]

section
variable {p : Port} (hp : s.Query R p) (n : ℤ)
local notation "q" => (p.shift (n*s.L))

lemma event_sample (hs : s.Good) (t : ℝ) :
    eventAt s n (sample s p n t) = (q).hit s.glass t := by
  simpa only [sub_add_cancel] using! (hit_eventAt hs p n (t-n*s.L)).symm

include hp

lemma rate_gain (w : TenF) {t} (ht : t ≤ (q).time) :
    Kernel.rate s.glass w q t = gain s p n t (w ((q).hit s.glass t)) := by
  have ht : t - n*s.L ≤ p.time := sub_le_iff_le_add.mpr ht
  rw [← event_sample n hp.good]
  simpa only [sub_add_cancel] using! rate_note hp.good hp.pilot w n ht

end

structure Tap (s : Station c) (D : Drum) (R : ℝ) (p₀ : Port) (p : ℋ Port) : Prop where
  deck : s.Deck D
  query : s.Query R p₀
  cv : Cv p p₀

variable {p : ℋ Port} {n : ℋ ℤ} {K : Scale}
local notation "q" => (p.shift (n*s.L))
local notation "y" => (Port.hit s.glass q)

namespace Tap
variable (h : Tap s D R p₀ p)
include h

lemma at_p : Ev (s.Query R p) := h.cv.ev h.query.near

variable {t : ℋ ℝ} (ht : Ev (t ≤ (p.shift (n*s.L)).time))
local notation "z" => (sample s p n t)
local notation "d" => (dep s z)
include ht

lemma cold : Cold s z := by
  obtain ⟨ha, hr⟩ := inlet_air h.query.good h.query.lobby h.query.inlet
  apply ha.cold h.query.good (a := z) (h.cv.post hr.continuousAt)
  exact ht.mono (fun h => sub_le_iff_le_add.mpr h)

lemma wedge : Ev (y t ∈ interior D.wedge) := by
  simp only [← event_sample _ h.query.good]
  exact ((h.cold ht).wedge h.deck n).mono And.left

lemma gain_bound : ordinary.Sym ⊤ (gain s p n) t 1 (d)⁻¹ := by
  refine (Sym.comp (g := gainSample s n) ?_ (sample_drift p n t).fits_one)
  have h := (h.cold ht).note_bound h.deck n
  exact (h.clm ((ContinuousLinearMap.compL ℝ _ _ _).flip ER.unpackCLM)).neg

lemma spatial (i : Fin 3) :
    ordinary.Sym ⊤ (fun u => D.rel (y u) i) t 1 (d ^ wt s.v i) := by
  simp only [← event_sample _ h.query.good, Drum.rel, eventAt, event, X.tail_cons,
    fly_fst, pos, h.deck.sound.center, add_sub_cancel_left]
  simpa only [mul_one] using!
    ((Cold.depth_pow s z (wt s.v i)).mul ((h.cold ht).bounds.fst.apply i)).comp
      (sample_drift p n t).fits_one

lemma curve (i : Fin 3) :
    ordinary.Drift ⊤ (fun u => y u i.succ) t 1 (d ^ wt s.v i) := by
  simpa [Drum.rel] using!
    (h.spatial ht i).drift.add (.const (D.o i))

lemma drift :
    ordinary.Drift ⊤ y t 1 1 := by
  refine Drift.pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact Drift.id
  | succ i =>
    refine (h.curve ht i).mono ?_
    dominance only [(h.cold ht).bounded, Ev.all (dp s z),
      (h.query.good.source.weights.wt_mem i).1]

/-- Slide cost: comoving spatial widths converted to tail widths. -/
lemma cost (hs : Ev (y t ∈ D.strip)) (j : Fin 4) :
    ordinary.Drift ⊤ (fun u => y u j) t 1
      (D.ρ (y t) ^ X.cons 0 (wt D.b) j) := by
  cases j using Fin.cases with
  | zero => rw [X.cons_zero]; simpa only [Real.rpow_zero] using! (h.drift ht).apply 0
  | succ i =>
    refine (h.curve ht i).mono ?_
    simp only [← event_sample _ h.query.good] at hs ⊢
    simp only [X.cons_succ, h.deck.nest.rates]
    dominance only [Listening.rho h.deck (h.cold ht) hs, Ev.all (dp s z),
      Ev.all (h.deck.sound.ρ_nonneg (eventAt s n z)),
      (h.query.good.source.weights.wt_mem i).1]

/-- At bounded times, late paths come in tangentially. -/
lemma late (hn : Follows n atTop) {u} (hu : Cv t u) :
    Cv (D.rel (y t)) 0 ∧ Cv (deriv y t) (X.cons 1 0) := by
  have hd : Cv d 0 := by
    simp only [dep, Wedge.depth, sub_zero]
    exact Real.tendsto_exp_atBot.comp
      ((Aerial.recedes h.query hn hu).const_mul_atBot h.query.good.source.pos)
  have hd' (i) : Cv (d ^ wt s.v i) 0 := by
    have hw := (h.query.good.source.weights.wt_mem i).1
    simpa [Real.zero_rpow hw.ne'] using hd.rpow_const (.inr hw.le)
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_), ?_⟩
  · exact (h.spatial ht i).val.cv_zero (hd' i)
  have he : Ev (deriv y t = fun i => deriv (fun r => y r i) t) := by
    evt [(h.drift ht).uc 1 le_top] with hd
    exact deriv_pi (differentiableAt_pi.mp (hd.differentiableAt (by simp)))
  apply Cv.congr_ev _ (he.mono Eq.symm)
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    change Cv (deriv (fun r : ℝ => r) t) 1
    simp
  | succ i =>
    simpa using! (((h.curve ht i).pd (l := 0) () le_top).val.cv_zero (by simpa using hd' i))

end Tap

open Real

/-- On a half-line, d⁻¹ is actually affordable for moderate echoes. -/
lemma Tap.mod_gain (h : Tap s D R p₀ p) (hn : K.Modt (exp (n*s.L))) (a : ℝ) :
    ∃ B : ℝ, ∀ t : ℋ ℝ, Ev (t ∈ Icc a (q).time) →
      K.g.Sym ⊤ (gain s p n) t 1 (K.val ^ B) := by
  have hm := exp_mul_modt hn h.query.good.source.pos.le
  obtain ⟨B, hb⟩ := hm
  refine ⟨B, fun t ht => (h.gain_bound (ht.mono And.right)).of_ordinary.mono ?_⟩
  simp only [dep, sample, Wedge.depth, sub_zero, mul_sub, exp_sub]
  have he : Ev (exp (s.v.κ * a) ≤ exp (s.v.κ * t)) :=
    ht.mono (fun h' => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h'.1 h.query.good.source.pos.le))
  dominance only [hb, he, exp_pos (s.v.κ * a)]

/-! ## Testing the residual readout -/

lemma integral_negl {a : ℝ} {T : ℋ ℝ} (ht : K.Modt (exp T)) {f : ℋ (ℝ → ℝ)}
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc a T) → K.Negl (f t)) :
    K.Negl (∫ t in Icc a T, f t) := by
  have hv : K.Modt (volume.real (Icc a T)) := by
    have he : K.Modt (exp (T + -a)) := by
      simp only [exp_add]
      dominance only [ht]
    refine he.mono_norm ?_
    evt []
    rw [norm_of_nonneg measureReal_nonneg, volume_real_Icc, ← sub_eq_add_neg]
    exact max_le ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le
  exact .setIntegral (.all measure_Icc_lt_top) hv hf

open Pinned

variable {a b : ℝ} {u g : ℋ Pinned.Field}

/-- Cutting to the passage window, testing the rehearsal field u
along this path gives negligible integral, with any smooth cutoff χ. -/
def Quiet (s : Station c) (K : Scale) (a b : ℝ)
    (u : ℋ Pinned.Field) (p : ℋ Port) (n : ℋ ℤ) : Prop :=
  ∀ χ : ℝ → ℝ, Weak.Test (Ioo a b) χ →
    let v : ℋ Port := p.shift (n*s.L)
    let I : ℋ (Set ℝ) := Icc a v.time
    let r : ℋ (ℝ → ℝ) := fun t => gain s p n t (χ t • real u (v.hit s.glass t))
    Ev (IntegrableOn r I) ∧ K.Negl (∫ t in I, r t)

lemma read {p : Port} (hp : s.Query R p) {f : TenF}
    (hr : Retarded c (s.labForce f)) (ha : During (Ici a) (s.labForce f)) (n : ℤ) :
    let v := p.shift (n*s.L)
    let I := Icc a v.time
    let r := fun t => gain s p n t (signal s f (v.hit s.glass t))
    IntegrableOn r I ∧ (∫ t in I, r t) = s.alto v f := by
  intro v I r
  have h := Aerial.eulerian (hp.echo n) hr
  have he : EqOn (Kernel.rate s.glass (signal s f) v) r (Iic v.time) :=
    fun _ ht => rate_gain hp n _ ht
  refine ⟨((h.integrable.congr_fun he measurableSet_Iic).mono_set Icc_subset_Iic_self),
    Eq.trans ?_ h.eq⟩
  refine Eq.trans ?_ (setIntegral_congr_fun measurableSet_Iic he).symm
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Icc_subset_Iic_self ?_).symm
  rintro t ⟨ht, ht'⟩
  have hsl := (hp.echo n).slab ht
  have ht'' : t ≤ a := le_of_not_ge fun h => ht' ⟨h, ht⟩
  have hz : signal s f (v.hit s.glass t) = 0 :=
    pull_zero ((hp.dyn.ret_start hr ha).g ⟨_, ⟨hsl.1, ht''⟩, rfl⟩)
  simp [r, hz]

/-- Transfer a test estimate on the rehearsal to an actual alto. -/
lemma Ring.alto (hr : Ring s D K a b g u) (h : Tap s D R p₀ p)
    (hn : K.Modt (exp (n*s.L))) (hq : Quiet s K a b u p n) :
    K.Negl (s.alto q (real g)) := by
  have hm : K.Modt (exp (q).time) := by
    change K.Modt (exp (p.time + n*s.L))
    simp only [exp_add]
    have hc : Cv p.time p₀.time := tendsto_pi_nhds.mp h.cv.fst_nhds 0
    dominance only [hn, Cv.dom hc.rexp]
  obtain ⟨χ, hχ, hcut⟩ := hr.cut
  specialize hq χ hχ
  let f : ℋ (ℝ → ℝ) := fun t =>
    gain s p n t (Song.signal s (real g) (y t)) - gain s p n t (χ t • real u (y t))
  have hf (t : ℋ ℝ) (ht : Ev (t ∈ Icc a (q).time)) : K.Negl (f t) := by
    have ht' := ht.mono And.right
    have hm : K.Modt (exp t) := by
      dominance only [hm, ht'.mono exp_le_exp.mpr, Ev.all (exp_pos t)]
    obtain ⟨_, hl⟩ := h.mod_gain hn a
    simp only [f, ← map_sub]
    exact Scale.Modt.at_negl ⟨_, Scale.bd_iff_dom.mpr (hl t ht).val⟩
      (hcut _ (h.wedge ht') (ht.mono And.left) hm)
  refine ((integral_negl hm hf).add hq.2).congr ?_
  evt [h.at_p, hr.pay.ret, hr.active, hq.1] with hp ht ha hi
  obtain ⟨hi', he⟩ := read hp ht (ha.mono Icc_subset_Ici_self) n
  simp only [f, integral_sub hi' hi, sub_add_cancel, he]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pow_bound (A : E ≃L[ℝ] E) {m : ℤ} (hm : 0 ≤ m) (x : E) :
    ‖(A^m) x‖ ≤ exp (‖A.toContinuousLinearMap‖ * m) * ‖x‖ := by
  lift m to ℕ using hm
  simp only [zpow_natCast, Int.cast_natCast]
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, exp_zero, one_mul]
    exact le_rfl
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_comm, mul_add, mul_one, exp_add, mul_assoc]
    have h (r) : r ≤ exp r := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    exact (A.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (h _) ih (norm_nonneg _) (exp_pos _).le)

lemma pow_negl (A : E ≃L[ℝ] E) {L : ℝ} (hl : 0 < L)
    (hn : K.Modt (exp (n*L))) (hz : Ev (0 ≤ n)) {x : ℋ E} (hx : K.Negl x) :
    K.Negl ((A^n) x) := by
  have he := exp_mul_modt hn (div_nonneg (norm_nonneg A.toContinuousLinearMap) hl.le)
  simp only [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hl.ne'] at he
  exact (he.mul_negl hx.norm).mono_norm (hz.mono fun hz => pow_bound A hz _)

end

variable {η : ℝ}

/-- Transfer to the subtracted reading: the test only needs to be
given for moderate echoes. For these, even though the alto estimate
alone doesn't include the subtractions, the bass estimate suffices
to control them (the unstable evolution is of affordable size).
For later echoes, the fading rate beats any power of frequency. -/
lemma Ring.treble (hr : Ring s D K a b g u) (h : Tap s D R p₀ p)
    (hf : s.Fading D R η) (he : 0 < η) (hz : Ev (0 ≤ n))
    (hq : K.Modt (exp (n*s.L)) → Quiet s K a b u p n) :
    K.Negl (s.treble η n p (real g)) := by
  by_cases hn : K.Modt (exp (n*s.L))
  · have hc : K.Modt (s.C p) := by
      dominance only [(h.cv.post h.query.C_smooth.continuousAt).dom]
    simp only [treble_eq]
    refine (exp_mul_modt hn (by positivity)).mul_negl ((hr.alto h hn (hq hn)).sub ?_)
    apply (hc.at_negl (pow_negl s.orbit.act h.query.good.pos hn hz hr.bass)).congr
    exact h.at_p.mono fun hp => (hp.C_echo n _).symm
  obtain ⟨M, hm, hp⟩ := hr.pay.bd
  have hl := hf.low ⟨hr.pay.ret, M, hm, hp.mono (fun h => h.lower (by simp [forceReg]))⟩
    a b hr.active h.query n p h.cv
  have hid (x y' : ℝ) : exp (x * y') = exp y' ^ x := by rw [← Real.exp_mul, mul_comm]
  simp only [Station.treble, hid (η/2)]
  simp only [hid (-η)] at hl
  dominance only [hl, he, hn, Ev.all (exp_pos (n*s.L))]

/-! ## The sliding test

`quiet_zero` handles disjoint tests. The more delicate case is when
the path goes *through* the performance. Here we assume its endpoint
is late enough not to interfere any more: we'll have full-line
integrals with smooth cutoff. We resolve into components to go
between the real measurement and finitely many tests admissible in
the WKB construction. In such a test, the weight on the full complex
field will include (via `bias`) the cutoff and one component of gain.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Still (K : Scale) (f : ℋ (ℝ → E)) : Prop :=
  Ev (Integrable f) ∧ K.Negl (∫ t, f t)

lemma Still.clm [CompleteSpace E] [CompleteSpace F] {f : ℋ (ℝ → E)} (hf : Still K f)
    (L : E →L[ℝ] F) :
    Still K (fun t => L (f t)) :=
  ⟨hf.1.mono fun h => L.integrable_comp h,
    (hf.2.fixL L).congr (hf.1.mono fun h => (L.integral_comp_comm h).symm)⟩

lemma Still.sum {ι : Type} {f : ℋ (ι → ℝ → E)} (hf : ∀ i, Still K (f i))
    (s : Finset ι) : Still K (∑ i ∈ s, f i) := by
  refine seq_sum_induction (Still K) ?_ ?_ (fun i _ => hf i)
  · intro _ _ h g
    have i := h.1.and g.1
    exact ⟨i.mono fun p => p.1.add p.2,
      (h.2.add g.2).congr (i.mono fun p => (integral_add p.1 p.2).symm)⟩
  · exact ⟨Ev.all (integrable_zero ..), by simp only [Pi.zero_apply, integral_zero]; exact .zero⟩

end

omit [c.Ready] in
lemma quiet_zero
    (hz : Ev (∀ t ∈ Icc a b, t ≤ (q).time → u (y t) = 0)) :
    Quiet s K a b u p n := by
  intro χ hχ v I r
  have he : Ev (EqOn 0 r I) := by
    evt [hz]
    intro t ht
    simp only [r, Pi.zero_apply]
    by_cases hx : χ t = 0
    · rw [hx, zero_smul, map_zero]
    have : real u (y t) = 0 := by
      ext
      rw [real, hz t (Ioo_subset_Icc_self (hχ.mem hx)) ht.2]
      rfl
    rw [this, smul_zero, map_zero]
  refine ⟨he.mono (fun h => (integrable_zero ..).integrableOn.congr_fun h measurableSet_Icc),
    Scale.Negl.zero.congr ?_⟩
  evt [he]
  rw [← setIntegral_congr_fun measurableSet_Icc he]
  simp

def bias (i : IdS) (χ : ℝ) (L : Ten ℝ →L[ℝ] ℝ) : ℂ :=
  (χ * L (Pi.single i 1) : ℝ)

def proj (i : IdS) : Ten ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

lemma resolution (χ : ℝ) (L : Ten ℝ →L[ℝ] ℝ) (v : Ten ℂ) :
    ∑ i, proj i (bias i χ L • v) = L (χ • (fun i => (v i).re)) := by
  calc
    _ = ∑ i, L (Pi.single i (χ * (v i).re)) := by
      apply Finset.sum_congr rfl
      intro i _
      have he (r : ℝ) : (Pi.single i r : Ten ℝ) = r • Pi.single i (1 : ℝ) := by
        ext
        simp [Pi.single_apply]
      rw [he, map_smul L]
      simp [proj, bias, mul_right_comm]
    _ = _ := by
      rw [← map_sum]
      exact congrArg L (Finset.univ_sum_single (χ • (fun i => (v i).re)))

open Weak

omit [c.Ready] in
lemma quiet_bias (hb : Ev (b ≤ (q).time))
    (hs : ∀ χ : ℝ → ℝ, Test (Ioo a b) χ → ∀ i,
      Still K (fun t => bias i (χ t) (gain s p n t) • u (y t))) :
    Quiet s K a b u p n := by
  intro χ hχ
  have hall : Still K (fun t => gain s p n t (χ t • real u (y t))) := by
    have hi := Still.sum (fun i => (hs χ hχ i).clm (proj i)) Finset.univ
    simpa only [Finset.sum_fn, resolution] using! hi
  refine ⟨hall.1.mono (fun h => h.integrableOn), hall.2.congr ?_⟩
  evt [hb]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro t ht
  have he : χ t = 0 := by
    by_contra hn
    exact ht ⟨(hχ.mem hn).1.le, (hχ.mem hn).2.le.trans hb⟩
  simp [he]

lemma bias_supp {χ : ℝ → ℝ} (hχ : Test (Ioo a b) χ) (i : IdS)
    (L : ℝ → Ten ℝ →L[ℝ] ℝ) :
    tsupport (fun t => bias i (χ t) (L t)) ⊆ Icc a b := by
  refine (closure_mono (t := Function.support χ) ?_).trans
    (hχ.supp.trans Ioo_subset_Icc_self)
  intro t ht he
  exact ht (by simp [bias, he])

/-- Reduction to slides with compactly supported test weights. -/
lemma slide_test (h : Tap s D R p₀ p) (hb : Ev (b ≤ (q).time))
    (hn : K.Modt (exp (n*s.L))) {f : ℋ Pinned.Field}
    (hr : Rehearsal D K a b (s.deckPlay D) f u)
    (hs : ∀ w : ℋ (ℝ → ℂ), Ev (tsupport w ⊆ Icc a b) → Ev (Continuous w) →
      (∃ m : ℝ, ∀ t : ℋ ℝ, Ev (t ∈ tsupport w) → K.g.Sym ⊤ w t 1 (K.val ^ m)) →
      K.Negl (∫ t, w t • u (y t))) :
    Quiet s K a b u p n := by
  apply quiet_bias hb
  intro χ hχ i
  let w : ℋ (ℝ → ℂ) := fun t => bias i (χ t) (gain s p n t)
  have hw : Ev (tsupport w ⊆ Icc a b) := Ev.all (fun ht => bias_supp hχ i _ ht)
  have ht (t : ℋ ℝ) (ht : Ev (t ∈ tsupport w)) : Ev (t ∈ Icc a (q).time) := by
    evt [hb, hw, ht]
    exact ⟨(hw ht).1, (hw ht).2.trans hb⟩

  obtain ⟨B, hg⟩ := h.mod_gain hn a
  have hws (t : ℋ ℝ) (hm : Ev (t ∈ tsupport w)) :
      K.g.Sym ⊤ w t 1 (K.val ^ B) := by
    have hv := (hg t (ht t hm)).clm (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
    have hcut := K.g.sym_of_compactSupport hχ.compact hχ.smooth t
    simpa only [one_mul] using! (hcut.mul hv).clm Complex.ofRealCLM
  have hc : Ev (∀ t ∈ tsupport w, ContinuousAt w t ∧
      ContinuousAt (fun t => w t • u (y t)) t) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hm => ?_
    have he := (ht t hm).mono And.right
    have hu := hr.smooth _ ((h.wedge he).and ((hw.and hm).mono fun ht => ht.1 ht.2))
    evt [(hws t hm).uc 0 le_top, (h.drift he).uc 0 le_top, hu 0 bot_le] with hw hd hu
    exact ⟨hw.continuousAt, hw.continuousAt.smul (hu.continuousAt.comp hd.continuousAt)⟩
  have hc' := hc.mono fun h => continuous_of_tsupport fun t ht => (h t ht).1
  refine ⟨?_, hs w hw hc' ⟨B, hws⟩⟩
  evt [hc, hw]
  have hi := tsupport_smul_subset_left w (fun t => u (y t))
  have hc := continuous_of_tsupport fun t ht => (hc t (hi ht)).2
  exact hc.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hi.trans hw))

open Pinned.Track

/-! ## Tuning criterion

Singular neighborhood of the source passage (the one place we can't use
ordinary propagation) and the geometry needed there:

* `U`: a phase-space window, tight enough spatially to apply terminal
  estimates and with a frequency gap to the late tests;
* `H`: velocity neighborhood for these tests; also contains the axis
  velocity;
* `Z`: a neighborhood of the *launch*, which will be separated from
  these tests (at reading times of interest);
* `[a, b]`: a little time interval in which there's a track through
  the window.
-/

structure Window (s : Station c) (D : Drum) (U : Set Finger) (H : Set (X 4)) : Prop where
  place : ∃ r, Radius s D r ∧ ∀ z ∈ U, ‖D.rel z.1‖ < r
  base : X.cons 1 0 ∈ H
  gap : ∃ δ > 0, ∀ z ∈ U, ∀ v ∈ H, δ ≤ |z.2 ⬝ᵥ v|

/-- Admission for the launch: a leg in the window,
getting out the other side. -/
structure Slot (s : Station c) (D : Drum) (U : Set Finger)
    (a b : ℝ) (Z : Set (X 4)) (x ξ : X 4) : Prop where
  time : x 0 ∈ Ioo a b
  punct : x ∈ D.punct
  room : Z ∈ 𝓝 x
  leg : ∃ (I : Set ℝ) (line : ℝ → Finger), Icc a b ⊆ I ∧
    line (x 0) = (x, ξ) ∧ (line b).1 ∉ D.wedge ∧
    Track.Leg (s.deckPlay D) D U I (x 0) line true

def Early (s : Station c) (U : Set Finger) (p : Port) : Prop :=
  ∀ t ≤ p.time, ∀ ξ, (p.hit s.glass t, ξ) ∉ U

def Late (s : Station c) (a b : ℝ) (H Z : Set (X 4)) (p : Port) : Prop :=
  b ≤ p.time ∧ ∀ t ∈ Icc a b,
    p.hit s.glass t ∉ Z ∧ deriv (p.hit s.glass) t ∈ H

/-- Admission for the receiver: early read misses window;
late reads have good velocities and miss launch. -/
def Position (s : Station c) (R : ℝ) (N : ℤ) (U : Set Finger) (a b : ℝ)
    (H Z : Set (X 4)) (p : Port) : Prop :=
  s.Query R p ∧ Early s U p ∧
    ∀ n : ℤ, N ≤ n → Late s a b H Z (p.shift (n*s.L))

variable {U : Set Finger} {Z H : Set (X 4)} {x ξ : X 4}

section

variable {I : Set ℝ} {B : Burst}

/-- A WKB performance on this window and time span. -/
structure Performance (s : Station c) (D : Drum) (K : Scale)
    (U : Set Finger) (a b : ℝ) (Z : Set (X 4))
    (I : Set ℝ) (B : Burst) (R : Ride) (u : ℋ Pinned.Field) : Prop where
  session : Icc a b ⊆ I
  core : Ev (∀ z ∈ R.core, (z.2, R.dψ z) ∈ U)
  diag : Ev (R.diag ⊆ Z)
  damp : R.Damp D
  sends : R.Sends K (Track.area D I true) univ (eqn (s.deckPlay D)) B false (Pinned.level c true) u
  rehearses : Rehearsal D K a b (s.deckPlay D) (complexLab s B.force) u

namespace Performance
variable {A : Ride}
variable (hl : Performance s D K U a b Z I B A u)
include hl

omit [c.Ready] in
lemma support :
    Ev (∀ x ∈ interior D.wedge, x 0 ∈ Icc a b → u x ≠ 0 → ∃ ξ, (x, ξ) ∈ U) := by
  evt [hl.sends.support, hl.core] with hs hc
  intro x hx ht hn
  obtain ⟨t, ht', _⟩ := hs x ⟨hl.session ht, fun _ => hx⟩ (subset_tsupport _ hn)
  exact ⟨_, hc _ ht'.1⟩

lemma early (h : Tap s D R p₀ p) (hp : Ev (Early s U q)) :
    Quiet s K a b u p n := by
  apply quiet_zero
  refine Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun ht' => ?_
  evt [hl.support, h.wedge ht', hp, ht, ht'] with hs hh hp ht ht'
  by_contra hn
  obtain ⟨_, hm⟩ := hs _ hh ht hn
  exact hp _ ht' _ hm

lemma late (h : Tap s D R p₀ p) (hw : Window s D U H)
    (hf : Ev (Late s a b H Z q)) (hn : K.Modt (exp (n*s.L))) :
    Quiet s K a b u p n := by
  apply slide_test h (hf.mono And.left) hn hl.rehearses
  rintro w hs hc ⟨m, hm⟩
  have ht (t : ℋ ℝ) (ht : Ev (t ∈ tsupport w)) : Ev (t ≤ (q).time) :=
    ((hs.and ht).and hf).mono fun ⟨⟨hs, ht⟩, hf⟩ => (hs ht).2.trans hf.1
  -- Install the sliding test on this performance.
  suffices h : A.Slide K (Track.area D I true) univ y 0 w by
    simpa [expi] using hl.sends.quiet [] (by simp) y 0 w h
  exact {
    span := by
      refine ⟨max (-a) b, ?_⟩
      evt [hs]
      exact hs.trans (Icc_subset_Icc (neg_le.mp (le_max_left ..)) (le_max_right ..))
    area := by
      simp only [MapsTo]
      refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hm => ?_
      evt [h.wedge (ht t hm), hs, hm] with hw hs hm
      exact ⟨hl.session (hs hm), fun _ => hw⟩
    curve t hm := (h.drift (ht t hm)).of_ordinary
    bias_continuous := hc
    weight := ⟨m, fun t _ ht => hm t (ht.mono And.left)⟩
    diag := by
      evt [hs, hf, hl.diag] with hs hf hd
      intro t hm hl
      exact (hf.2 t (hs hm)).1 (hd hl.1)
    clear := Ev.all (fun _ _ _ _ => trivial)
    gap t v hv := by
      simp only [sub_zero]
      obtain ⟨δ, hδ, gap⟩ := hw.gap
      have he : Ev (δ ≤ |A.dψ (v, y t) ⬝ᵥ deriv y t|) := by
        evt [hs, hf, hv, hl.core] with hs hf hv hc
        exact gap _ (hc _ hv.2.1) _ (hf.2 t (hs hv.1)).2
      dominance only [he, hδ]
    cost t v hv j := by
      have hm := (hl.damp.tail.and hv).mono fun ⟨he, hv⟩ => he _ hv.2.2
      rw [hl.damp.wt]
      refine ((h.cost (ht t (hv.mono And.left)) (hm.mono And.left) j).of_ordinary).mono ?_
      apply Dom.refl.congr_right
      evt [hm]
      rw [hm.2]
  }

end Performance

lemma Slot.performance (hd : s.Deck D) (hw : Window s D U H)
    (hl : Slot s D U a b Z x ξ) (ha : B.Aimed K x ξ) :
    ∃ I A u, Performance s D K U a b Z I B A u := by
  obtain ⟨I, line, hi, he, hb, leg⟩ := hl.leg
  unfold Track.Leg at leg
  rw [he] at leg
  obtain ⟨A, hpass, f, hz⟩ := leg K B ha Z hl.room
  obtain ⟨u, hu⟩ := hpass.sends (transpose := false) hd ha.toFast (by simp)
  refine ⟨I, A, u, hi, f.core, hz, hpass.damp rfl, hu, ?_⟩
  obtain ⟨δ, hδ, gap⟩ := hw.gap
  refine Pinned.through hd.sound hl.time hi ?_ hb ⟨δ, hδ, ?_⟩ f (hpass.damp rfl)
    (Ev.all (fun _ _ _ => trivial)) hu ?_
  · simpa [he] using hl.punct
  · intro v hv
    simpa [dotProduct, Fin.sum_univ_succ] using gap v hv _ hw.base
  · intro x _
    simp only [pull_complex hd.good, sub_self]
    exact .zero

omit [c.Ready] in
lemma impulse (ha : B.Aimed K x ξ) (ht : x 0 ∈ Ioo a b)
    (hg : Payable c K.g true (s.labForce (real B.force))) :
    Impulse s K a b B.force := by
  refine ⟨hg, Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_⟩
  by_contra hn
  have hm : Ev (z ∈ tsupport B.a) := by
    evt [Ev.not_iff.mpr hn] with hn
    exact subset_tsupport _ (fun he => hn (by rw [Burst.force, he, smul_zero]))
  have hc : Cv (z 0) (x 0) := tendsto_pi_nhds.mp (ha.pos z hm) 0
  exact (Ev.not_iff.mp hz) (hc.ev (Ioo_mem_nhds ht.1 ht.2))

omit [c.Ready] in
lemma Performance.ring {A : Ride} (hl : Performance s D K U a b Z I B A u)
    (hw : Window s D U H) (hi : Impulse s K a b B.force) (hab : a < b) :
    Ring s D K a b B.force u := by
  obtain ⟨_, hr, hm⟩ := hw.place
  apply hr hi hab hl.rehearses
  evt [hl.support] with hs
  intro z hz ht h
  by_contra hn
  obtain ⟨ξ, hu⟩ := hs z hz ht hn
  exact h.not_gt (hm (z, ξ) hu)

/-- Combining the two admissions. -/
lemma tune {mic : Prop} {N : ℤ}
    (hd : s.Deck D) (hf : s.Fading D R η) (he : 0 < η)
    (hw : Window s D U H) (hl : Slot s D U a b Z x ξ)
    (hz : 0 ≤ N) (hp : mic → ∀ᶠ p in 𝓝 p₀, Position s R N U a b H Z p) :
    Tuned s η mic N p₀ x ξ := by
  intro K B ha hg
  obtain ⟨_, _, _, hf'⟩ := hl.performance hd hw ha
  have hr := hf'.ring hw (impulse ha hl.time hg) (hl.time.1.trans hl.time.2)
  refine ⟨hr.bass, ?_⟩
  intro hm p hc
  specialize hp hm
  have h : Tap s D R p₀ p := ⟨hd, hp.self_of_nhds.1, hc⟩
  have hp := hc.ev hp
  constructor
  · have h0 : K.Modt (exp ((0 : ℤ)*s.L)) := by
      simp only [Int.cast_zero, zero_mul, exp_zero]
      dominance
    simpa [Port.shift_zero] using hr.alto h h0
      (hf'.early h (by simpa [Port.shift_zero] using hp.mono (fun h => h.2.1)))
  intro n hn
  apply hr.treble h hf he (hn.mono (le_trans hz)) (hf'.late h hw ?_)
  evt [hp, hn]
  exact hp.2.2 n hn

end

/-! ## Preparing the geometry near an axis event -/

/-- A receiver uniformly misses a neighborhood of the event. -/
public lemma misses (s : Station c) (R : ℝ) (p₀ : Port) (hx : X.tail x = focus) :
    ∃ O ∈ 𝓝 x, s.Query R p₀ → ∀ᶠ p in 𝓝 p₀, ∀ t ≤ p.time, p.hit s.glass t ∉ O := by
  suffices ∀ᶠ z : Port × X 4 in 𝓝 p₀ ×ˢ 𝓝 x,
      s.Query R p₀ → ∀ t ≤ z.1.time, z.1.hit s.glass t ≠ z.2 by
    obtain ⟨_, hp, O, ho, h⟩ := mem_prod_iff.mp this
    exact ⟨O, ho, fun hq => Eventually.mono hp (fun p hp t ht hm =>
      h (a := (p, _)) ⟨hp, hm⟩ hq t ht rfl)⟩
  apply eventually_of_follows
  intro z hz
  simp only [Ev.imp_iff, Ev.const_iff]
  intro hp
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => Ev.not_iff.mpr fun he => ?_
  have hc : Cv (z.1.hit s.glass t) x := Cv.congr_ev hz.snd (he.mono Eq.symm)
  have hc' : Cv t (x 0) := tendsto_pi_nhds.mp hc 0
  have hle := le_of_tendsto_of_tendsto hc'
    (tendsto_pi_nhds.mp hz.fst.fst_nhds 0) ht
  have hh : Cv (z.1.hit s.glass t) (p₀.hit s.glass (x 0)) :=
    Cv.post (hz.fst.prodMk_nhds hc') (Door.pastRoute hp hle).hitQ.1.continuousAt
  exact clear_nonfocus (hp.here hle) (by rw [tendsto_nhds_unique hh hc, hx])

lemma window (hd : s.Deck D) (R : ℝ) (p₀ : Port)
    {z : Finger} (hx : X.tail z.1 = focus) (hz : z.2 0 ≠ 0) :
    ∃ U ∈ 𝓝 z, ∃ H ∈ 𝓝 (X.cons 1 0), Window s D U H ∧
      (s.Query R p₀ → ∀ᶠ p in 𝓝 p₀, Early s U p) := by
  obtain ⟨r, hr, hr'⟩ := radius hd
  obtain ⟨O, ho, hm⟩ := misses s R p₀ hx
  have hcont := D.rel_reg.continuous
  have hx' : {w : Finger | w.1 ∈ O ∧ ‖D.rel w.1‖ < r} ∈ 𝓝 z := by
    refine (continuous_fst.tendsto z) (show O ∩ {x | ‖D.rel x‖ < r} ∈ _ from inter_mem ho ?_)
    exact (hcont.norm.tendsto z.1)
      (gt_mem_nhds (by simpa [Drum.rel, hd.sound.center, hx] using hr))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (abs_pos.mpr hz)
  have hf : {w : Finger × X 4 | δ ≤ |w.1.2 ⬝ᵥ w.2|} ∈ 𝓝 z ×ˢ 𝓝 (X.cons 1 0) := by
    rw [← nhds_prod_eq]
    apply (continuous_fst.snd.dotProduct continuous_snd).abs.tendsto _
    apply le_mem_nhds
    simpa [dotProduct, Fin.sum_univ_succ] using hδ'
  obtain ⟨U, hu, H, hh, hf⟩ := mem_prod_iff.mp hf
  refine ⟨_, inter_mem hu hx', H, hh,
    ⟨⟨r, hr', fun _ hx => hx.2.2⟩, mem_of_mem_nhds hh, δ, hδ,
      fun z hz v hv => hf (a := (z, v)) ⟨hz.1, hv⟩⟩, ?_⟩
  exact fun hq => (hm hq).mono fun _ hp t ht _ hz => hp t ht hz.2.1

/-- Allocate slots through a neighborhood of launches: take the
interval long enough to get past the crossing, and keep launches
away from some fixed axial neighborhood. -/
lemma slots (hd : s.Deck D) {t : ℝ} {z : Phase 3}
    (hg : Ray.Good s.glass 0 t z) (hx : z.1 = focus)
    (hν : (finger s.glass 1 t z).2 0 ≠ 0) (hu : U ∈ 𝓝 (finger s.glass 1 t z)) :
    ∀ᶠ l in 𝓝[<] t, ∃ a b, ∃ O ∈ 𝓝 0,
      ∀ᶠ w : ℝ × Phase 3 in 𝓝 (l, flow s.glass 0 t l z),
        Slot s D U a b {x | D.rel x ∉ O} (event w.1 w.2) (Ray.momentum s.glass 0 w.1 w.2) := by
  have hin : z.1 = D.o := hx.trans hd.sound.center.symm
  obtain ⟨hb, ha⟩ := hd.crossing 1 t z hin hg.snd_ne hν
  have he : {l | Flows s.glass 0 t l z} ∈ 𝓝 t :=
    isOpen_flows.mem_nhds hg.flows
  filter_upwards [hd.crossings 1 t z hin one_ne_zero hg.snd_ne hν U hu,
    hb, mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with l hl hen hflow hlt
  obtain ⟨I, ⟨hi, ho, hit⟩, hil, hl⟩ := hl
  change Flows s.glass 0 t l z at hflow
  obtain ⟨a, hia, hal⟩ : ∃ a ∈ I, a < l :=
    Eventually.exists (inter_mem (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds hil))
      (self_mem_nhdsWithin (s := Iio l)))
  obtain ⟨b, hb, hib, hflow', htb⟩ :=
    (ha.and (inter_mem (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds hit))
      (inter_mem (mem_nhdsWithin_of_mem_nhds he) self_mem_nhdsWithin))).exists
  let v := flow s.glass 0 t l z

  have hr : D.rel (event l v) ≠ 0 := sub_ne_zero.mpr hen.2
  obtain ⟨O, hO, hc, hmiss⟩ := exists_mem_nhds_isClosed_subset (compl_singleton_mem_nhds hr.symm)
  have hz : {x | D.rel x ∉ O} ∈ 𝓝 (event l v) :=
    D.rel_reg.continuous.tendsto _ (hc.isOpen_compl.mem_nhds fun h => hmiss h rfl)
  refine ⟨a, b, O, hO, ?_⟩
  have hcont := continuous_fst.tendsto (l, v)
  have hcont' := continuous_snd.tendsto (l, v)
  have hb' : event b (flow s.glass 0 l b v) ∉ D.wedge := by
    rw [hflow.flow_change hflow']
    exact hb
  have hc := (hflow.change hflow').reg.continuousAt.tendsto.comp
    (hcont.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hcont'))
  have hb'' := tendsto_event (t := b) tendsto_const_nhds hc
  filter_upwards [hcont (Ioo_mem_nhds hal (lt_trans hlt htb)),
    (tendsto_event hcont hcont').eventually (eventually_eventually_nhds.mpr hz),
    hb'' (hd.sound.isClosed_wedge.isOpen_compl.mem_nhds hb'),
    (tendsto_const_nhds.prodMk_nhds tendsto_id) hl] with w ht hz hb hw
  refine ⟨ht, ?_, hz, I, path s.glass 1 w.1 w.2, ho.out hia hib, ?_, hb, hw⟩
  · suffices D.rel (event w.1 w.2) ≠ 0 from sub_ne_zero.mp this
    exact (fun e => hz.self_of_nhds (e.symm ▸ mem_of_mem_nhds hO))
  · simp [Ray.momentum, path, finger, event]

lemma positions (hd : s.Deck D) (a b : ℝ)
    (he : s.Query R p₀ → ∀ᶠ p in 𝓝 p₀, Early s U p)
    (hh : H ∈ 𝓝 (X.cons 1 0)) {O : Set (X 3)} (ho : O ∈ 𝓝 0) :
    ∃ N ≥ 0, ∀ᶠ p in 𝓝 p₀, s.Query R p₀ →
      Position s R N U a b H {x | D.rel x ∉ O} p := by
  by_cases hp : s.Query R p₀
  swap
  · exact ⟨0, le_rfl, .of_forall (fun _ h => (hp h).elim)⟩
  suffices ∀ᶠ z : Port × ℤ in 𝓝 p₀ ×ˢ atTop,
      Late s a b H {x | D.rel x ∉ O} (z.1.shift (z.2*s.L)) by
    obtain ⟨_, hv, _, hj, h⟩ := mem_prod_iff.mp this
    obtain ⟨N, hn⟩ := mem_atTop_sets.mp hj
    refine ⟨max 0 N, le_max_left .., ?_⟩
    filter_upwards [hp.near, he hp, hv] with p hp he hv
    exact fun _ => ⟨hp, he, fun n hm =>
      h (a := (p, n)) ⟨hv, hn n ((le_max_right ..).trans hm)⟩⟩
  apply eventually_of_follows
  intro z hz
  have hc : Cv z.1.time p₀.time := tendsto_pi_nhds.mp hz.fst.fst_nhds 0
  have ht : Ev (b ≤ (z.1.shift (z.2*s.L)).time) :=
    (hc.add_atTop (Aerial.grows hp hz.snd)) (eventually_ge_atTop b)
  apply ht.and
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hm => ?_
  obtain ⟨_, _, hu⟩ := exists_cv_mem isCompact_Icc hm
  obtain ⟨h₁, h₂⟩ := Tap.late (p := z.1) ⟨hd, hp, hz.fst⟩
    ((hm.and ht).mono fun h => h.1.2.trans h.2) hz.snd hu
  exact ((h₁.ev ho).mono not_not.mpr).and (h₂.ev hh)

/-- Early and late WKB contradiction window before an axis exit:
approaching a transverse axis event, eventually one can launch in a
whole neighborhood of the given ray, and have microlocal silence for

* bass, and
* if `p₀` is a valid query, alto and twilight (with one uniform lower
  threshold on the delay).

Launch with the full future ray momentum. -/
public theorem channel (hd : s.Deck D)
    (hf : s.Fading D R η) (he : 0 < η) (p₀ : Port)
    {t : ℝ} {z : Phase 3}
    (hg : Ray.Good s.glass 0 t z)
    (hx : z.1 = focus)
    (ht : Ray.momentum s.glass 0 t z 0 ≠ 0) :
    ∀ᶠ l in 𝓝[<] t, ∃ N,
      Channel s η (s.Query R p₀) N p₀ l (flow s.glass 0 t l z) := by
  have hν : (finger s.glass 1 t z).2 0 ≠ 0 := by simpa [finger] using! ht
  obtain ⟨_, hu, _, hh, hw, hm⟩ :=
    window hd R p₀ (by simpa [finger, event]) hν
  filter_upwards [slots hd hg hx hν hu]
  rintro l ⟨a, b, _, ho, hs⟩
  obtain ⟨N, hz, hp⟩ := positions hd a b hm hh ho
  refine ⟨N, ?_⟩
  exact ((eventually_eventually_nhds.mpr hp).prod_mk hs).mono
    (fun _ h => tune hd hf he hw h.2 hz (fun hm => h.1.mono (fun _ hp => hp hm)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song
