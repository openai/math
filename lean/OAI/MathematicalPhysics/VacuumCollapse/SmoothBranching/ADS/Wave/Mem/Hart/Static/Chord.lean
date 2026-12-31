module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Station

/-!
# Coercivity with matched-moment exclusions

Reflecting proof (ADS hmem). Parts:
- Tone: Exchange kernels and longitude amplitudes
- Dip: Dipole contribution of the main pair
- Score: Coercive doubled score and primary-pair specialization
- Wave: Longitude modes in the Galerkin problem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame OClear ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Tone — Exchange kernels and longitude amplitudes

Reflecting proof, ADS hmem. Internal tools for Static (unmodulated
chamber). Both transverse row and its stress law involve single modes
and pairs of modes. We develop:

* Growth estimates using positivity of integration.
* Specialization to pairs of species: `send` is the cross forcing
  (without mass); `kick` will be its amplitude.
* One-angle L² control via point-source cancellation at charge zero.
* Representation of pairs of modes by a pair `Duo` of amplitudes.
-/

section Tone

open scoped Backing
open Ultra
variable [Zoom]

/-! ### Integrating asymptotics -/

section
variable [Backing] {b : Budget} {A X : Type} [Reps A X]
  {μ : MeasureZ A} [μ.Pos] {f g : A → K} {F : A → KC}

omit [Backing] in
theorem little_le {x y : K} (h : x ≺ₖ₀[b] y) (hy : 0 ≤ y) : |x| ≤ y := by
  by_contra! e
  have : x ≠ 0 := abs_pos.mp (hy.trans_lt e)
  kgrow [h, e, this, hy]

theorem integrate_little (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (nn : ∀ x, 0 ≤ g x) (h : ∀ x, f x ≺ₖ₀[b] g x) :
    integralZ μ f ≺ₖ₀[b] integralZ μ g := by
  let a := integralZ μ f
  let d := integralZ μ g
  have imp (c : K) (hc : c ≲ₖ[b] 1) : c * a ≤ d := by
    unfold a
    rw [← integralZ_const_mul]
    refine integralZ_mono (hf.const_smul c) hg fun x _ =>
      (le_abs_self _).trans (little_le (b := b) ?_ (nn x))
    otame [hc, h x]
  by_contra e
  have nz : a ≠ 0 := by otame [e]
  have : d ≤ 0 := by
    have v := imp (2*d/a) (by otame [e])
    rw [div_mul_cancel₀ _ nz] at v
    linarith
  exact nz (by linarith [imp 1 (by otame []), imp (-1) (by otame [])])

theorem integrate_bound (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (nn : ∀ x, 0 ≤ g x) (h : ∀ x, f x ≲ₖ g x) :
    integralZ μ f ≲ₖ integralZ μ g := by
  let a := integralZ μ f
  let d := integralZ μ g
  have imp (c : K) (hc : c ≺ₖ 1) : c * a ≺ₖ₀ d := by
    unfold a
    rw [← integralZ_const_mul]
    refine integrate_little (hf.const_smul c) hg nn fun x => ?_
    otame [h x, hc]
  by_contra e
  have s := imp (d/a) (by otame [e])
  otame [s, e, imp slipRoot slipRoot_tiny, slipRoot_pos.ne']

omit [Backing] [μ.Pos] in
theorem integ_abs (hf : IntegrableZ F μ) : IntegrableZ (fun x => (F x).abs) μ :=
  hf.comp (g := fun z => z.abs) (by oclear) KC.abs_zero

theorem integrate_littleC (hf : IntegrableZ F μ) (hg : IntegrableZ g μ)
    (nn : ∀ x, 0 ≤ g x) (h : ∀ x, (F x).abs ≺ₖ₀[b] g x) :
    (integralZ μ F).abs ≺ₖ₀[b] integralZ μ g := by
  otame [norm_integralZ_le_integralZ_norm hf, integrate_little (integ_abs hf) hg nn h]

theorem integrate_boundC (hf : IntegrableZ F μ) (hg : IntegrableZ g μ)
    (nn : ∀ x, 0 ≤ g x) (h : ∀ x, (F x).abs ≲ₖ g x) :
    (integralZ μ F).abs ≲ₖ integralZ μ g := by
  otame [norm_integralZ_le_integralZ_norm hf, integrate_bound (integ_abs hf) hg nn h]

theorem circle_little {f : K → K} (lf : Lifts f) {d : K} (h : ∀ x, f x ≺ₖ₀[b] d) :
    integralZ circleZ f ≺ₖ₀[b] d := by
  have v := integrate_little (lf.integrableZ circleZ) (.const _ |d|)
    (fun _ => abs_nonneg _) (b := b) (fun x => by otame [h x])
  rw [integralZ_const, circleZ_mass, one_smul] at v
  otame [v]

end

def rms (f : K → K) : K :=
  K.sqrt (∫ᶻ x, f x ^ 2 ∂circleZ)

theorem rms_nn (f) : 0 ≤ rms f := K.sqrt_nonneg _

section
variable [Backing] {f g : K → K} {v : Orbital}

theorem rms_sq (lf : Lifts f) : rms f ^ 2 = ∫ᶻ x, f x ^ 2 ∂circleZ :=
  K.sq_sqrt <| integralZ_nonneg (Lifts.integrableZ (by oclear) _) (fun _ _ => sq_nonneg _)

theorem rms_mul (lf : Lifts f) (lg : Lifts g) :
    |∫ᶻ x, f x * g x ∂circleZ| ≤ rms f * rms g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nn _) (rms_nn _))
  rw [sq_abs, mul_pow, rms_sq lf, rms_sq lg]
  exact integralZ_mul_sq_le (lf.integrableZ _) (lg.integrableZ _)

theorem rms_bound (lf : Lifts f) :
    integralZ circleZ f ≲ₖ rms f := by
  have v := rms_mul lf (LiftsOn.const 1)
  have e : rms (fun _ => 1) = 1 := by
    rw [rms, integralZ_const, circleZ_mass, one_smul, one_pow, K.sqrt_one]
  simp only [mul_one, e] at v
  otame [v]

theorem lifts_size (hv : SoftZ v) :
    Lifts (fun x => qSize (x/2) v) :=
  (lifts_qSize hv).comp (f := fun x => x/2) (by oclear [two_ne_zero (α := K)]) (Set.mapsTo_univ ..)

theorem rms_size (hv : SoftZ v) :
    rms (fun x => qSize (x/2) v) ≲ₖ knorm2 v := by
  have l := lifts_size hv
  have l' : Lifts (fun x => qSize (x/2) v ^ 2) := by oclear
  have sq := rms_sq l'
  simp_rw [← pow_mul] at sq
  have t := integralZ_qSize_four_half hv (σ := 1) (by norm_num)
  simp only [one_mul] at t
  norm_num at sq
  otame [rms_bound l', sq, rms_sq l, t]

theorem int_size (hv : SoftZ v) :
    (∫ᶻ x, qSize (x/2) v ∂circleZ) ≲ₖ knorm2 v :=
  (rms_bound (lifts_size hv)).trans (rms_size hv)

end

/-! ### Doubled amplitudes -/

structure Duo where
  plus : Orbital
  minus : Orbital

namespace Duo

def swap (a : Duo) : Duo := ⟨a.minus, a.plus⟩
theorem swap_swap (a : Duo) : a.swap.swap = a := rfl

def unison (v : Orbital) : Duo := ⟨v, v⟩

def wave (a : Duo) (k ψ : K) : Orbital :=
  KC.phase (k * ψ) • a.plus + KC.phase (-k * ψ) • a.minus

def sq (a : Duo) : K := knorm2 a.plus ^ 2 + knorm2 a.minus ^ 2

theorem sq_nonneg (a : Duo) : 0 ≤ a.sq := by unfold sq; positivity

structure SpanD (a : Duo) : Prop where
  plus : Ceil a.plus
  minus : Ceil a.minus

structure Free (a : Duo) (V : Orbital) : Prop extends a.SpanD where
  tangent : kip2 V a.plus = 0
  tangent' : kip2 V a.minus = 0

theorem SpanD.swap {a : Duo} (h : a.SpanD) : a.swap.SpanD := ⟨h.minus, h.plus⟩

theorem Free.swap {a : Duo} {V} (h : a.Free V) : a.swap.Free V :=
  ⟨h.toSpanD.swap, h.tangent', h.tangent⟩

end Duo

/-! ### Exchange -/

/-- Receiving width, source width, source ruling sign (opposite to the
receiver's). With positive angle convention, retarded source longitude
is `ψ + σ x`. -/
structure Lane where
  s : K
  t : K
  σ : K

namespace Lane
variable (l : Lane)

structure OK : Prop where
  s : l.s ≠ 0
  t : l.t ≠ 0
  sign : l.σ ^ 2 = 1
  price : Price 0 (l.s / l.t)

def tap (U V : Orbital) (x : K) (a : Duo) : Orbital :=
  logTrap l.s l.t (x/2) a.plus V U + logTrap l.s l.t (x/2) V a.minus U

def send (U V : Orbital) (v : K → Orbital) (ψ : K) : Orbital :=
  oint circleZ fun x =>
    (1 - K.cos x) • l.tap U V x (.unison (v (ψ + l.σ * x)))

def kick (U V : Orbital) (k : K) (a : Duo) : Orbital :=
  oint circleZ fun x =>
    KC.phase (k * (l.σ * x)) • (1 - K.cos x) • l.tap U V x a

def kicks (U V : Orbital) (k : K) (a : Duo) : Duo :=
  ⟨l.kick U V k a, l.kick U V (-k) a.swap⟩

theorem tap_wave (U V : Orbital) (x k ψ : K) (a : Duo) :
    l.tap U V x (.unison (a.wave k ψ)) =
      KC.phase (k * ψ) • l.tap U V x a + KC.phase (-k * ψ) • l.tap U V x a.swap := by
  simp only [tap, Duo.unison, Duo.swap, Duo.wave, ← logTrapβ_nil, logTrapβ_add_w,
    logTrapβ_add_v, logTrapβ_smul_w, logTrapβ_smul_v, smul_add, neg_mul, KC.conj_phase, neg_neg]
  abel

theorem send_wave (U V : Orbital) (k : K) (a : Duo) :
    l.send U V (a.wave k) = (l.kicks U V k a).wave k := by
  funext ψ
  simp only [send, tap_wave, kicks, kick]
  rw [Duo.wave, ← oint_csmul, ← oint_csmul, ← oint_add]
  refine oint_congr fun x _ => ?_
  rw [smul_add, smul_comm (1 - _), smul_comm (1 - _)]
  simp only [mul_add, KC.phase_add, mul_smul]

namespace OK

variable [Backing] {l} {U V : Orbital} {v : K → Orbital} {a : Duo}

theorem clear_send (h : l.OK) (hu : Ceil U) (hv : Ceil V)
    (cv : Clear 10 v) : Clear 10 (l.send U V v) := by
  unfold send tap
  dsimp only [Duo.unison]
  oclear [band_ceiling hu, band_ceiling hv, h.price, h.s, h.t, two_ne_zero (α := K)]
  norm_num

theorem clear_tap (h : l.OK) (hu : Ceil U) (hv : Ceil V) (ha : a.SpanD) :
    Clear 10 (fun x => l.tap U V x a) := by
  unfold tap
  oclear [band_ceiling hu, band_ceiling hv, band_ceiling ha.plus, band_ceiling ha.minus,
    h.price, h.s, h.t, two_ne_zero (α := K)]
  norm_num

theorem clear_tap_send (h : l.OK) (hu : Ceil U) (hv : Ceil V) (cv : Clear 10 v) (ψ) :
    Clear 10 (fun x => l.tap U V x (.unison (v (ψ + l.σ * x)))) := by
  unfold tap
  dsimp only [Duo.unison]
  oclear [band_ceiling hu, band_ceiling hv, h.price, h.s, h.t, two_ne_zero (α := K)]
  norm_num

theorem kip_send (h : l.OK) (hu : Ceil U) (hv : Ceil V) (cv : Clear 10 v) {z}
    (hz : SoftZ z) (ψ) :
    kip2 z (l.send U V v ψ) = ∫ᶻ x, (1 - K.cos x) •
      kip2 z (l.tap U V x (.unison (v (ψ + l.σ * x)))) ∂circleZ := by
  rw [send, ClearOn.kip2_oint (p := 10) _ hz.lifts]
  · simp only [kip2_real_right]
  · oclear [h.clear_tap_send hu hv cv ψ]

theorem kip_kick (h : l.OK) (hu : Ceil U) (hv : Ceil V) (ha : a.SpanD) {z}
    (hz : SoftZ z) (k) :
    kip2 z (l.kick U V k a) = ∫ᶻ x, (1 - K.cos x) •
      (KC.phase (k * (l.σ * x)) * kip2 z (l.tap U V x a)) ∂circleZ := by
  rw [kick, ClearOn.kip2_oint (p := 10) _ hz.lifts]
  · simp only [kip2_smul_right, kip2_real_right, mul_smul_comm]
  · oclear [h.clear_tap hu hv ha]

/-! #### One-angle charge bounds

For these estimates return to a single amplitude (the two inputs coincide).
-/

variable {w z : Orbital}

theorem soft_tap (h : l.OK) (hu : SoftZ U) (hv : SoftZ V) (hw : SoftZ w) (x) :
    SoftZ (l.tap U V x (.unison w)) :=
  soft_add (soft_logTrapβ hw hv hu h.s h.t [] _) (soft_logTrapβ hv hw hu h.s h.t [] _)

omit [Backing] in
theorem kip_tap {a : Duo} (ta : kip2 V a.plus = 0) (ta' : kip2 V a.minus = 0) (l : Lane)
    (U : Orbital) (x) (z) :
    kip2 z (l.tap U V x a) =
      qError [] l.s l.t (x/2) a.plus V U z + qError [] l.s l.t (x/2) V a.minus U z := by
  have : kip2 a.minus V = 0 := by rw [← kip2_conj_symm, ta', map_zero]
  simp only [tap, kip2_add_right, qError, ta, this, zero_mul, sub_zero, logTrapβ_nil]

theorem tap_fee (h : l.OK) (hu : SoftZ U) (hv : SoftZ V)
    (hw : SoftZ w) (t : kip2 V w = 0) (x) :
    knorm2 (l.tap U V x (.unison w)) ≲ₖ
      qFee (l.t / l.s) * sob 2 U * sob 2 V * knorm2 w := by
  let z := l.tap U V x (.unison w)
  change knorm2 z ≲ₖ _
  have hz : SoftZ z := h.soft_tap hu hv hw x
  have sq := ip_sq hz
  rw [kip_tap (a := .unison w) t t] at sq
  dsimp only [Duo.unison] at sq
  have f := abs_qError_smooth hw hv hu hz h.s h.t (d := []) (by simp) 0 2 (by decide) (x/2)
  have g := abs_qError_smooth hv hw hu hz h.s h.t (d := []) (by simp) 2 0 (by decide) (x/2)
  norm_num at f g
  otame [sq, f, g]

theorem tap_twin (h : l.OK) (hu : SoftZ U) (hv : SoftZ V)
    (hw : SoftZ w) (t : kip2 V w = 0) (tw : QTwin w V)
    (hz : SoftZ z) (x) :
    (kip2 z (l.tap U V x (.unison w))).abs ≲ₖ
      qDipFee (l.t / l.s) * sob 2 U * sob 2 V * knorm2 w * qSize (x/2) z := by
  have tw' : QTwin V w := let ⟨_, c, w', v'⟩ := tw; ⟨_, c, v', w'⟩
  have f := abs_qError_twin hw hv hu hz h.s h.t tw (d := []) (by simp) 0 2 (by decide) (x/2)
  have g := abs_qError_twin hv hw hu hz h.s h.t tw' (d := []) (by simp) 2 0 (by decide) (x/2)
  norm_num at f g
  rw [kip_tap (a := .unison w) t t]
  dsimp only [Duo.unison]
  otame [f, g]

theorem send_sample (h : l.OK) (hu : Ceil U) (hv : Ceil V) (cv : Clear 10 v)
    (ψ) (j) : ∃ x, sob j (l.send U V v ψ) ≲ₖ sob j (l.tap U V x (.unison (v (ψ + l.σ*x)))) := by
  have b := h.clear_tap_send hu hv cv ψ
  have e : ClearOn 10
      (fun x => (1 - K.cos x) • l.tap U V x (.unison (v (ψ + l.σ*x)))) circleZ.set := by
    oclear [b.mono (Set.subset_univ circleZ.set)]
  obtain ⟨x, _, le⟩ := sob_oint_sample e j
  refine ⟨x, ?_⟩
  unfold send
  otame [le, (b.band x trivial).softZ]

theorem soft_send (h : l.OK) (hu : Ceil U) (hv : Ceil V) (cv : Clear 10 v) (ψ) :
    SoftZ (l.send U V v ψ) :=
  ((h.clear_send hu hv cv).band ψ trivial).softZ

theorem send_fee (h : l.OK) (hu : Ceil U) (hv : Ceil V) (cv : Clear 10 v)
    (tv : ∀ ψ, kip2 V (v ψ) = 0) (ψ) :
    ∃ θ, knorm2 (l.send U V v ψ) ≲ₖ
      qFee (l.t / l.s) * sob 2 U * sob 2 V * knorm2 (v θ) := by
  obtain ⟨x, e⟩ := h.send_sample hu hv cv ψ 0
  have sz := (cv.band (ψ + l.σ*x) trivial).softZ
  refine ⟨ψ + l.σ*x, ?_⟩
  otame [e, h.tap_fee hu.soft hv.soft sz (tv _) x, h.soft_send hu hv cv ψ,
    h.soft_tap hu.soft hv.soft sz x]

end OK
end Lane

variable [Backing]

theorem circle_signed {f : K → K} (pf : PeriodicAngle f) (lf : Lifts f)
    {σ : K} (hs : σ ^ 2 = 1) (ψ) :
    (∫ᶻ x, f (ψ + σ*x) ∂circleZ) = integralZ circleZ f := by
  simp_rw [add_comm ψ]
  rw [← circleZ_translate ψ pf lf]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_one_mul]
    exact circleZ_neg (pf.translate ψ) (by oclear)

def size (v : K → Orbital) : K := rms fun ψ => knorm2 (v ψ)

namespace Lane.OK

variable {l : Lane} {U V : Orbital} {v : K → Orbital}

/-- In the centered estimate either fee can be used. -/
theorem size_fee (h : l.OK) (hu : Ceil U) (hv : Ceil V) (cv : Clear 10 v)
    (tv : ∀ ψ, kip2 V (v ψ) = 0) (pv : PeriodicAngle v)
    (tw : ∀ ψ, QTwin (v ψ) V) {f}
    (hf : f = qFee (l.t/l.s) ∨ f = qDipFee (l.t/l.s)) (ψ) {z} (hz : Ceil z) :
    (kip2 z (l.send U V v ψ)).abs ≲ₖ f * sob 2 U * sob 2 V * size v * knorm2 z := by
  let m (x) := knorm2 (v (ψ + l.σ*x))
  have lm : Lifts m := by unfold m; oclear (width := 10)
  have rmsm : rms m = size v :=
    congrArg K.sqrt (circle_signed (f := fun θ => knorm2 (v θ) ^ 2)
      (by intro x k hk; simp only [pv x hk]) (by oclear (width := 10)) h.sign ψ)
  have lz := lifts_size hz.soft
  rw [h.kip_send hu hv cv hz.soft]
  refine KBound.trans (integrate_boundC
    (g := fun x => |f * sob 2 U * sob 2 V| * (m x * qSize (x/2) z))
    (Lifts.integrableZ ?_ _) (Lifts.integrableZ ?_ _) ?_ ?_) ?_
  · oclear (width := 10) [band_ceiling hz, h.clear_tap_send hu hv cv ψ]
  · oclear
  · exact fun x => mul_nonneg (abs_nonneg _) (mul_nonneg (knorm2_nonneg _) (qSize_nonneg ..))
  · intro x
    have hw := (cv.band (ψ + l.σ*x) trivial).softZ
    rcases hf with rfl | rfl
    · otame [h.tap_fee hu.soft hv.soft hw (tv _) x, h.soft_tap hu.soft hv.soft hw x,
        knorm2_le_qSize (x/2) z]
    · otame [h.tap_twin hu.soft hv.soft hw (tv _) (tw _) hz.soft x]
  · rw [integralZ_const_mul]
    otame [rms_mul lm lz, rmsm, rms_size hz.soft]

end Lane.OK

end Tone

/-!
## Dip — Dipole contribution of the main pair

Reflecting proof, ADS hmem, Static. Estimate the interaction between
a pair of Fourier amplitudes on the narrow species and a tester on
the broad species. The key gain, from the point-trap relaxation
bound, is on removing matched displacements of the narrow state.

* `Loose` is an approximate version of removing these moments, with
  allowed errors infinitesimal against an ambient scale M.
* Replace by exact unmatched moments, retaining the direct-cost estimate.
* The dipole replacement uses an L² estimate in angular quadrature
  for errors (via the L⁴ estimate).
-/

section Dip

open Point hiding step
open scoped Backing
variable [Zoom]

namespace Duo
variable (a : Duo) (v : Orbital)

def y : Vec := fun j => LinkedPair.moment (yOp j v) a.plus a.minus
def p : Vec := fun j => LinkedPair.moment (pOp j v) a.plus a.minus
def ray (k : K) := displace k (a.y v) (a.p v)

/-- Approximate removal. We will take k nonnegative. -/
structure Loose (k M : K) : Prop where
  zero : k = 0 → ∀ j, (a.y v j).abs ≺ₖ₀ M ∧ (a.p v j).abs ≺ₖ₀ M
  one : k = 1 → ∀ j, (a.y v j - KC.I * a.p v j).abs ≺ₖ₀ M

def pair (b : Duo) : K := (kip2 a.plus b.plus).re + (kip2 a.minus b.minus).re

theorem sq_swap : a.swap.sq = a.sq := add_comm _ _

theorem y_swap (j) : a.swap.y v j = conj (a.y v j) := by
  rw [y, y, LinkedPair.moment, LinkedPair.moment, map_add, kip2_conj_symm, kip2_conj_symm]
  exact add_comm ..

theorem p_swap (j) : a.swap.p v j = conj (a.p v j) := by
  rw [p, p, LinkedPair.moment, LinkedPair.moment, map_add, kip2_conj_symm, kip2_conj_symm]
  exact add_comm ..

theorem ray_swap (k x j) : a.swap.ray v (-k) x j = conj (a.ray v k x j) := by
  simp only [ray, displace, y_swap, p_swap, KC.smul_def, neg_mul, map_mul, map_sub,
    KC.conj_phase, KC.conj_ofK]

theorem adjust {k M} (h : a.Loose v k M) :
    ∃ y p, Unmatched k y p ∧ ∀ j,
      (y j - a.y v j).abs ≺ₖ₀ M ∧ (p j - a.p v j).abs ≺ₖ₀ M := by
  by_cases h0 : k = 0
  · refine ⟨0, 0, ⟨by simp, by simp⟩, fun j => ?_⟩
    simpa only [Pi.zero_apply, zero_sub, KC.abs_neg] using h.zero h0 j
  by_cases h1 : k = 1
  · refine ⟨fun j => KC.I * a.p v j, a.p v, ⟨by simp [h0], fun _ j => ?_⟩, fun j => ?_⟩
    · exact sub_self _
    · rw [← neg_sub (a.y v j), KC.abs_neg, sub_self, KC.abs_zero]
      exact ⟨h.one h1 _, KLittle.zero⟩
  · exact ⟨a.y v, a.p v, ⟨by simp [h0], by simp [h1]⟩, by
      intro j; rw [sub_self, sub_self, KC.abs_zero]; exact ⟨KLittle.zero, KLittle.zero⟩⟩

end Duo

/-! ### Quadrature displacement -/

theorem conj_moment (θ i w v) : conj (qMoment θ i w v) = qMoment θ i v w := by
  simp only [qMoment, conj_integralZ, KC.smul_def, qCross, map_mul, KC.conj_ofK,
    starRingEnd_self_apply]
  refine integralZ_congr fun y _ => ?_
  rw [mul_comm (qRot _ _ y)]

theorem moment_sub (θ i A B w) :
    qMoment θ i (A - B) w = qMoment θ i A w - qMoment θ i B w := by
  simp only [qMoment, qCross, qRot_sub_state, Pi.sub_apply, mul_sub, smul_sub, integralZ_sub]

theorem rot_moment [Backing] {v w : Orbital} (hv : SoftZ v) (hw : SoftZ w) (θ i) :
    qMoment θ i v w = K.cos θ • kip2 w (yOp i v) - K.sin θ • kip2 w (pOp i v) := by
  have e : qMoment θ i v w = kip2 (qRot (-θ) w) (yOp i (qRot (-θ) v)) := by
    simp only [kip2_kc, yOp, mul_smul_comm, qMoment, qCross]
  rw [e]
  rw [← kip2_qRot_right hw (soft_yOp i (soft_qRot hv (-θ))) θ, qRot_yOp i hv,
    kip2_sub_right, kip2_real_right, kip2_real_right]

variable [Backing] {U V : Orbital} {a : Duo} {k M : K}

theorem Duo.ray_moment (ha : a.SpanD) (hv : SoftZ V) (k x j) :
    a.ray V k x j = KC.phase (k * x) *
      (conj (qMoment (x/2) j V a.plus) + qMoment (x/2) j V a.minus) := by
  rw [rot_moment hv ha.plus.soft, rot_moment hv ha.minus.soft]
  simp only [ray, displace, y, p, LinkedPair.moment, smul_add, KC.smul_def, map_sub,
    map_mul, KC.conj_ofK, kip2_conj_symm]
  ring

theorem Duo.ray_bound (ha : a.SpanD) (hv : SoftZ V) (sa : a.sq ≲ₖ M ^ 2) (k x j) :
    (a.ray V k x j).abs ≲ₖ sob 1 V * M := by
  unfold sq at sa
  rw [ray_moment ha hv]
  otame [sa, abs_qMoment hv ha.plus.soft (x/2) j, abs_qMoment hv ha.minus.soft (x/2) j]

theorem Duo.ray_sub (ha : a.SpanD) (hu : SoftZ U) (hv : SoftZ V) (k x j) :
    a.ray (U - V) k x j = a.ray U k x j - a.ray V k x j := by
  rw [ray_moment ha (soft_sub hu hv), ray_moment ha hu, ray_moment ha hv, moment_sub,
    moment_sub, map_sub]
  ring

omit [Backing] in
theorem lift_displace (k y p j) : Lifts (fun x => displace k y p x j) := by
  unfold displace
  oclear [two_ne_zero (α := K)]

omit [Backing] in
theorem diff_abs (z w : KC) : z.abs - w.abs ≲ₖ (z-w).abs := by
  apply KBound.of_abs_le
  refine (abs_sub_le_iff.mpr ⟨?_, ?_⟩).trans (le_abs_self _)
  · have h := KC.abs_add_le (z-w) w
    rwa [sub_add_cancel, ← sub_le_iff_le_add] at h
  · have h := KC.abs_add_le (-(z-w)) z
    rwa [KC.abs_neg, neg_sub, sub_add_cancel, ← sub_le_iff_le_add] at h

theorem direct_close {R S : K → Vec}
    (l : ∀ j, Lifts (fun x => R x j)) (m : ∀ j, Lifts (fun x => S x j))
    (b : ∀ x j, (S x j).abs ≲ₖ M)
    (e : ∀ x j, (R x j - S x j).abs ≺ₖ₀ M) :
    direct R - direct S ≺ₖ₀ M^2 := by
  unfold direct
  rw [← integralZ_sub]
  apply circle_little
  · unfold focus
    oclear (width := 0) [Spectral.tame.band, two_ne_zero (α := K)]
  · intro x
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have bfoc : (1-K.cos x) * focus (x/2) ≲ₖ 1 := by
      unfold focus
      have pi : K.pi ≲ₖ 1 := by kgrow []
      otame [pi, Apex.peak.origin (-(x/2))]
    rw [Finset.mul_sum]
    refine KLittle.sum fun j _ => ?_
    rw [sq_sub_sq]
    otame [diff_abs (R x j) (S x j), b x j, e x j, bfoc]

/-- Obtain an exact unmatched ray, keeping cost control. -/
theorem Duo.Loose.find (lo : a.Loose V k M) (vg : GoodShape .narrow V)
    (ha : a.SpanD) (sa : a.sq ≲ₖ M^2) :
    ∃ y p E, Unmatched k y p ∧ E ≺ₖ₀ M^2 ∧
      direct (displace k y p) ≤ gap * a.sq + E ∧
      ∀ x j, (displace k y p x j - a.ray V k x j).abs ≺ₖ₀ M := by
  obtain ⟨y, p, u, yp⟩ := a.adjust V lo
  have e x j : (displace k y p x j - a.ray V k x j).abs ≺ₖ₀ M := by
    rw [Duo.ray, displace, displace, ← mul_sub, sub_sub_sub_comm, ← smul_sub, ← smul_sub]
    otame [(yp j).1, (yp j).2]
  let S := squeezed
  have hs : GoodShape .narrow S := Species.template_good _
  refine ⟨y, p, direct (displace k y p) - direct (a.ray S k), u,
    direct_close (S := a.ray S k) (lift_displace _ _ _) (lift_displace _ _ _) ?_ ?_, ?_, e⟩
  · intro x j
    otame [ray_bound ha hs.soft sa k x j, hs.sob_bound 1]
  · intro x j
    rw [← sub_add_sub_cancel _ (a.ray V k x j), ← ray_sub ha vg.soft hs.soft]
    have : sob 1 (V - S) ≺ₖ 1 := vg.approx 1
    otame [e x j, ray_bound ha (soft_sub vg.soft hs.soft) sa k x j, this]
  · have d : direct (a.ray S k) ≤ gap * a.sq := Apex.peak.direct_le ha.plus.soft ha.minus.soft k
    linarith

theorem grad_sub (hu : SoftZ U) (hv : SoftZ V) (i) :
    gradPair i (U - V) = gradPair i U - gradPair i V := by
  have e : (fun y => difZ (U - V) y i) =
      (fun y => difZ U y i) - (fun y => difZ V y i) := by
    funext y
    exact (hu.holAt y).difZ_sub (hv.holAt y) i
  simp only [gradPair, ← logPairLinear_apply, e, map_sub]
  abel

variable {z : Orbital}

theorem dip_sub (hu : SoftZ U) (hv : SoftZ V) (hz : SoftZ z) (θ j) :
    qDip θ j (U - V) z = qDip θ j U z - qDip θ j V z := by
  have e : qCross θ (U - V) z = qCross θ U z - qCross θ V z := by
    funext y
    simp only [qCross, qRot_sub_state, Pi.sub_apply, mul_sub]
  rw [qDip, e]
  exact grad_sub (soft_qCross hu hz _) (soft_qCross hv hz _) _

/-! ### Approximating exchange -/

structure Opening (l : Lane) (r : K) (U V : Orbital) : Prop extends l.OK where
  ug : GoodShape .broad U
  vg : GoodShape .narrow V
  forward : l.σ = 1
  ratio : l.t / l.s = r
  small : r ≺ₖ 1

namespace Opening
variable {r : K} {l : Lane} {R : K → Vec}

theorem tap_actual (h : Opening l r U V) (fr : a.Free V) (sa : a.sq ≲ₖ M^2)
    (hz : SoftZ z) (k x) :
    (KC.phase (k*x) * kip2 z (l.tap U V x a) +
      r • ∑ j, a.ray V k x j * qDip (x/2) j U z).abs ≺ₖ₀ r * M * qSize (x/2) z := by
  have hu := h.ug.soft
  have hv := h.vg.soft
  have plus := abs_qError_dip fr.plus.soft hv hu hz h.s h.t 0 2 (by decide) (x/2)
  have minus := abs_qError_dip hv fr.minus.soft hu hz h.s h.t 2 0 (by decide) (x/2)
  rw [h.ratio] at plus minus
  simp_rw [Duo.ray_moment fr.toSpanD hv, conj_moment, mul_assoc, add_mul,
    mul_comm (qMoment ..), ← Finset.mul_sum]
  rw [← mul_smul_comm, ← mul_add, Finset.sum_add_distrib, smul_add,
    Lane.OK.kip_tap fr.tangent fr.tangent', add_add_add_comm]
  unfold Duo.sq at sa
  have d : qDipFee r ≺ₖ₀ r := by unfold qDipFee; otame [h.small]
  otame [sa, plus, minus, h.ug.sob_bound 2, h.vg.sob_bound 2, d, fr.plus, fr.minus]

theorem tap_ray (h : Opening l r U V) (fr : a.Free V) (sa : a.sq ≲ₖ M^2)
    (hz : SoftZ z) (e : ∀ x j, (R x j - a.ray V k x j).abs ≺ₖ₀ M) (x) :
    (KC.phase (k*x) * kip2 z (l.tap U V x a) +
      r • ∑ j, R x j * qDip (x/2) j ground z).abs ≺ₖ₀ r * M * qSize (x/2) z := by
  let g := ground
  have gg : GoodShape .broad g := Species.template_good _
  have one j :
      (R x j * qDip (x/2) j g z - a.ray V k x j * qDip (x/2) j U z).abs ≺ₖ₀ M * qSize (x/2) z := by
    rw [← sub_sub_sub_cancel_right _ _ (a.ray V k x j * qDip (x/2) j g z)]
    rw [← sub_mul, ← mul_sub, ← dip_sub h.ug.soft gg.soft hz]
    have : sob 2 (U - g) ≺ₖ 1 := h.ug.approx 2
    otame [e x j, gg.sob_bound 2, abs_qDip gg.soft hz (x/2) j,
      abs_qDip (soft_sub h.ug.soft gg.soft) hz (x/2) j, this,
      Duo.ray_bound fr.toSpanD h.vg.soft sa k x j, h.vg.sob_bound 1]
  let d := ∑ j, a.ray V k x j * qDip (x/2) j U z
  have total : ((∑ j, R x j * qDip (x/2) j ground z) - d).abs ≺ₖ₀ M * qSize (x/2) z := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_two]
    otame [one 0, one 1]
  have act := h.tap_actual fr sa hz k x
  rw [← add_sub_cancel d (∑ j, _), smul_add, ← add_assoc]
  otame [act, total]

theorem kick_ray (h : Opening l r U V) (fr : a.Free V) (sa : a.sq ≲ₖ M^2)
    (hz : Ceil z) (e : ∀ x j, (R x j - a.ray V k x j).abs ≺ₖ₀ M)
    (lr : ∀ j, Lifts (fun x => R x j)) :
    (kip2 z (l.kick U V k a) + r • interaction R z).abs ≺ₖ₀ r * M * knorm2 z := by
  rw [h.kip_kick h.ug.gal h.vg.gal fr.toSpanD hz.soft, interaction,
    ← integralZ_smul, ← integralZ_add, h.forward]
  simp only [one_mul]
  refine KLittle.trans_bound (integrate_littleC (g := fun x => |r*M| * qSize (x/2) z)
    (Lifts.integrableZ ?_ _) (Lifts.integrableZ (by oclear [lifts_size hz.soft]) _)
    (fun x => mul_nonneg (abs_nonneg _) (qSize_nonneg ..)) ?_) ?_
  · have ld j : Lifts (fun x => qDip (x/2) j ground z) :=
      (lifts_qDip Spectral.soft hz.soft j).comp (f := fun x => x/2)
        (by oclear [two_ne_zero (α := K)]) (Set.mapsTo_univ ..)
    oclear (width := 10) [band_ceiling hz, h.clear_tap h.ug.gal h.vg.gal fr.toSpanD]
  · intro x
    rw [smul_comm r, ← smul_add]
    otame [h.tap_ray fr sa hz.soft e x]
  · rw [integralZ_const_mul]; otame [int_size hz.soft]

omit [Backing] in
private theorem absorb (X Y : K) (z : KC) (hx : 0 ≤ X) (hy : 0 ≤ Y) (r : K)
    (e : z.abs ^ 2 ≤ 0.45 * X * Y) :
    2 * (r * z.re) ≤ 19/20 * (r^2 * X) + 12/25 * Y := by
  have c : z.re ^ 2 ≤ z.abs ^ 2 := sq_le_sq.mpr ((KC.abs_re_le_abs z).trans (le_abs_self _))
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (c.trans e) (sq_nonneg r),
    mul_nonneg (mul_nonneg (sq_nonneg r) hx) hy, sq_nonneg (19/20 * (r^2*X) - 12/25 * Y)]

theorem relax (h : Opening l r U V) (hk : IntK k) (kn : 0 ≤ k) (fr : a.Free V)
    (sa : a.sq ≲ₖ M^2) (lo : a.Loose V k M)
    {b : Duo} (hb : b.SpanD) (sb : b.sq ≲ₖ (r*M)^2) :
    ∃ E : K, E ≺ₖ₀ (r*M)^2 ∧
      0 ≤ 2 * b.pair (l.kicks U V k a) + (19/20) * gap * r^2 * a.sq + (12/25) * b.sq + E := by
  obtain ⟨y, p, D, yp, small, d, e⟩ := lo.find h.vg fr.toSpanD sa
  let R := displace k y p
  let z := interaction R b.plus
  have plus := h.kick_ray fr sa hb.plus e (lift_displace _ _ _)
  have ec x j : (conj (R x j) - a.swap.ray V (-k) x j).abs ≺ₖ₀ M := by
    rw [a.ray_swap, ← map_sub]
    otame [e x j]
  have lc j : Lifts (fun x => conj (R x j)) := by
    have : Lifts (fun x => R x j) := lift_displace ..
    oclear
  have minus := h.kick_ray fr.swap (by rwa [Duo.sq_swap]) hb.minus ec lc
  rw [(Apex.peak.relax hk kn yp hb.minus.soft).1, smul_zero, add_zero] at minus
  have pair : b.pair (l.kicks U V k a) + r * z.re ≺ₖ₀ (r*M)^2 := by
    dsimp only [Duo.pair, Lane.kicks]
    rw [add_right_comm, ← KC.smul_re, ← KC.add_re]
    unfold Duo.sq at sb
    otame [plus, minus, sb]
  let X := gap * a.sq + |D|
  have hx : 0 ≤ X := add_nonneg (mul_nonneg Apex.peak.gap_pos.le a.sq_nonneg) (abs_nonneg _)
  have dx : direct R ≤ X := d.trans (by unfold X; gcongr; exact le_abs_self _)
  have es : z.abs ^ 2 ≤ 0.45 * X * b.sq := calc
    _ ≤ 0.45 * direct R * knorm2 b.plus ^ 2 := (Apex.peak.relax hk kn yp hb.plus.soft).2
    _ ≤ 0.45 * X * knorm2 b.plus ^ 2 := by gcongr
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨19/20 * r^2 * |D| - 2 * (b.pair (l.kicks U V k a) + r * z.re), ?_, ?_⟩
  · otame [small, pair]
  · have le := absorb X b.sq z hx b.sq_nonneg r es
    unfold X at le
    linarith only [le]

end Opening

end Dip

/-!
## Score — Coercive doubled score and primary-pair specialization

Reflecting proof, ADS hmem. The main pair in an unmodulated chamber,
at a single longitude frequency. This part handles the pair in the
primary chamber as well (the doublet). No real-wave conditions
are imposed on the amplitudes. The bound uses relaxation and requires
removing matched moments, even if there is no coincidence of widths.

As everywhere in the stationary argument we use the physical widths
(position scales after the oscillator convention); the displacement
bound is phrased in oscillator units. This matters since the narrow
trap has depth proportional to the *square of the width ratio*.
-/

section Score

open Point hiding step
open scoped Backing
variable [Zoom]

local notation "N" => Species.narrow
local notation "B" => Species.broad

def lane (p : Pairing) (i j : Species) : Lane := ⟨rad p i, rad p j, j.σ⟩

def hits (p : Pairing) (u : States) (k : K) (a : Duo) : Duo :=
  (lane p B N).kicks (u B 0) (u N 0) k a

def Duo.energy (a : Duo) (D : Op) : K :=
  score D a.plus + score D a.minus

def chord (P : Bool) (p : Pairing) (u : States) (k : K) (a b : Duo) : K :=
  mass p N * a.energy (p.diagonal P u N 0) + mass p B * b.energy (p.diagonal P u B 0) +
  2 * mass p N * mass p B * b.pair (hits p u k a)

/-- Squared size on amplitudes. -/
def costSq (p : Pairing) (a b : Duo) : K :=
  gap * p.ratio^2 * a.sq + b.sq

def looseScale (p : Pairing) (a b : Duo) : K :=
  K.sqrt (costSq p a b) / p.ratio

variable {P : Bool} {p : Pairing} {u : States} {a b : Duo} {i j : Species} {k : K}

theorem Duo.energy_swap (a : Duo) (D : Op) : a.swap.energy D = a.energy D := add_comm _ _

theorem chord_swap : chord P p u (-k) a.swap b.swap = chord P p u k a b := by
  have : b.swap.pair (hits p u (-k) a.swap) = b.pair (hits p u k a) := by
    simp only [Duo.pair, hits, Lane.kicks, neg_neg, Duo.swap_swap]
    exact add_comm _ _
  rw [chord, chord, Duo.energy_swap, Duo.energy_swap, this]

theorem costSq_swap : costSq p a.swap b.swap = costSq p a b := by
  rw [costSq, costSq, Duo.sq_swap, Duo.sq_swap]

variable [Backing]

theorem costSq_nn (p : Pairing) (a b) : 0 ≤ costSq p a b :=
  add_nonneg
    (mul_nonneg (mul_nonneg Apex.peak.gap_pos.le (sq_nonneg _)) a.sq_nonneg)
    b.sq_nonneg

namespace Full
variable (h : Full P p u)
include h

section
omit [Backing]

theorem lane_ok (hi : i ∈ active P) (hj : j ∈ active P) :
    (lane p i j).OK := by
  refine ⟨(h.rad_pos hi).ne', (h.rad_pos hj).ne', ?_, ?_⟩
  · cases e : j.side <;> simp [lane, Species.σ, e]
  · change Price 0 (rad p i / rad p j)
    kgrow [h.rad_exact hi, h.rad_exact hj]

theorem opens : Opening (lane p B N) p.ratio (u B 0) (u N 0) :=
  let n := narrow_active P
  let b := broad_active P
  ⟨h.lane_ok b n, h.good b, h.good n, rfl, rfl, h.S.ratio_tiny⟩

theorem mass_le (hi : i ∈ active P) : mass p i ≤ 1 := by
  rw [← h.total (!i.side)]
  apply Finset.single_le_sum (f := mass p) (fun _ hj => (h.mass_pos (opp_active hj)).le)
  exact Finset.mem_filter.mpr ⟨hi, by simp⟩

theorem mass_high (t) : (0.999:K) ≤ mass p (.main t) := by
  have g : mass p (.main t) - 1 ≺ₖ 1 := (h.S.mass_main t 0).trans_strict mu_tiny
  have : |mass p (.main t) - 1| ≤ 1/1000 := le_of_little (by kgrow [g]) (by norm_num)
  linarith only [(abs_le.mp this).1]

end

theorem ratio_sq (a b) :
    (p.ratio * looseScale p a b)^2 = costSq p a b := by
  rw [looseScale, mul_div_cancel₀ _ h.S.ratio_pos.ne']
  exact K.sq_sqrt (costSq_nn ..)

theorem cost_mist (a b) : costSq p a b ≐ₖ[mist] a.sq + b.sq := by
  rw [costSq]
  otame [Apex.peak.gap_pos, Apex.peak.gap_bound, h.S.ratio_mist,
    a.sq_nonneg, b.sq_nonneg]

private theorem diag_score (hi : i ∈ active P) (nc : i.cart = false)
    (f : a.Free (u i 0)) :
    0.994 * step i * tau p i * a.sq ≤ a.energy (p.diagonal P u i 0) := by
  unfold Duo.sq Duo.energy
  rw [mul_add, mul_comm _ (tau p i)]
  simp only [mul_assoc (tau p i)]
  exact add_le_add (h.score_lower hi f.plus (.all nc _) f.tangent)
    (h.score_lower hi f.minus (.all nc _) f.tangent')

omit h [Backing] in
private theorem slack {x y en eb c m n e : K}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mn : 0.999 ≤ m) (nn : 0.999 ≤ n) (mh : m ≤ 1) (nh : n ≤ 1)
    (hn : 0.994*x ≤ en) (hb : 0.994*0.495*y ≤ eb)
    (he : e ≤ (x+y)/500)
    (cross : 0 ≤ 2*c + (19/20)*x + (12/25)*y + e) :
    (x+y)/200 ≤ m*en + n*eb + 2*m*n*c := by
  have low : 0 ≤ (0.999:K) := by norm_num
  have a := mul_le_mul mn hn (by positivity) (low.trans mn)
  have b := mul_le_mul nn hb (by positivity) (low.trans nn)
  have hi := mul_le_mul mh nh (low.trans nn) zero_le_one
  have lo := mul_nonneg (low.trans mn) (low.trans nn)
  have charge : -(2*c) ≤ (19/20)*x + (12/25)*y + (x+y)/500 := by linarith only [he, cross]
  have d := (mul_le_mul_of_nonneg_left charge lo).trans
    (mul_le_mul_of_nonneg_right hi (by positivity))
  linarith only [a, b, d, hx, hy]

theorem chord_gap (hk : IntK k) (kn : 0 ≤ k)
    (fa : a.Free (u N 0)) (fb : b.Free (u B 0))
    (lo : a.Loose (u N 0) k (looseScale p a b)) :
    costSq p a b / 200 ≤ chord P p u k a b := by
  have hs := h.ratio_sq a b
  rw [costSq] at hs
  have gp := Apex.peak.gap_pos
  have ax := a.sq_nonneg
  have bx := b.sq_nonneg
  have sa : a.sq ≲ₖ looseScale p a b ^ 2 := by
    otame [hs, gp, ax, bx, Apex.peak.gap_bound, h.S.ratio_pos]
  obtain ⟨e, se, cross⟩ := h.opens.relax hk kn fa sa lo fb.toSpanD (by otame [hs, ax, bx, gp])
  rw [mul_assoc (19/20) gap, mul_assoc (19/20)] at cross
  have n := narrow_active P
  have d := broad_active P
  have sn := h.diag_score n rfl fa
  have sd := h.diag_score d rfl fb
  change 0.994 * gap * p.ratio^2 * a.sq ≤ _ at sn
  change 0.994 * 0.495 * 1 * b.sq ≤ _ at sd
  rw [mul_assoc 0.994, mul_assoc 0.994] at sn
  rw [mul_one] at sd
  rw [costSq, chord, hits]
  refine slack (by positivity) bx (h.mass_high false) (h.mass_high true)
    (h.mass_le n) (h.mass_le d) sn sd ?_ cross
  exact (le_abs_self _).trans (le_of_little (by otame [se, hs]) (by positivity))

theorem chord_link (hk : IntK k)
    (fa : a.Free (u N 0)) (fb : b.Free (u B 0))
    (cent : LinkedPair.Centered (u N 0) k a.plus a.minus) :
    costSq p a b / 200 ≤ chord P p u k a b := by
  have one (t : |k| = 1) j : a.y (u N 0) j = k • (KC.I * a.p (u N 0) j) :=
    sub_eq_zero.mp ((cent j).2 t)
  rcases lt_or_ge k 0 with kn | kn
  · rw [← costSq_swap, ← chord_swap]
    apply h.chord_gap hk.neg (neg_nonneg.mpr kn.le) fa.swap fb.swap
    refine ⟨fun e => ((neg_pos.mpr kn).ne' e).elim, fun e j => ?_⟩
    have : k = -1 := by rw [← e, neg_neg]
    rw [Duo.y_swap, Duo.p_swap, one (by simp [this]), this, neg_one_smul, map_neg,
      map_mul, KC.conj_I, neg_mul, neg_neg, sub_self, KC.abs_zero]
    exact KLittle.zero
  · apply h.chord_gap hk kn fa fb
    refine ⟨fun e j => ?_, fun e j => ?_⟩
    · rw [Duo.y, Duo.p, ((cent j).1 e).1, ((cent j).1 e).2, KC.abs_zero]
      exact ⟨KLittle.zero, KLittle.zero⟩
    · rw [one (by simp [e]), e, one_smul, sub_self, KC.abs_zero]
      exact KLittle.zero

end Full

/-! ### Primary pair -/
open LinkedPair

section
variable {w v x y : Orbital} {s t : K}

theorem cost_rep (hx : SoftZ x) (hy : SoftZ y) (hs : s ≠ 0) (ht : t ≠ 0) :
    cost s t x y = (kip2 x (avgTrap s t y y x)).re := by
  rw [cost, L, kip2_avgTrap hy hy hx hs ht hx]
  simp only [zero_mul, KC.phase_zero, one_mul]

theorem cost_swap (hx : SoftZ x) (hy : SoftZ y) (hs : s ≠ 0) (ht : t ≠ 0) :
    cost s t x y = cost t s y x := by
  rw [cost_rep hx hy hs ht, cost_rep hy hx ht hs, kip2_avgTrap_swap hy hy hx hs ht hx]

theorem conj_L (hw : SoftZ w) (hv : SoftZ v) (hx : SoftZ x) (hy : SoftZ y)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    conj (L s t (-k) w v x y) = L s t k x y w v := by
  simp only [L, conj_integralZ, KC.smul_def, map_mul, KC.conj_ofK, KC.conj_phase, neg_mul,
    neg_neg, kip2_conj_symm]
  refine integralZ_congr fun θ _ => ?_
  rw [← logTrapβ_nil, kip2_logTrapβ_adj hy hv hx hs ht hw]

end

omit [Zoom] [Backing] in
theorem opp_true (t) : opp true t = {Species.main (!t)} := by decide +revert

namespace Full
variable (h : Full true p u)
include h

omit [Backing] in
theorem mass_true (t) : mass p (.main t) = 1 := by
  simpa [opp_true] using h.total (!t)

omit [Backing] h in
theorem radB : rad p B = p.screen * 1 := (mul_one p.screen).symm

omit [Backing] in
theorem radN : rad p N = p.screen * p.ratio :=
  (h.S.narrow_eq).trans (mul_comm ..)

theorem norm_diag {t : Bool} {s d : K} (hs : rad p (.main t) = p.screen * s)
    (hd : rad p (.main (!t)) = p.screen * d) {w} (hw : SoftZ w) :
    let i := Species.main t
    let j := Species.main (!t)
    p.diagonal true u i 0 w =
      avgTrap s d (u j 0) (u j 0) w - cost s d (u i 0) (u j 0) • w := by
  intro i j
  have iA := main_active true t
  have jA := main_active true (!t)
  have ug := h.good iA
  have vg := h.good jA
  have iside : i.side = t := by cases t <;> rfl
  have sn : s ≠ 0 := right_ne_zero_of_mul (hs ▸ (h.rad_pos iA).ne')
  have dn : d ≠ 0 := right_ne_zero_of_mul (hd ▸ (h.rad_pos jA).ne')
  have op {x} (hx : SoftZ x) : p.op true u i 0 x =
      avgTrap s d (u j 0) (u j 0) x + K.log p.screen • x := by
    change p.potential _ _ _ _ (rad p i) _ _ = _
    rw [h.potential (h.rad_pos iA) (h.rad_exact iA).price hx, iside, opp_true,
      Finset.sum_singleton, h.mass_true, one_smul, hs, hd,
      avgTrap_rescale vg.soft vg.soft hx sn dn h.S.screen_pos.ne', vg.unit, one_smul]
  rw [Pairing.diagonal, Pairing.cost, op hw, op ug.soft, kip2_add_right, kip2_real_right,
    KC.add_re, KC.smul_re, ug.unit, KC.one_re, mul_one, cost_rep ug.soft vg.soft sn dn]
  module

theorem norm_station {t : Bool} {s d : K} (hs : rad p (.main t) = p.screen * s)
    (hd : rad p (.main (!t)) = p.screen * d) :
    let x := u (.main t) 0
    let y := u (.main (!t)) 0
    avgTrap s d y y x = cost s d x y • x := by
  have i := main_active true t
  exact sub_eq_zero.mp ((h.norm_diag hs hd (h.good i).soft).symm.trans (h.null i))

theorem score_N {w} (hw : SoftZ w) :
    score (p.diagonal true u N 0) w = cost p.ratio 1 w (u B 0) -
      cost p.ratio 1 (u N 0) (u B 0) * knorm2 w ^ 2 := by
  have dg := h.norm_diag (t := false) h.radN radB hw
  dsimp [Species.main] at dg
  rw [score, dg, kip2_sub_right, kip2_real_right,
    KC.sub_re, KC.smul_re, ip_sq hw,
    cost_rep hw (h.good (broad_active _)).soft h.S.ratio_pos.ne' one_ne_zero]

theorem score_B {w} (hw : SoftZ w) :
    score (p.diagonal true u B 0) w = cost p.ratio 1 (u N 0) w -
      cost p.ratio 1 (u N 0) (u B 0) * knorm2 w ^ 2 := by
  have n := (h.good (narrow_active _)).soft
  have q := h.S.ratio_pos.ne'
  have dg := h.norm_diag (t := true) radB h.radN hw
  dsimp [Species.main] at dg
  rw [score, dg, kip2_sub_right, kip2_real_right,
    KC.sub_re, KC.smul_re, ip_sq hw,
    cost_swap n hw q one_ne_zero, cost_swap n (h.good (broad_active _)).soft q one_ne_zero,
    cost_rep hw n one_ne_zero q]

theorem kick_L (fa : a.Free (u N 0)) (k) {z} (hz : SoftZ z) :
    kip2 z ((lane p B N).kick (u B 0) (u N 0) k a) =
    L p.ratio 1 k a.plus (u B 0) (u N 0) z +
    L p.ratio 1 k (u N 0) (u B 0) a.minus z := by
  have q := h.S.ratio_pos.ne'
  have screen := h.S.screen_pos.ne'
  have ub := h.opens.ug
  have un := h.opens.vg
  rw [h.opens.kip_kick ub.gal un.gal fa.toSpanD hz, L, L, ← integralZ_add]
  refine integralZ_congr fun x _ => ?_
  rw [h.opens.forward, one_mul, Lane.tap]
  have term {w v : Orbital} (hw : SoftZ w) (hv : SoftZ v) (zero : kip2 v w = 0) :
      kip2 z (logTrap (lane p B N).s (lane p B N).t (x/2) w v (u B 0)) =
      kip2 v (logTrap p.ratio 1 (x/2) (u B 0) z w) := by
    dsimp only [lane]
    rw [radB, h.radN, logTrap_mul hw hv ub.soft one_ne_zero q screen, zero,
      zero_smul, smul_zero, add_zero]
    exact kip2_logTrapβ_swap hw hv ub.soft one_ne_zero q hz [] _
  rw [kip2_add_right, term fa.plus.soft un.soft fa.tangent, term un.soft fa.minus.soft,
    mul_add, smul_add]
  rw [← kip2_conj_symm, fa.tangent', map_zero]

theorem excitation_chord (fa : a.Free (u N 0)) (fb : b.Free (u B 0)) (k) :
    excitation p.ratio (u N 0) (u B 0) k a.plus a.minus b.plus b.minus =
    chord true p u k a b := by
  have x := congrArg (fun z : KC => conj z) (h.kick_L fa.swap (-k) fb.minus.soft)
  have q := h.S.ratio_pos.ne'
  have ub := h.opens.ug.soft
  have un := h.opens.vg.soft
  dsimp only [Duo.swap] at x
  rw [map_add, conj_L fa.minus.soft ub un fb.minus.soft q one_ne_zero,
    conj_L un ub fa.plus.soft fb.minus.soft q one_ne_zero] at x
  unfold chord excitation Duo.energy
  dsimp only [Duo.pair, hits, Lane.kicks, Duo.swap]
  rw [h.score_N fa.plus.soft, h.score_N fa.minus.soft, h.score_B fb.plus.soft,
    h.score_B fb.minus.soft, show mass p N = 1 from h.mass_true false,
    show mass p B = 1 from h.mass_true true, h.kick_L fa k fb.plus.soft,
    ← KC.conj_re (kip2 b.minus _), x]
  simp only [KC.add_re]
  ring

omit h in
theorem link_free {x x' w} (h : Tgt w x) (g : Tgt w x') :
    (Duo.mk x x').Free w :=
  ⟨⟨gal_ceiling le_rfl (by norm_num) h.1, gal_ceiling le_rfl (by norm_num) g.1⟩, h.2, g.2⟩

theorem doublet
    (rn : ∀ {x y}, pairZ x x = pairZ y y → u N 0 x = u N 0 y)
    (rb : ∀ {x y}, pairZ x x = pairZ y y → u B 0 x = u B 0 y) :
    DoubletOK u p.ratio := by
  have n := narrow_active true
  have b := broad_active true
  have cu := h.cap n
  obtain ⟨pn, cn, pb, cb⟩ := Apex.peak.bend h.S.ratio_pos h.S.ratio_tiny slipRoot_tiny cu
    (h.cap b) (fun y => rb (by simp))
  refine ⟨fun i hi => h.const hi, ?_, ?_, cu, ?_⟩
  · refine ⟨(h.good n).tame, rn, h.pure n, (h.good n).unit,
      h.norm_station (t := false) h.radN radB, pn, ?_⟩
    otame [cn, h.S.ratio_mist.mono mist_le_haze]
  · exact ⟨(h.good b).tame, rb, h.pure b, (h.good b).unit,
      h.norm_station (t := true) radB h.radN, pb, cb.mono (Ultra.Budget.base_le _)⟩
  intro k x x' y y' hk hx hx' hy hy' c
  have fx := link_free hx hx'
  have fy := link_free hy hy'
  have eq := h.excitation_chord fx fy k
  dsimp only at eq
  rw [eq]
  have le := h.chord_link hk fx fy c
  let X := Duo.mk x x'
  let Y' := Duo.mk y y'
  have nn : 0 ≤ costSq p X Y' / 200 := div_nonneg (costSq_nn ..) (by norm_num)
  refine ⟨nn.trans le, ?_⟩
  rw [add_assoc (_ + _)]
  change X.sq + Y'.sq ≲ₖ[haze] _
  otame [nn, le, (h.cost_mist X Y').mono mist_le_haze]

end Full

end Score

/-!
## Wave — Longitude modes in the Galerkin problem

Reflecting proof, ADS hmem. In unmodulated geometry, single-mode
perturbations and their doubled scores. The `Note` predicate packages
the pair of amplitudes, equal when the frequency vanishes. The
`Song` predicate is for an entire chamber (also with reversal).

We also use the `Air` predicate when there needn't be a single frequency.
-/

section Wave

open scoped Backing
variable [Zoom]

/-- A wave on one species, given the carrier V. -/
structure Note (V : Orbital) (k : K) (v : K → Orbital) (a : Duo) : Prop extends a.Free V where
  wave : v = a.wave k
  eq : k = 0 → a.plus = a.minus

structure Air (P : Bool) (u v : States) : Prop where
  gal {i} : i ∈ active P → ∀ ψ, Ceil (v i ψ)
  tangent {i} : i ∈ active P → ∀ ψ, kip2 (u i 0) (v i ψ) = 0
  lifts {i} : i ∈ active P → Lifts (Function.uncurry (v i))
  periodic {i} : i ∈ active P → PeriodicAngle (v i)

/-- Single mode with amplitude representation and half-turn reversal.
We can always take k nonnegative. -/
structure Song (P : Bool) (u v : States) (k : K) : Prop extends Air P u v where
  int : IntK k
  nonneg : 0 ≤ k
  amp {i} : i ∈ active P → ∃ a, Note (u i 0) k (v i) a
  half {i} : i ∈ active P → ∀ ψ y,
    v i (ψ + K.pi) y = i.parity • v i ψ (arr2 (y 0) (-y 1))

namespace Duo
variable (a : Duo) {k : K}

theorem periodic (hk : IntK k) : PeriodicAngle (a.wave k) :=
  ((PeriodicAngle.phase_mul hk).smul (.const _)).add
    ((PeriodicAngle.phase_mul hk.neg).smul (.const _))

theorem wave_zero : a.wave k 0 = a.plus + a.minus := by
  simp only [wave, mul_zero, KC.phase_zero, one_smul]

theorem wave_swap : a.swap.wave (-k) = a.wave k := by
  funext ψ
  simp only [wave, swap, neg_neg, add_comm]

theorem SpanD.clear [Backing] {a} (h : SpanD a) (k) :
    Clear 10 (a.wave k) := by
  unfold wave
  oclear [band_ceiling h.plus, band_ceiling h.minus]

/-- Encode cosine/sine coefficients. -/
def encode (x y : Orbital) : Duo :=
  ⟨(2:K)⁻¹ • (x - KC.I • y), (2:K)⁻¹ • (x + KC.I • y)⟩

theorem wave_encode (x y : Orbital) (k ψ : K) :
    (encode x y).wave k ψ = K.cos (k*ψ) • x + K.sin (k*ψ) • y := by
  funext z
  simp only [wave, encode, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_mul]
  apply KC.ext <;> simp <;> ring

theorem encode_free [Backing] {x y V} (hx : Ceil x) (hy : Ceil y)
    (tx : kip2 V x = 0) (ty : kip2 V y = 0) :
    (encode x y).Free V := by
  refine ⟨⟨(hx.sub (hy.smul _)).smulK _, (hx.add (hy.smul _)).smulK _⟩, ?_, ?_⟩
  · simp only [encode, kip2_real_right, kip2_sub_right, kip2_smul_right, tx, ty, mul_zero,
      sub_self, smul_zero]
  · simp only [encode, kip2_real_right, kip2_add_right, kip2_smul_right, tx, ty, mul_zero,
      add_zero, smul_zero]

end Duo

theorem note_of_trig [Backing] {V x y : Orbital} {k : K} {v : K → Orbital}
    (gv : ∀ ψ, Ceil (v ψ)) (tv : ∀ ψ, kip2 V (v ψ) = 0)
    (tr : ∀ ψ, v ψ = K.cos (k*ψ) • x + K.sin (k*ψ) • y) :
    ∃ a, Note V k v a := by
  have e : v 0 = x := by rw [tr]; simp
  subst x
  by_cases h : k = 0
  · subst k
    refine ⟨_, Duo.encode_free (y := 0) (gv 0) ?_ (tv 0) ?_, ?_, ?_⟩
    · exact Gal.zero _
    · simp
    · funext ψ
      rw [Duo.wave_encode, tr ψ]
      simp
    · simp [Duo.encode]
  · have e : v (K.pi / 2 / k) = y := by
      rw [tr, mul_div_cancel₀ _ h, K.cos_pi_div_two, K.sin_pi_div_two]
      simp
    subst y
    refine ⟨_, Duo.encode_free (gv 0) (gv (K.pi / 2 / k)) (tv _) (tv _), ?_, by simp [h]⟩
    exact funext fun ψ => (tr ψ).trans (Duo.wave_encode ..).symm

theorem Note.neg {V v k a} (h : Note V k v a) : Note V (-k) v a.swap where
  toFree := h.toFree.swap
  wave := h.wave.trans a.wave_swap.symm
  eq e := (h.eq (neg_eq_zero.mp e)).symm

variable {P : Bool} {u v : States} {i : Species} {k : K}

theorem song_of_trig [Backing] (ik : IntK k) (gv : ∀ i ∈ active P, ∀ ψ, Ceil (v i ψ))
    (tv : ∀ i ∈ active P, ∀ ψ, kip2 (u i 0) (v i ψ) = 0)
    (tr : Trig P k v)
    (half : ∀ i ∈ active P, ∀ ψ y,
      v i (ψ + K.pi) y = i.parity • v i ψ (arr2 (y 0) (-y 1))) :
    Song P u v |k| := by
  have hk : IntK |k| := by
    rcases le_total 0 k with hp | hn
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]; exact ik.neg
  have amp i (hi : i ∈ active P) : ∃ a, Note (u i 0) |k| (v i) a := by
    obtain ⟨_, _, w⟩ := tr i hi
    obtain ⟨a, e⟩ := note_of_trig (gv i hi) (tv i hi) w
    rcases le_total 0 k with hp | hn
    · rw [abs_of_nonneg hp]; exact ⟨a, e⟩
    · rw [abs_of_nonpos hn]; exact ⟨_, e.neg⟩
  refine ⟨⟨gv _, tv _, ?_, ?_⟩, hk, abs_nonneg _, amp _, half _⟩
  · intro i hi
    obtain ⟨a, e⟩ := amp i hi
    rw [e.wave]
    simpa using (e.toSpanD.clear _).lifts
  · intro i hi
    obtain ⟨a, e⟩ := amp i hi
    rw [e.wave]
    exact a.periodic hk

theorem Air.clear [Backing] (s : Air P u v) (hi : i ∈ active P) : Clear 10 (v i) :=
  ⟨by simpa using s.lifts hi, fun ψ _ => band_ceiling (s.gal hi ψ)⟩

/-! ### Parseval -/

/-- Multiplicity at the zero mode; amplitude normalization half. -/
noncomputable def mult (k : K) : K := if k = 0 then 2 else 1

theorem mult_size (k) : mult k ≐ₖ 1 := by unfold mult; split <;> kgrow []

namespace Note

variable {V : Orbital} {w : K → Orbital} {a : Duo}

theorem knorm [Backing] (h : Note V k w a) (ψ) : knorm2 (w ψ) ^ 2 ≲ₖ a.sq := by
  rw [h.wave, Duo.wave, Duo.sq]
  otame [h.plus, h.minus]

private theorem orthogonal [Backing] (ik : IntK k) (nz : k ≠ 0) (z : KC) :
    (∫ᶻ ψ, (KC.phase (k*ψ) * KC.phase (k*ψ)) * z ∂circleZ) = 0 := by
  have v := modeZ_const_of_ne (ik.add ik).neg (by simpa using nz) z
  simpa only [modeZ, smul_eq_mul, neg_mul, neg_neg, add_mul, KC.phase_add] using v

variable [Backing]

theorem coeff (h : Note V k w a) (ik : IntK k) (z) :
    (∫ᶻ ψ, kip2 (w ψ) (KC.phase (k*ψ) • z) ∂circleZ) = mult k • kip2 a.plus z := by
  rw [h.wave]
  simp only [kip2_smul_right]
  simp only [Duo.wave, kip2_add_left, kip2_smul_left, KC.conj_phase, neg_mul, neg_neg,
    mul_add, ← mul_assoc]
  have f (ψ) : KC.phase (k*ψ) * KC.phase (-(k*ψ)) = 1 := by
    rw [← KC.phase_add, add_neg_cancel, KC.phase_zero]
  simp only [f, one_mul, integralZ_add, circleZ_const, mult]
  by_cases n : k = 0
  · rw [ite_eq_left n, two_smul, h.eq n]
    simp only [ n, zero_mul, KC.phase_zero, one_mul, circleZ_const]
  · rw [ite_eq_right n, orthogonal ik n, one_smul, add_zero]

theorem coeff_neg (h : Note V k w a) (ik : IntK k) (z) :
    (∫ᶻ ψ, kip2 (w ψ) (KC.phase (-k*ψ) • z) ∂circleZ) = mult k • kip2 a.minus z := by
  rw [h.neg.coeff ik.neg]
  simp [mult, Duo.swap]

theorem parseval (h : Note V k w a) (ik : IntK k) (b : Duo) :
    (∫ᶻ ψ, (kip2 (w ψ) (b.wave k ψ)).re ∂circleZ) = mult k * a.pair b := by
  simp only [Duo.wave, kip2_add_right]
  rw [← re_integralZ, integralZ_add, coeff h ik, coeff_neg h ik, KC.add_re, KC.smul_re,
    KC.smul_re, Duo.pair, mul_add]

theorem parseval_score (h : Note V k w a) (ik : IntK k) {D} (hd : Form D) :
    (∫ᶻ ψ, score D (w ψ) ∂circleZ) = mult k * a.energy D := by
  let b : Duo := ⟨D a.plus, D a.minus⟩
  change _ = mult k * a.pair b
  rw [← h.parseval ik]
  refine integralZ_congr fun ψ _ => ?_
  rw [score, h.wave, Duo.wave,
    hd.linear.map_add (soft_c h.plus.soft _) (soft_c h.minus.soft _),
    hd.linear.map_smul h.plus.soft, hd.linear.map_smul h.minus.soft]
  rfl

theorem moment (h : Note V k w a) (ik : IntK k) (z) :
    (∫ᶻ ψ, (2 * (kip2 z (w ψ)).re) • KC.phase (-k*ψ) ∂circleZ) =
      mult k • LinkedPair.moment z a.plus a.minus := by
  have eq (ψ) :
      (2 * (kip2 z (w ψ)).re) • KC.phase (-k*ψ) =
        conj (kip2 (w ψ) (KC.phase (k*ψ) • z)) + kip2 (w ψ) (KC.phase (-k*ψ) • z) := by
    rw [kip2_smul_right, kip2_smul_right, map_mul, KC.conj_phase, neg_mul, ← mul_add,
      kip2_conj_symm, ← kip2_conj_symm (w ψ) z, KC.smul_def, mul_comm]
    congr 1
    ext <;> simp
    ring
  simp_rw [eq]
  rw [integralZ_add, ← conj_integralZ, h.coeff ik, h.coeff_neg ik,
    KC.smul_def, map_mul, KC.conj_ofK, kip2_conj_symm, LinkedPair.moment, smul_add]
  simp only [KC.smul_def]

end Note

/-! ### Pairwise exchange in uniform chambers -/

def cross (p : Pairing) (u v : States) (i j : Species) : K → Orbital :=
  (lane p i j).send (u i 0) (u j 0) (v j)

def share (p : Pairing) (u v : States) (i j : Species) (ψ : K) : Orbital :=
  mass p j • cross p u v i j ψ

def bill (p : Pairing) (u v : States) (i j : Species) : K :=
  ∫ᶻ ψ, mass p i * (kip2 (v i ψ) (share p u v i j ψ)).re ∂circleZ

variable [Backing]

theorem Lane.OK.send_reverse {l : Lane} {U V} {v : K → Orbital}
    (h : l.OK) (hu : Ceil U) (hv : Ceil V)
    (cv : Clear 10 v) (pv : PeriodicAngle v) (ψ) :
    l.send U V v ψ =
      oint circleZ (fun x =>
        (1-K.cos x) • l.tap U V (-l.σ * x) (.unison (v (ψ-x)))) := by
  rcases sq_eq_one_iff.mp h.sign with e | e
  · funext y
    let f (x) := (1-K.cos x) • l.tap U V x (.unison (v (ψ + l.σ*x))) y
    have lf : Lifts f := by
      unfold f
      oclear (width := 10) [h.clear_tap_send hu hv cv ψ]
    have pf : PeriodicAngle f := by
      intro x k hk
      simp only [f, e, one_mul, PeriodicAngle.cos x hk, ← add_assoc ψ, pv (ψ+x) hk,
        Lane.tap, Duo.unison]
      have b := (cv.band (ψ+x) trivial).softZ
      rw [show (x + 2*K.pi*k)/2 = x/2 + K.pi*k by ring, ← logTrapβ_nil,
        periodic_logTrapβ b hv.soft hu.soft h.s h.t _ _ hk,
        periodic_logTrapβ hv.soft b hu.soft h.s h.t _ _ hk]
    change integralZ circleZ f = _
    rw [← circleZ_neg pf lf, oint_apply]
    simp only [f, K.cos_neg, e, one_mul, neg_mul, Pi.smul_apply, sub_eq_add_neg]
  · simp only [Lane.send, e, neg_neg, neg_mul, one_mul, sub_eq_add_neg]

namespace Full

variable {p : Pairing} {j : Species}
variable (h : Full P p u) (s : Air P u v)
include h s

theorem share_eq (hi : i ∈ active P) (hj : j ∈ active P) (ψ) :
    share p u v i j ψ =
      p.fromOne j (v j) (u j) (p.width i ψ) ψ (u i ψ) +
      p.fromOne j (u j) (v j) (p.width i ψ) ψ (u i ψ) := by
  rw [share, cross, (h.lane_ok hi hj).send_reverse (h.gal hi _) (h.gal hj _) (s.clear hj)
    (s.periodic hj), ← oint_smul]
  funext y
  simp only [oint_apply, Pi.add_apply, Pairing.fromOne, ← integralZ_add, h.width_eq hi,
    h.width_eq hj, h.mass_eq hj, h.const hi, h.const hj, Lane.tap, Duo.unison, lane, Pi.smul_apply]
  refine integralZ_congr fun x _ => ?_
  rw [← smul_add, smul_smul, mul_comm]

theorem exchange_eq (hi : i ∈ active P) (ψ) :
    p.exchange P u v i ψ = ∑ j ∈ opp P i.side, share p u v i j ψ :=
  (Finset.sum_add_distrib (s := opp P i.side)).symm.trans
    (Finset.sum_congr rfl fun _ hj => (h.share_eq s hi (opp_active hj) _).symm)

theorem cross_clear (hi : i ∈ active P) (hj : j ∈ active P) :
    Clear 10 (cross p u v i j) :=
  (h.lane_ok hi hj).clear_send (h.gal hi _) (h.gal hj _) (s.clear hj)

theorem cross_soft (hi : i ∈ active P) (hj : j ∈ active P) (ψ) :
    SoftZ (cross p u v i j ψ) :=
  ((h.cross_clear s hi hj).band ψ trivial).softZ

theorem share_clear (hi : i ∈ active P) (hj : j ∈ active P) :
    Clear 10 (share p u v i j) :=
  (h.cross_clear s hi hj).smul (.const _)

theorem share_soft (hi : i ∈ active P) (hj : j ∈ active P) (ψ) :
    SoftZ (share p u v i j ψ) :=
  ((h.share_clear s hi hj).band ψ trivial).softZ

theorem cross_fee (hi : i ∈ active P) (hj : j ∈ active P) (ψ) :
    ∃ θ, knorm2 (cross p u v i j ψ) ≲ₖ qFee (rad p j / rad p i) * knorm2 (v j θ) := by
  obtain ⟨θ, e⟩ := (h.lane_ok hi hj).send_fee (h.gal hi _) (h.gal hj _) (s.clear hj)
    (s.tangent hj) ψ
  refine ⟨θ, e.trans ?_⟩
  dsimp only [lane]
  otame [h.sob_bound hi 2, h.sob_bound hj 2]

theorem bill_eq (hi : i ∈ active P) (hj : j ∈ active P) :
    bill p u v i j = p.exchangePair i j (u i) (v i) (u j) (v j) := by
  simp only [bill, h.share_eq s hi hj, Pairing.exchangePair, h.mass_eq hi]

/-- Weighted Hessian symmetry for two species. -/
theorem bill_symm (hi : i ∈ active P) (hj : j ∈ active P) (opp : j.side ≠ i.side) :
    bill p u v i j = bill p u v j i := by
  have period {k} (hk : k ∈ active P) : PeriodicAngle (u k) :=
    fun _ _ _ => (h.const hk _).trans (h.const hk _).symm
  rw [h.bill_eq s hi hj, h.bill_eq s hj hi]
  exact h.S.exchange_fromOne hi hj opp.symm (by norm_num) (h.clear hi) (s.clear hi)
    (h.clear hj) (s.clear hj) (period hi) (s.periodic hi) (period hj) (s.periodic hj)

/-! ### The main bill at a single mode -/

local notation "N" => Species.narrow
local notation "B" => Species.broad

omit h s [Backing] in
theorem bill_factor :
    bill p u v i j = mass p i * mass p j *
      (∫ᶻ ψ, (kip2 (v i ψ) (cross p u v i j ψ)).re ∂circleZ) := by
  rw [bill, ← integralZ_const_mul]
  refine integralZ_congr fun ψ _ => ?_
  rw [share, kip2_real_right, KC.smul_re, mul_assoc]

omit h s in
theorem main_bill (ik : IntK k) {a b} (va : Note (u N 0) k (v N) a)
    (vb : Note (u B 0) k (v B) b) :
    bill p u v B N = mass p B * mass p N * (mult k * b.pair (hits p u k a)) := by
  rw [bill_factor, ← vb.parseval ik]
  unfold cross hits
  rw [va.wave, Lane.send_wave]

end Full

/-! ### Gap on centered patterns

The smallness in exchange here is specific to centered perturbations
(no dipole) and uses the qSize L⁴ control. No single-mode assumption.
-/

def weight (p : Pairing) (v : States) (i : Species) : K :=
  mass p i * depth i ^ 2 * size (v i) ^ 2

def totalWeight (p : Pairing) (v : States) : K :=
  ∑ i ∈ active false, weight p v i

namespace Full

local notation "N" => Species.narrow
local notation "B" => Species.broad

variable {p : Pairing} {j : Species} (h : Full false p u)
include h

section
omit [Backing]

theorem weight_nn (v) (hi : i ∈ active false) : 0 ≤ weight p v i := by
  unfold weight
  have := h.mass_pos hi
  positivity

theorem totalWeight_nn (v) : 0 ≤ totalWeight p v :=
  Finset.sum_nonneg fun _ hi => h.weight_nn v hi

theorem weight_bound (v) (hi : i ∈ active false) :
    mass p i * depth i ^ 2 * size (v i) ^ 2 ≲ₖ totalWeight p v :=
  .of_le (h.weight_nn v hi) (Finset.single_le_sum (fun _ hj => h.weight_nn v hj) hi)

omit h in
theorem depth_size (i) : depth i ≐ₖ[mist] 1 := by
  unfold depth
  split
  · exact slip_mist
  · exact KSame.refl _

end

section
variable (s : Air false u v)
include s

theorem weight_eq (hi : i ∈ active false) :
    weight p v i = ∫ᶻ ψ, p.m i ψ * depth i ^ 2 * knorm2 (v i ψ) ^ 2 ∂circleZ := by
  simp only [weight, size, h.mass_eq hi, integralZ_const_mul, rms_sq (s.clear hi).norm]

variable (centered : ∀ i ∈ active false, ∀ ψ, Centered i (v i ψ))
include centered

theorem bill_fee (hi : i ∈ active false) (hj : j ∈ active false) {f}
    (hf : f = qFee (rad p j / rad p i) ∨ f = qDipFee (rad p j / rad p i)) :
    bill p u v i j ≲ₖ mass p i * mass p j * (f * size (v j) * size (v i)) := by
  rw [bill_factor]
  apply KBound.mul .rfl
  have li := (s.clear hi).norm
  refine KBound.trans (integrate_bound (g := fun ψ => |f * size (v j)| * knorm2 (v i ψ))
    (Lifts.integrableZ ?_ _) (Lifts.integrableZ (by oclear) _)
    (fun ψ => mul_nonneg (abs_nonneg _) (knorm2_nonneg _)) ?_) ?_
  · oclear (width := 10) [s.clear hi, h.cross_clear s hi hj]
  · intro ψ
    unfold cross
    have b := (h.lane_ok hi hj).size_fee (h.gal hi 0) (h.gal hj _) (s.clear hj)
      (s.tangent hj) (s.periodic hj)
      (fun θ => (center_match (centered j hj θ)).twin (center_match (h.center hj 0)))
      hf ψ (s.gal hi ψ)
    otame [b, h.sob_bound hi 2, h.sob_bound hj 2]
  · rw [integralZ_const_mul]
    unfold size
    otame [rms_bound li]

theorem bill_outer (hi : i ∈ active false) (o) :
    bill p u v i (.outer o) ≺ₖ₀ K.sqrt slipRoot * totalWeight p v := by
  have j := outer_active o
  otame [h.bill_fee s centered hi j (.inl rfl), h.fee j hi,
    h.weight_bound v hi, h.weight_bound v j, depth_size i, depth_size (.outer o),
    h.mass_bound hi, h.mass_outer rfl o, mu_mist, slipRoot_mist, slipRoot_pos]

theorem bill_pair :
    bill p u v B N ≺ₖ₀ K.sqrt slipRoot * totalWeight p v := by
  have i := broad_active false
  have j := narrow_active false
  have b := h.bill_fee s centered i j (.inr rfl)
  rw [show rad p N / rad p B = p.ratio from rfl, qDipFee] at b
  otame [b, h.weight_bound v i, h.weight_bound v j, show depth N = slip from rfl,
    show depth B = 1 from rfl, h.S.ratio rfl, h.mass_bound i, h.mass_bound j,
    slipRoot_pow, slipRoot_pos, slipRoot_tiny]

theorem bill_small (hi : i ∈ active false) (hj : j ∈ opp false i.side) :
    bill p u v i j ≺ₖ₀ K.sqrt slipRoot * totalWeight p v := by
  have swap := h.bill_symm s hi (opp_active hj) (Finset.mem_filter.mp hj).2
  rcases opp_cases hj with rfl | ⟨_, _, rfl⟩
  · rcases active_cases hi with rfl | rfl | ⟨_, _, rfl⟩
    · rw [swap]; exact h.bill_pair s centered
    · exact h.bill_pair s centered
    · rw [swap]; exact h.bill_outer s centered (opp_active hj) _
  · exact h.bill_outer s centered hi _

end

theorem air_of_wave (s : ActiveWave false 1 v)
    (t : ∀ i ∈ active false, ∀ ψ, kip2 (u i ψ) (v i ψ) = 0) :
    Air false u v where
  gal hi ψ := gal_ceiling (by norm_num) (by norm_num) (s.band _ hi ψ)
  tangent hi ψ := h.const hi ψ ▸ t _ hi ψ
  lifts := s.lifts _
  periodic := s.periodic _

theorem gap {d : K} (dn : d ≤ Point.gap/2) (ds : d ≤ 0.05) : Gap p u d where
  diagonal {k ψ w} hi c bd t := by
    rw [h.const hi ψ] at t
    rw [h.diagonal_const hi]
    refine le_trans ?_ (h.score_lower hi (gal_ceiling (by norm_num) (by norm_num) bd)
      (.actual c) t)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases active_cases hi with rfl | rfl | ⟨_, o, rfl⟩
    · have e := h.S.ratio_unit rfl
      have lo : (0.9:K)*slip ≤ p.ratio := by
        have le : |p.ratio - slip| ≤ slip/10 := le_of_little
          (by otame [e, tol_tiny]) (div_nonneg slip_pos.le (by norm_num))
        linarith only [(abs_le.mp le).1]
      change d * slip^2 ≤ p.ratio^2 * (0.994 * Point.gap)
      have g := (step_pos N).le
      change 0 ≤ Point.gap at g
      refine le_trans (mul_le_mul_of_nonneg_right dn (sq_nonneg _)) ?_
      have pos := slip_pos
      refine le_trans (b := (0.9 * slip)^2 * (0.994 * Point.gap)) ?_ ?_
      · linarith only [mul_nonneg (sq_nonneg slip) g]
      · gcongr
    · change (0.49:K) * 1^2 ≤ 1 * (0.994 * 0.495)
      norm_num
    · cases c : o.2 <;> simpa [depth, tau, step, pointGap, c] using
        ds.trans (show (0.05:K) ≤ 0.994 * pointGap o.2 by rw [c]; norm_num [pointGap])
  exchange {w} v f := by
    have s := h.air_of_wave v (fun i hi ψ => (f i hi ψ).2)
    have c i hi ψ := (f i hi ψ).1
    have t := Finset.sum_congr (show active false = _ from rfl) (fun _ hi => h.weight_eq s hi)
    rw [← t]
    refine le_of_little ?_ (mul_nonneg (K.sqrt_nonneg _) (h.totalWeight_nn w))
    refine KLittle.sum fun i hi => ?_
    change _ ≺ₖ₀ K.sqrt slipRoot * totalWeight p w
    simp only [h.exchange_eq s hi, kip2_sum_right, KC.re_sum, Finset.mul_sum,
      h.mass_eq hi, integralZ_sum]
    exact KLittle.sum fun _ hj => h.bill_small s c hi hj

end Full

theorem gap_exists : ∃ d : ℝ, 0 < d ∧ ∀ {p u}, Unmod false p u → Gap p u (K.real d) := by
  obtain ⟨r, rp, lo⟩ := kbound_iff.mp (step_size Species.narrow).2
  rw [abs_one, abs_of_pos (step_pos _), step] at lo
  refine ⟨min (r⁻¹/2) (1/20), by positivity, fun h => (full h).gap ?_ ?_⟩
  · refine (K.real_strictMono.monotone (min_le_left _ _)).trans ?_
    rw [map_div₀, map_inv₀, map_ofNat]
    have p : 0 < K.real r := by simpa using K.real_strictMono rp
    gcongr
    rwa [← one_div, div_le_iff₀' p]
  · refine (K.real_strictMono.monotone (min_le_right _ _)).trans ?_
    rw [map_div₀, map_one, map_ofNat]
    norm_num

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
