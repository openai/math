module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Reckon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Touch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Band interval

Reflecting proof (ADS hcell). At a fixed nonzero even frequency, use
both corresponding oscillator bands. We identify contributions to the
ruling Hessian and transverse response as angular integrals against
these bands. The sign is fixed by looking at the broad receiver: it has
negative ruling sign and hence sees angle `θ` for difference `-2θ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

def freq (r) := Point.hband r V

def packet (r φ : K) : Orbital :=
  (1/2:K) • (KC.phase (r*φ) • freq r + KC.phase (-r*φ) • freq (-r))

def testBand (r) := (kip2 V (freq r)).re

def packetK (r) := knorm2 (freq r)^2 + knorm2 (freq (-r))^2

def ping (r φ) (z : Orbital) := (kip2 z (packet r φ)).re
def amplitude (r φ) := knorm2 (packet r φ)

def dto (r φ θ : K) := bar r (φ+2*θ)

variable {r : K}

/-- Formula chosen for testing symmetry on the pair of opposite bands. -/
theorem packet_kip (r φ z) :
    (2:KC) * kip2 z (packet r φ) =
      KC.phase (r*φ) * kip2 z (freq r) + KC.phase (-r*φ) * kip2 z (freq (-r)) := by
  rw [packet, kip2_real_right, kip2_add_right, kip2_smul_right, kip2_smul_right, KC.smul_def]
  rw [← mul_assoc, show (2:KC) * KC.ofK (1/2) = 1 by norm_num, one_mul]

theorem Bar.int_half (j : Bar r) : IntK (r/2) := by
  have m := KC.phase_eq_phase_iff.mp (j.half.trans KC.phase_zero.symm)
  rw [sub_zero, mul_div_mul_right _ _ K.pi_pos.ne'] at m
  exact m

theorem Bar.neg (j : Bar r) : Bar (-r) :=
  ⟨j.int.neg, by rw [neg_mul, ← KC.conj_phase, j.half, map_one], neg_ne_zero.mpr j.ne⟩

theorem packet_neg (r φ) : packet (-r) φ = packet r φ := by
  rw [packet, packet, neg_neg, add_comm]

namespace Bar

variable [IntegrationTheory] (j : Bar r)
include j

theorem mode_packet (z) :
    2 * modeZ (fun φ => kip2 z (packet r φ)) r = kip2 z (freq r) := by
  calc
    _ = modeZ (fun φ => KC.phase (r*φ)) r * kip2 z (freq r) +
        modeZ (fun φ => KC.phase (-r*φ)) r * kip2 z (freq (-r)) := by
      rw [modeZ, modeZ, modeZ, ← integralZ_const_mul_c, ← integralZ_mul_const_c,
        ← integralZ_mul_const_c, ← integralZ_add]
      exact integralZ_congr fun _ _ => by
        simp only [smul_eq_mul]
        rw [mul_left_comm, packet_kip, mul_add, mul_assoc, mul_assoc]
    _ = _ := by
      rw [modeZ_phase j.int j.int, modeZ_phase j.int.neg j.int, ite_eq_left rfl,
        ite_eq_right (show r ≠ -r from fun e => j.ne (neg_eq_self.mp e.symm)), zero_mul,
        add_zero, one_mul]

theorem cross (plus minus : Orbital) :
    2 * ∫ᶻ φ,
      (kip2 (KC.phase (r*φ) • plus + KC.phase (-r*φ) • minus) (packet r φ)).re
        ∂circleZ =
      (kip2 plus (freq r)).re + (kip2 minus (freq (-r))).re := by
  rw [← j.mode_packet plus, ← j.neg.mode_packet minus]
  simp only [packet_neg, modeZ, smul_eq_mul, kip2_add_left, kip2_smul_left, KC.conj_phase]
  rw [← re_integralZ, integralZ_add, ← KC.add_re, ← mul_add]
  simp

variable [Point.Kernel] [Point.Spectral]

omit [IntegrationTheory] in
theorem soft_freq : SoftZ (freq r) := Point.Kernel.soft_hband j.int Point.Spectral.soft

omit [IntegrationTheory] in
theorem soft_packet (φ) : SoftZ (packet r φ) :=
  ((j.soft_freq.const_smul (_:KC)).add (j.neg.soft_freq.const_smul (_:KC))).const_smul (_:K)

omit [IntegrationTheory] in
theorem reflect : testBand (-r) = testBand r := by
  rw [testBand, testBand, freq, freq, ← Point.Kernel.adj_hband j.int
    Point.Spectral.soft Point.Spectral.soft, kr_symm]

theorem tap_packet :
    dot (bar r) (fun φ => ping r φ V) = testBand r /2 := by
  have e : 2 * (2 * dot (bar r) (fun φ => ping r φ V)) =
      testBand r + testBand (-r) := by
    rw [testBand, testBand, ← j.cross, dot]
    congr 1
    rw [← integralZ_const_mul]
    refine integralZ_congr fun φ _ => ?_
    rw [ping, ← add_smul, ← bar_phase, kip2_smul_left, map_mul, map_ofNat, KC.conj_ofK]
    simp [mul_assoc]
  rw [j.reflect] at e
  karith [e]

omit [IntegrationTheory] in
theorem qeq {z} (k : SoftZ z) (φ) :
    ping r φ z = ∫ᶻ θ, Point.wt θ * dto r φ θ * (Point.rotB θ z V).re ∂circleZ := by
  have e := packet_kip r φ z
  rw [freq, freq, Point.Kernel.kip_hband j.int k Point.Spectral.soft,
    Point.Kernel.kip_hband j.int.neg k Point.Spectral.soft,
    ← integralZ_const_mul_c, ← integralZ_const_mul_c, ← integralZ_add] at e
  apply mul_left_cancel₀ (show (2:K) ≠ 0 from two_ne_zero)
  have u : 2 * ping r φ z = (2 * kip2 z (packet r φ)).re := by simp [ping]
  rw [u, e, re_integralZ, ← integralZ_const_mul]
  refine integralZ_congr fun θ _ => ?_
  have a (s : K) : KC.phase (s*φ) * KC.phase (2*s*θ) = KC.phase (s*(φ+2*θ)) := by
    rw [← KC.phase_add, show s*φ+2*s*θ = _ from ?_]
    karith
  rw [mul_smul_comm, mul_smul_comm (Point.wt θ), ← smul_add]
  rw [← mul_assoc, ← mul_assoc (KC.phase (-r*φ)), a, a, ← add_mul, ← bar_phase]
  simp [V, dto]; karith

end Bar

theorem ping_packet (r φ z) :
    ping r φ z = (1/2) * (KC.phase (r*φ) * kip2 z (freq r)
      + KC.phase (-r*φ) * kip2 z (freq (-r))).re := by
  rw [ping, packet, kip2_real_right, kip2_add_right, kip2_smul_right, kip2_smul_right, KC.smul_re]

theorem kip_packet_left_lifts (r u) :
    Lifts (fun φ => kip2 (packet r φ) u) := by
  simp only [packet, kip2_real_left, kip2_add_left, kip2_smul_left]
  refine (LiftsOn.const _).smul (LiftsOn.add ?_ ?_)
  all_goals exact (((LiftsOn.const _).mul .id).phase.conj.mul (.const _))

namespace Bar
variable [Point.Kernel] [Point.Spectral] (j : Bar r)
include j

theorem ping_lifts {z : K → Orbital}
    (k : ∀ u, SoftZ u → Lifts (fun φ => kip2 (z φ) u)) :
    Lifts (fun φ => ping r φ (z φ)) := by
  simp only [ping_packet]
  refine (LiftsOn.const _).mul (LiftsOn.add ?_ ?_).re
  · exact (((LiftsOn.const _).mul .id).phase.mul (k _ j.soft_freq))
  · exact (((LiftsOn.const _).mul .id).phase.mul (k _ j.neg.soft_freq))

variable [IntegrationTheory] [KIPTheory]

omit [Point.Kernel] [Point.Spectral] j in
theorem self_norm {u : Orbital} (l : SoftZ u) :
    (kip2 u u).re = knorm2 u^2 := by
  rw [l.integrableZ.kip2_self, KC.ofK_re]

omit [Point.Kernel] j in
theorem v_norm : knorm2 V = 1 := by
  have t := self_norm Point.Spectral.soft
  rw [Point.Spectral.unit, KC.one_re] at t
  exact (sq_eq_sq₀ (knorm2_nonneg V) zero_le_one).mp (by rw [one_pow]; exact t.symm)

theorem ping_self (φ) : ping r φ (packet r φ) = amplitude r φ ^ 2 :=
  self_norm (j.soft_packet _)

theorem amplitude_lifts : Lifts (amplitude r) := by
  have e : amplitude r = fun φ => K.sqrt (ping r φ (packet r φ)) :=
    funext fun φ => by rw [j.ping_self, amplitude, K.sqrt_sq (knorm2_nonneg _)]
  rw [e]
  exact (j.ping_lifts (fun _ _ => kip_packet_left_lifts r _)).sqrt

theorem freq_bound : knorm2 (freq r) ≤ 1 := by
  have a := Point.Kernel.bound_hband j.int j.two Point.Spectral.soft
  rw [v_norm] at a
  have t := (mul_le_mul_of_nonneg_right j.two (knorm2_nonneg _)).trans a
  unfold freq; change knorm2 (Point.hband r Point.ground) ≤ _
  karith [t]

theorem test_bound : |testBand r| ≤ 1 :=
  (KC.abs_re_le_abs _).trans ((cs Point.Spectral.soft j.soft_freq).trans
    (by rw [v_norm, one_mul]; exact j.freq_bound))

theorem packet_bound : packetK r ∈ Set.Icc 0 2 := by
  have m {x : K} (a : Bar x) : knorm2 (freq x)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (knorm2_nonneg _) a.freq_bound 2
  exact ⟨by unfold packetK; positivity,
    (add_le_add (m j) (m j.neg)).trans_eq (by norm_num)⟩

theorem ping_bound {z} (k : SoftZ z) (φ) :
    |ping r φ z| ≤ knorm2 z * amplitude r φ :=
  (KC.abs_re_le_abs _).trans (cs k (j.soft_packet φ))

variable [GenericTheory]

theorem amplitude_span :
    span (amplitude r)^2 = packetK r / 4 := by
  have h := j.cross (freq r) (freq (-r))
  rw [self_norm j.soft_freq, self_norm j.neg.soft_freq] at h
  rw [span_sq j.amplitude_lifts, packetK, ← h,
    div_eq_mul_inv, mul_comm _ (4:K)⁻¹, ← mul_assoc,
    ← integralZ_const_mul]
  refine integralZ_congr fun φ _ => ?_
  calc
    _ = (kip2 (packet r φ) (packet r φ)).re := (j.ping_self _).symm
    _ = _ := by
      rw [packet, kip2_real_left, KC.smul_re, show (4:K)⁻¹*2 = 1/2 by norm_num]

omit [Point.Kernel] [IntegrationTheory] [KIPTheory] [GenericTheory] in
theorem saving_pos (h : 0 ≤ r) :
    -(5/32) - (1/2)*(tooth r-testBand r) + (1/4)/0.49 * packetK r ≤ -(257/14112) := by
  rw [tooth, abs_of_nonneg h]
  exact Point.Spectral.saving j.int_half ((abs_of_nonneg h) ▸ j.two)

omit [IntegrationTheory] [KIPTheory] [GenericTheory] in
theorem saving :
    -(5/32) - (1/2)*(tooth r-testBand r) + (1/4)/0.49 * packetK r ≤ -(257/14112) := by
  rcases le_total 0 r with h|h
  · exact j.saving_pos h
  · have := j.neg.saving_pos (neg_nonneg.mpr h)
    rw [j.reflect, show packetK (-r) = packetK r by rw [packetK, packetK, neg_neg, add_comm],
      show tooth (-r) = tooth r by rw [tooth, tooth, abs_neg, neg_sq]] at this
    exact this

end Bar

end

/-! ## Doubling the interaction angle -/

section
open ZoomCalc Ultra Hart Reel Pack

variable [Request] [Design] [Block]

theorem wt (θ) : Point.wt θ = heat (-2*θ) := by
  rw [neg_mul, heat_neg]; rfl

theorem wt_lifts : Lifts Point.wt :=
  (LiftsOn.const _).sub (((LiftsOn.const _).mul .id).cos)

theorem wt_bound (θ) : Point.wt θ ≲ₖ 1 := by rw [wt]; exact heat_small _

theorem heat_per : PeriodicAngle heat :=
  (PeriodicAngle.const _).sub PeriodicAngle.cos

variable [IntegrationTheory] [GenericTheory]

theorem double {f : K → K} (l : Lifts f) (p : PeriodicAngle f) :
    ∫ᶻ θ, f (-2*θ) ∂circleZ = integralZ circleZ f := by
  have l2 : Lifts (fun θ => f (-2*θ)) := ((LiftsOn.const (-2:K)).mul LiftsOn.id).post l
  have p2 : PeriodicAngle (fun θ => f (-2*θ)) := by
    intro θ n i
    dsimp
    rw [show -2*(θ+2*K.pi*n) = -2*θ+2*K.pi*(-(n+n)) by karith, p _ (i.add i).neg]
  calc
    _ = ∫ᶻ x, ∫ᶻ θ, f (x + -2*θ) ∂circleZ ∂circleZ := by
      rw [← circleZ_const (∫ᶻ θ, f (-2*θ) ∂circleZ)]
      refine integralZ_congr fun x _ => ?_
      rw [← circleZ_translate (-(x/2)) p2 l2]
      exact integralZ_congr fun _ _ => congrArg f (by karith)
    _ = _ := by
      rw [integralZ_swap_finite]
      · simp only [circleZ_translate _ p l, circleZ_const]
      · exact (LiftsOn.id.fst.add ((LiftsOn.const _).mul LiftsOn.id.snd)).post l

theorem wt_avg [CLogTheory] : integralZ circleZ Point.wt = 1 := by
  have t : integralZ circleZ heat = 1 := by unfold heat; simpa [hit] using hit_const (1:K) 0
  rw [show Point.wt = _ from funext wt, double heat_lifts heat_per, t]

theorem warm_two {f : K → K} (l : Lifts f) (p : PeriodicAngle f) :
    warm f = ∫ᶻ θ, Point.wt θ * f (-2*θ) ∂circleZ := by
  simp only [wt]
  exact (double (heat_lifts.mul l) (heat_per.mul p)).symm

variable {F : Node → Node → K}

omit [IntegrationTheory] [GenericTheory] in
theorem Rotor.strong_per (r : Rotor F) (φ) :
    PeriodicAngle (pass F .broad .narrow φ) := by
  intro t n i
  rw [pass, show φ-(t+2*K.pi*n) = φ-t+2*K.pi*(-n) by karith]
  exact (r.right (a := br φ) (broad_active _) (narrow_active _)) _ i.neg

def sweepPair (F : Node → Node → K) (φ t) :=
  F (br φ) (nr (φ+2*t))

theorem Rotor.strong (r : Rotor F) (φ) :
    orbit F .broad .narrow φ =
      ∫ᶻ t, Point.wt t * sweepPair F φ t ∂circleZ := by
  rw [orbit, warm_two (r.pass_lifts (broad_active _) (narrow_active _) φ) (r.strong_per _)]
  simp only [pass, neg_mul, sub_neg_eq_add]; rfl

omit [IntegrationTheory] [GenericTheory] in
theorem Rotor.sweep (r : Rotor F) (φ) : Lifts (sweepPair F φ) :=
  ((LiftsOn.const φ).pair ((LiftsOn.const φ).add ((LiftsOn.const (2:K)).mul .id))).post
    (r.lifts (broad_active _) (narrow_active _))

theorem Rotor.advance (r : Rotor F) {φ : K} {M} {g}
    (l : Lifts g)
    (k : ∀ t, sweepPair F φ t - g t ≲ₖ M) :
    orbit F .broad .narrow φ - ∫ᶻ t, Point.wt t * g t ∂circleZ ≲ₖ M := by
  rw [r.strong, ← integralZ_sub]
  exact (Toll.ofVal ((wt_lifts.mul (r.sweep φ)).sub (wt_lifts.mul l))
    (fun t => by rw [← mul_sub]; kgrow [k t, wt_bound t])).avg

end

/-! ## Testing the oscillator response -/

section
open ZoomCalc Ultra Hart Reel Pack

variable [Request] [Design] [Block]

theorem Rotor.neg {F} (k : Rotor F) : Rotor (fun a b => -F a b) := by
  simpa only [zero_sub] using (Rotor.const 0).sub k

def sampleBand (r φ) (z : Orbital) (t) :=
  dto r φ t * (Point.rotB t z V).re

theorem Q_bn (φ t z) : Q (br φ) (nr (φ+2*t)) V z = (Point.rotB t z V).re := by
  rw [Q, show θ _ _ = t from ?_]
  change (-1)*(φ-(φ+2*t))/2 = t
  karith

theorem A_br (χ φ) : A χ (br φ) = -χ φ := neg_one_mul _
theorem A_nr (χ φ) : A χ (nr φ) = χ φ := one_mul _

theorem bar_bound (r φ) : bar r φ ≲ₖ 1 := by kgrow [abs_bar (r := r) φ]

theorem A_bound (r a) : A (bar r) a ≲ₖ 1 := by
  unfold A Species.σ
  split <;> kgrow [bar_bound r a.φ]

theorem sample_eq (r φ z t) :
    sampleBand r φ z t =
      bar r (φ+2*t) * Q (br φ) (nr (φ+2*t)) V z := by rw [Q_bn]; rfl

variable [Point.Spectral] [ForceTheory]
  {z : Orbital}

theorem sample_lifts (k : Band 0 z) (r φ) :
    Lifts (sampleBand r φ z) := by
  have v := Point.Spectral.tame.band
  have t : Lifts (fun θ => qTest θ V z) :=
    liftsOn_qTest (LiftsOn.id.snd.post v.lifts) (LiftsOn.id.snd.post k.lifts)
      (fun _ _ => v) (fun _ _ => k) .id
  exact (((LiftsOn.const φ).add ((LiftsOn.const _).mul .id)).post bar_lifts).mul t.re

variable [IntegrationTheory] [Point.Kernel] {r : K}

omit [ForceTheory] [IntegrationTheory] in
theorem Bar.sample (j : Bar r) (k : SoftZ z) (φ) :
    ∫ᶻ t, Point.wt t * sampleBand r φ z t ∂circleZ = ping r φ z := by
  rw [j.qeq k]
  simp only [sampleBand, mul_assoc]

variable [GenericTheory] [KIPTheory]

omit [Point.Spectral] [ForceTheory] [IntegrationTheory] [Point.Kernel] [GenericTheory] in
theorem ip_const_lifts {u : K → Orbital} (k : Clear 0 u) (l : SoftZ z) :
    Lifts (fun φ => kip2 (u φ) z) := by
  obtain ⟨q, l⟩ := l
  have m : Clear (max 0 q) u :=
    ⟨k.lifts, fun φ i => (k.band φ i).mono (le_max_left ..) (le_max_left ..)⟩
  exact m.ip ⟨LiftsOn.id.snd.post l.lifts, fun _ _ =>
    l.mono (le_max_right ..) (le_max_right ..)⟩

variable [Selection] [Limit] [Hart.Theory]
  {p : Reel} {v : States}

def forceEdge (p : Reel) r (v : States) a b :=
  knock p (bar r) a b (atN v a)

def result (r) (v : States) (φ) :=
  -ping r φ (v .broad φ)

omit [ForceTheory] [IntegrationTheory] [GenericTheory] in
theorem Tug.ready (g : Tug p v) (j : Bar r) : Lifts (result r v) :=
  (j.ping_lifts (fun _ l => ip_const_lifts (g.wave.covered _ (broad_active _)) l)).neg

omit [ForceTheory] in
theorem Tug.result_bound (g : Tug p v) (j : Bar r) :
    |avg (result r v)| ≤ rms v .broad * span (amplitude r) := by
  have m := g.length_lifts (broad_active _)
  refine le_trans (abs_integralZ_le_integralZ_abs
    ((g.ready j).restrict _).integrableZ) ?_
  refine le_trans ?_ ((le_abs_self _).trans (Dens.cs m j.amplitude_lifts))
  refine integralZ_mono ((g.ready j).abs.restrict _).integrableZ
    ((m.mul j.amplitude_lifts).restrict _).integrableZ (fun φ _ => ?_)
  rw [result, abs_neg]
  exact j.ping_bound (g.soft (br φ) (broad_active _)) φ

def floorSize (v : States) (i) := depth i • length v i

variable [Loom] [Stages] [QuadTheory] [SobTheory]

namespace Stock

variable (h : Stock p) (j : Bar r) (g : Tug p v)
include h g

omit [SobTheory] [Point.Spectral] [ForceTheory] [Point.Kernel] in
theorem force_rotor (j : Bar r) : Rotor (forceEdge p r v) := by
  unfold forceEdge knock; simp only [div_eq_mul_inv]
  exact ((j.pitch.rotor.swap.mul (h.D_rotor g.wave [])).neg).add
    (((j.pitch.rotor.sub j.pitch.rotor.swap).mul (.const _)).mul (h.D_rotor g.wave [.s]))

omit [Point.Spectral] [Point.Kernel] in
theorem force_bound {a b} (e : Link a b) :
    forceEdge p r v a b ≲ₖ depth a.i * knorm2 (atN v a) := by
  rw [forceEdge, knock]
  have m := g.soft a e.ok
  have o := g.tangent a e.ok
  kgrow [A_bound r a, A_bound r b,
    h.d_depth (d := []) e.sees (by simp) m o,
    h.d_depth (d := [.s]) e.sees (by simp) m o]

omit [Point.Spectral] [Point.Kernel] in
theorem force_nr (φ ψ) :
    forceEdge p r v (nr φ) (br ψ) ≲ₖ slipRoot * floorSize v .narrow φ := by
  rw [forceEdge, knock]
  change _ ≲ₖ slipRoot * (slip * knorm2 (atN v (nr φ)))
  have m := g.soft (nr φ) (narrow_active _)
  have o := g.tangent (nr φ) (narrow_active _)
  have e : (nr φ).sees (br ψ) := Finset.mem_filter.mpr ⟨broad_active _, show true ≠ false by decide⟩
  kgrow [A_bound r (nr φ), A_bound r (br ψ),
    h.d_narrow (d := []) rfl e (by simp) m o,
    h.d_narrow (d := [.s]) rfl e (by simp) m o, slipRoot_pow, slipRoot_tiny]

omit [IntegrationTheory] [Point.Kernel] [KIPTheory] [QuadTheory] in
theorem force_local (φ t) :
    sweepPair (forceEdge p r v) φ t - (-sampleBand r φ (v .broad φ) t) ≲ₖ
      slipRoot * floorSize v .broad φ := by
  rw [sweepPair, forceEdge, knock, sample_eq, A_nr, add_sub_right_comm,
    ← neg_sub', ← mul_sub]
  have m := g.soft (br φ) (broad_active _)
  have o := g.tangent (br φ) (broad_active _)
  change _ ≲ₖ slipRoot * (1 * knorm2 (atN v (br φ)))
  rw [show v .broad φ = atN v (br φ) from rfl]
  kgrow [h.d_bn (φ+2*t) m o, h.ds_bn (φ+2*t) m o, A_bound r (br φ), bar_bound r (φ+2*t)]

include j

theorem force_advance (φ) :
    orbit (forceEdge p r v) .broad .narrow φ - result r v φ ≲ₖ slipRoot * floorSize v .broad φ := by
  have k := g.wave.band _ (broad_active _) φ
  rw [result, ← j.sample k.softZ, ← integralZ_neg]
  simp only [← mul_neg]
  exact (h.force_rotor g j).advance (sample_lifts k r φ).neg (h.force_local g φ)

theorem force_strike :
    Strike p (floorSize v) (costRoot p v) (forceEdge p r v) (result r v) where
  rotor := h.force_rotor g j
  size I := by
    rw [floorSize, span_smul, abs_of_pos (depth_pos _), ← mul_assoc]
    exact h.rms_bound g I
  lifts I := (LiftsOn.const _).mul (g.length_lifts I)
  coarse := h.force_bound g
  fine := h.force_nr g
  ready := g.ready j
  strike := h.force_advance j g

theorem echo_test :
    echo p (bar r) v - avg (result r v) ≲ₖ slipRoot * costRoot p v :=
  (h.force_strike j g).extract h

variable (e : costForm p v v = echo p (bar r) v)
include e

theorem root_unit : costRoot p v ≲ₖ 1 := by
  have R : rms v .broad ≲ₖ costRoot p v := by
    have b := h.rms_bound g (broad_active false)
    rw [show depth .broad = 1 by rfl] at b
    kgrow [b, h.mass_b, h.mass_pos (broad_active false)]
  have P : span (amplitude r) ≲ₖ 1 := by
    kgrow [j.amplitude_span, j.packet_bound.1, j.packet_bound.2]
  kgrow [R, P, g.result_bound j, h.echo_test j g, slipRoot_tiny, h.cost_sq g, e]

/-- Correction cannot consume all of the ruling gap.
The diagonal cost pays the broad oscillator gap, up to small errors,
while forcing it costs the packet norm. -/
theorem cost_limit :
    costForm p v v ≤ (1/4)/0.49 * packetK r + 0.001 := by
  have z := h.root_unit j g e
  have a := broad_active false
  have R : rms v .broad ≲ₖ 1 := by
    have b := h.rms_bound g a
    rw [show depth .broad = 1 by rfl] at b
    kgrow [b, h.mass_b, h.mass_pos a, z]
  obtain ⟨c, _, _, c_eq, d⟩ := h.gap g a
  rw [show depth .broad = 1 by rfl, one_pow, mul_one] at d
  have er : 0.49 - mass p .broad*c ≺ₖ 1 := by
    have u : mass p .broad-1 ≲ₖ mu := h.mass_main true
    rw [c_eq rfl,
      show ∀ x y : K, 0.49 - x*(0.49-y) = x*y-0.49*(x-1) from fun _ _ => by karith]
    kgrow [u, h.mass_b, slipRoot_tiny, mu_tiny]
  have error : (0.49 - mass p .broad*c) * rms v .broad ^2 +
      2 * (costForm p v v - avg (result r v)) ≤ 0.001 := by
    rw [e]
    kgrow [h.echo_test j g, z, er, R, slipRoot_tiny]
  have n := (le_abs_self _).trans (g.result_bound j)
  karith [error, d, n, j.amplitude_span,
    sq_nonneg (0.49 * rms v .broad - span (amplitude r))]

end Stock
end

/-! ## Direct contribution -/

open ZoomCalc Ultra Hart Reel Pack Finset

variable [Request] [Design] [Block] [IntegrationTheory]

theorem Pitch.warm_zero {χ} (k : Pitch χ) (a : Node) (i : Species) :
    warm (fun t => A χ (a.opp i t)) = 0 := by
  have l : Lifts (fun t => χ (a.φ-t)) :=
    ((LiftsOn.const _).sub .id).post k.lifts
  have p : PeriodicAngle (fun t => χ (a.φ-t)) := by
    intro t n I
    dsimp; rw [show a.φ-(t+2*K.pi*n) = a.φ-t+2*K.pi*(-n) by karith, k.periodic _ I.neg]
  have z := circleZ_translate (-K.pi) (heat_per.mul p) (heat_lifts.mul l)
  have e t : heat (t+ -K.pi) * χ (a.φ-(t+ -K.pi)) =
      2*χ (a.φ-t) - heat t*χ (a.φ-t) := by
    rw [show a.φ-(t+ -K.pi) = a.φ-t+K.pi by karith, k.half,
      heat, heat, K.cos_add, K.cos_neg, K.sin_neg, K.sin_pi, K.cos_pi]
    karith
  simp only [e, integralZ_sub, integralZ_const_mul, circ_rev k.periodic k.lifts a.φ, k.zero] at z
  have t : warm (fun t => χ (a.φ-t)) = 0 := by unfold warm; karith [z]
  simp only [A, Node.opp, warm_mul, t, mul_zero]

variable [Selection] {χ : Wire} {p : Reel}

theorem Pitch.warm_toss (k : Pitch χ) (c : Node → Species → K) :
    toss p (fun a b => c a b.i * A χ b) = 0 := by
  have e a : pull p a (fun b => c a b.i * A χ b) = 0 := by
    rw [pull]
    refine sum_eq_zero fun i _ => ?_
    change _ * warm (fun t => c a i * A χ (a.opp i t)) = 0
    rw [warm_mul, k.warm_zero, mul_zero, mul_zero]
  simp [toss, e, rink]

def dust (p : Reel) a b := (-1/4)*(bulk p a b - 1/4)

def arrow (a : Node) := 1 - a.i.σ

variable [Limit] [Hart.Theory]

def send (p : Reel) χ a b := A χ a * A χ b * throw p a b

def keep (p : Reel) a b := throw p a b - dust p a b

def direct (p : Reel) χ a b :=
  arrow a * (A χ a * A χ b * keep p a b) +
  A χ a * A χ a * rebound p a b

variable [Loom] [Stages] [GenericTheory] [QuadTheory] [KIPTheory]

namespace Stock
variable (h : Stock p) (k : Pitch χ)
include h k

omit [IntegrationTheory] in
theorem direct_rotor : Rotor (direct p χ) := by
  have d : Rotor (dust p) := Rotor.spot (fun i j => dust p ⟨i, 0⟩ ⟨j, 0⟩)
  exact ((Rotor.spot (fun i _ => 1-i.σ)).mul
      ((k.rotor.mul k.rotor.swap).mul (h.throw_rotor.sub d))).add
        ((k.rotor.mul k.rotor).mul h.rebound_rotor)

theorem vanish :
    toss p (fun a b => a.i.σ * send p χ a b) = 0 := by
  have r : Rotor (fun a b => a.i.σ * send p χ a b) :=
    (Rotor.spot (fun i _ => i.σ)).mul ((k.rotor.mul k.rotor.swap).mul h.throw_rotor)
  have e : toss p (fun a b => b.i.σ * send p χ b a) =
      (-1) * toss p (fun a b => a.i.σ * send p χ a b) := by
    rw [← toss_mul]
    exact toss_congr fun _ _ e => by rw [send, send, e.sees.sign, h.throw_rev e.sees]; karith
  rw [r.flip] at e
  karith [e]

theorem direct_eq :
    toss p (fun a b => A χ a * relay p χ a b) = toss p (direct p χ) := by
  let c (a : Node) i := arrow a * (A χ a * dust p a ⟨i, 0⟩)
  calc
    _ = toss p (direct p χ) +
        toss p (fun a b => c a b.i * A χ b) +
        toss p (fun a b => a.i.σ * send p χ a b) := by
      rw [← toss_add, ← toss_add]
      exact toss_congr fun _ _ _ => by
        simp only [relay, direct, keep, send, c, arrow, dust, bulk]
        karith
    _ = _ := by rw [h.vanish k, k.warm_toss c, add_zero, add_zero]

omit k

omit [IntegrationTheory] [QuadTheory] [KIPTheory] in
theorem keep_eq (a b) :
    keep p a b = (-1/4)*red p [] a b (state p a) +
      (1/64)*L p [.s, .s] a b := by
  simp [keep, throw, dust, red, h.proj_self, L]
  karith

variable [SobTheory] [ForceTheory]

theorem direct_bound (r a b) :
    direct p (bar r) a b ≲ₖ 1 := by
  rw [direct, h.keep_eq, rebound]
  have t d (l : .angle ∉ d) (n : d ≠ []) : L p d a b ≲ₖ 1 := by
    simpa [red, L, n] using h.state_red_bound a b l
  have ar : arrow a ≲ₖ 1 := by
    unfold arrow Species.σ; split <;> kgrow []
  kgrow [t [.s] (by simp) (by simp), t [.s, .s] (by simp) (by simp), ar,
    A_bound r a, A_bound r b, h.state_red_bound a b (d := []) (by simp)]

omit [IntegrationTheory] [KIPTheory] in
theorem direct_nr (r φ ψ) :
    direct p (bar r) (nr φ) (br ψ) ≲ₖ slipRoot := by
  have e : (nr φ).sees (br ψ) := Finset.mem_filter.mpr
    ⟨broad_active _, show true ≠ false by decide⟩
  have l : L p [.s] (nr φ) (br ψ) = -(L p [.s] (br ψ) (nr φ)-1) := by
    rw [h.L_rev e]
    exact (h.L_t.trans (neg_sub ..).symm)
  rw [direct, show arrow (nr φ) = 0 from sub_self _, zero_mul, zero_add, rebound, l, h.L_ss e]
  kgrow [h.ls_bn ψ φ, h.lss_bn ψ φ, A_bound r (nr φ)]

variable [Point.Spectral]

omit [IntegrationTheory] [QuadTheory] [KIPTheory] in
theorem direct_local (r φ t) :
    sweepPair (direct p (bar r)) φ t -
      ((1/2) * bar r φ * sampleBand r φ V t +
        (3/32)* bar r φ*bar r φ)
        ≲ₖ slipRoot := by
  let ψ := φ+2*t
  let a := br φ
  let b := nr ψ
  have u : keep p a b - (-1/4)*Q a b V V ≲ₖ slipRoot := by
    rw [h.keep_eq, add_sub_right_comm, ← mul_sub]
    dsimp only [a, b]
    kgrow [h.L_bn φ ψ, h.lss_bn φ ψ]
  have v : rebound p a b - 3/32 ≲ₖ slipRoot := by
    rw [rebound, sub_right_comm, ← mul_sub_one]
    dsimp only [a, b]
    kgrow [h.ls_bn φ ψ, h.lss_bn φ ψ]
  have s : sweepPair (direct p (bar r)) φ t -
      ((1/2) * bar r φ * sampleBand r φ V t + (3/32)* bar r φ*bar r φ) =
      (-2)*bar r φ*bar r ψ*(keep p a b - (-1/4)*Q a b V V) +
      bar r φ*bar r φ*(rebound p a b-3/32) := by
    rw [sample_eq, sweepPair, direct, A_br, A_nr, show arrow (br φ) = 1- -1 by rfl]
    dsimp only [a, b, ψ]; karith
  rw [s]
  kgrow [u, v, bar_bound r φ, bar_bound r ψ]

def resting (r φ) :=
  (1/2) * bar r φ * ping r φ V + (3/32) * bar r φ * bar r φ

variable [Point.Kernel] [CLogTheory] {r : K} (j : Bar r)
include j

theorem direct_advance (φ) :
    orbit (direct p (bar r)) .broad .narrow φ - resting r φ ≲ₖ slipRoot := by
  let α := (1/2)*bar r φ
  let β := (3/32) *bar r φ*bar r φ
  have e : resting r φ =
      ∫ᶻ t, Point.wt t * (α * sampleBand r φ V t + β) ∂circleZ := by
    simp only [mul_add, mul_left_comm _ α, integralZ_add, integralZ_const_mul, integralZ_mul_const,
      wt_avg, one_mul, j.sample Point.Spectral.soft]
    rfl
  rw [e]
  exact (h.direct_rotor j.pitch).advance
    (((LiftsOn.const _).mul (sample_lifts Point.Spectral.tame.band _ _)).add (.const _))
    (h.direct_local r φ)

theorem direct_strike :
    Strike p (fun _ _ => 1) 1 (direct p (bar r)) (resting r) where
  rotor := h.direct_rotor j.pitch
  size I := by
    rw [span_const]
    kgrow [h.mass_small I, h.mass_pos I]
  lifts _ := .const _
  coarse _ := h.direct_bound _ _ _
  fine φ ψ := by rw [mul_one]; exact h.direct_nr _ _ _
  ready := (((LiftsOn.const _).mul bar_lifts).mul (j.ping_lifts (fun _ _ => .const _))).add
    (((LiftsOn.const _).mul bar_lifts).mul bar_lifts)
  strike φ := by rw [mul_one]; exact h.direct_advance j _

theorem direct_limit :
    toss p (direct p (bar r)) - (testBand r /4 + 3/64) ≲ₖ slipRoot := by
  have e : integralZ circleZ (resting r) = testBand r /4 + 3/64 := by
    unfold resting
    simp only [mul_assoc, integralZ_add, integralZ_const_mul]
    change _ * dot (bar r) (fun φ => ping r φ V) + _ * dot (bar r) (bar r) = _
    rw [j.tap_packet, j.sq]; karith
  simpa only [mul_one, e] using (h.direct_strike j).extract h

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

def rate (p : Reel) (r : K) := costForm p (chord p (bar r)) (chord p (bar r))

omit [CLogTheory] in
theorem rate_range :
    rate p r ∈ Set.Icc 0 ((1/4)/0.49 * packetK r + 0.001) :=
  let g := h.tug j.pitch
  ⟨h.cost_nonneg g, h.cost_limit j g (h.resonance j.pitch g).symm⟩

/-- Reduced multiplier with its three contributions isolated:
classical tail, direct term, relaxation term. -/
theorem isolation (n : Level p) :
    notch p r - (- (1/2)*tooth r + testBand r/2 + 3/32 + rate p r) ≲ₖ slipRoot := by
  rw [notch, h.strike n j.pitch j.pitch, j.dot_hit, h.direct_eq j.pitch]
  unfold rate
  have e := h.direct_limit j
  convert (KBound.mul (show (2:K) ≲ₖ 1 from by kgrow []) e) using 1
  · karith
  · rw [one_mul]

/-- Strict detuning of every nonzero even harmonic. This is where
both the sign and the numerical margin in the limiting point-band
test matter. -/
theorem interval (n : Level p) :
    1/4 - notch p r ∈ Set.Icc 0.01 2 := by
  have a : |notch p r - (- (1/2)*tooth r + testBand r/2 + 3/32 + rate p r)| ≤ 0.001 := by
    kgrow [h.isolation j n, slipRoot_tiny]
  have t := j.two
  have u : tooth r ≤ 1 := by
    have d : 1 ≤ 2*|r| * (r^2-1) := by
      rw [← sq_abs]
      exact one_le_mul_of_one_le_of_one_le (by karith [t])
        (by karith [pow_le_pow_left₀ (by norm_num) t 2])
    exact (div_le_one (zero_lt_one.trans_le d)).mpr d
  constructor
  · karith [(abs_le.mp a).2, j.saving, (h.rate_range j).2]
  · karith [(abs_le.mp a).1, u, (abs_le.mp j.test_bound).1, (h.rate_range j).1]

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian
