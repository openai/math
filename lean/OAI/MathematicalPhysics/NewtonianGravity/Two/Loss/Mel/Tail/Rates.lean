module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Gravity
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.OrbitBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Elliptic elements and equations for the bound tail

We set up the eccentric-anomaly system used in `Late`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff RealInnerProductSpace
    OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
## Elliptic elements

Parametrize by eccentric anomaly. Position and coefficients in the
symplectic form are periodic; we represent these using functions of a
pulse (cosine and sine).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

namespace Tail

abbrev Pulse := ℝ × ℝ

def pulse (a : ℝ) : Pulse := (Real.cos a, Real.sin a)

def shift (r : Pulse) (t : ℝ) : Pulse :=
  (Real.cos t * r.1 - Real.sin t * r.2,
    Real.sin t * r.1 + Real.cos t * r.2)

lemma pulse_add (t a : ℝ) : pulse (t + a) = shift (pulse a) t := by
  simp [pulse, shift, Real.cos_add, Real.sin_add]

lemma cd_pulse : ContDiff ℝ ω pulse := by unfold pulse; cd

lemma norm_pulse (a : ℝ) : ‖pulse a‖ ≤ 1 := by
  simp [pulse, Prod.norm_def, Real.abs_cos_le_one, Real.abs_sin_le_one]

abbrev Anom := ℝ × Elem

def universal (q : Anom) : ℝ := q.1 / √q.2.2

def freq (f : ℝ) : ℝ := f * √f

def clock (q : Anom) : ℝ := (q.1 - q.2.ecc * Real.sin q.1) / freq q.2.2

def pair (q : Anom) : Pair := q.2.pair (universal q)

abbrev PE := Pulse × Elem

def compact (q : Anom) : PE := (pulse q.1, q.2)

def A (p : PE) : ℝ := (1 - p.2.ecc * p.1.1) / freq p.2.2

def B (p : PE) : ℝ := (p.2.2 * p.2.1.2 / p.2.ecc * p.1.2) / freq p.2.2

def Y (p : PE) : V 2 :=
  ((p.2.ecc - p.1.1) / p.2.2) • p.2.axis - (p.1.2 / √p.2.2) • p.2.twist

structure Ell (b : Elem) : Prop where
  valid : b.Valid
  pos : 0 < b.2

lemma cd_compact : ContDiff ℝ ω compact := by unfold compact; cd [cd_pulse]

namespace Ell

variable {b : Elem} (h : Ell b)
include h

lemma eventually : ∀ᶠ c in 𝓝 b, Ell c := by
  filter_upwards [h.valid.eventually, continuous_snd.continuousAt.eventually
    (lt_mem_nhds h.pos)]
  exact fun _ => Ell.mk

lemma sqrt : 0 < √b.2 := Real.sqrt_pos.2 h.pos

lemma freq_pos : 0 < freq b.2 := mul_pos h.pos h.sqrt

lemma ecc_le_one : b.ecc ≤ 1 := by
  unfold Elem.ecc
  est [h.pos]

lemma cd_ecc : ContDiffAt ℝ ω Elem.ecc b := by
  unfold Elem.ecc
  cd
  exact ne_of_gt h.valid

lemma energy : b.energy < 0 := by unfold Elem.energy; est [h.pos]

omit h in
lemma mul_energy (b : Elem) : -2 * b.energy = b.2 := by unfold Elem.energy; vector

end Ell

namespace Ell

variable {p : PE} (h : Ell p.2)
include h

lemma cd_A : ContDiffAt ℝ ω A p := by
  unfold A freq
  cd [h.cd_ecc]
  · exact h.pos.ne'
  · exact h.freq_pos.ne'

lemma cd_B : ContDiffAt ℝ ω B p := by
  unfold B freq
  cd [h.cd_ecc]
  · exact h.valid.ecc_pos.ne'
  · exact h.pos.ne'
  · exact h.freq_pos.ne'

lemma cd_Y : ContDiffAt ℝ ω Y p := by
  unfold Y
  cd [h.cd_ecc, Elem.cd_axis, Elem.cd_twist]
  all_goals first | exact h.pos.ne' | exact h.sqrt.ne'

end Ell

namespace Ell

variable {q : Anom} (h : Ell q.2)
include h

lemma cd_universal : ContDiffAt ℝ ω universal q := by
  unfold universal
  cd
  · exact h.pos.ne'
  · exact h.sqrt.ne'

lemma cd_clock : ContDiffAt ℝ ω clock q := by
  unfold clock freq
  cd [h.cd_ecc]
  · exact h.pos.ne'
  · exact h.freq_pos.ne'

lemma angle : √q.2.2 * universal q = q.1 := mul_div_cancel₀ _ h.sqrt.ne'

lemma C1 :
    Kepler.C 1 q.2.energy (universal q) = Real.sin q.1 / √q.2.2 := by
  rw [Kepler.C1_of_neg h.energy, mul_energy, h.angle]

lemma C2 :
    Kepler.C 2 q.2.energy (universal q) = (1 - Real.cos q.1) / q.2.2 := by
  have i := Kepler.C0_eq q.2.energy (universal q)
  rw [Kepler.C0_of_neg h.energy, mul_energy, h.angle] at i
  vector [i, mul_energy q.2, h.pos]

lemma peri :
    Kepler.peri 1 q.2.energy q.2.twist = (1 - q.2.ecc) / q.2.2 := by
  have i := Kepler.mul_peri one_pos h.valid.kepler.gamma_pos
  rw [Elem.gamma_eq] at i
  vector [i, mul_energy q.2, h.pos]

lemma time_eq : q.2.time (universal q) = clock q := by
  have i := Kepler.mul_time one_pos h.valid.kepler.gamma_pos (universal q)
  rw [Kepler.drad, Elem.gamma_eq, h.C1] at i
  unfold Elem.time clock freq
  vector [i, h.angle, mul_energy q.2, h.pos, h.sqrt]

lemma rad_eq : q.2.rad (universal q) = A (compact q) * √q.2.2 := by
  rw [Elem.rad, Kepler.rad, h.peri, Elem.gamma_eq, h.C2]
  simp only [A, compact, pulse, freq]
  vector [h.sqrt]

lemma fst_pair : (pair q).1 = Y (compact q) := by
  simp only [pair, Elem.pair, Elem.pos, Kepler.pos, h.peri, h.C2, h.C1, Y, compact, pulse]
  vector

lemma regular_iff : q.2.Regular (universal q) ↔ 0 < A (compact q) := by
  rw [Elem.regular_iff, h.rad_eq, mul_pos_iff_of_pos_right h.sqrt]
  exact and_iff_right h.valid

lemma cd_pair (hq : 0 < A (compact q)) : ContDiffAt ℝ ω pair q := by
  unfold pair
  cd [h.cd_universal, (h.regular_iff.mpr hq).cd_pair]

lemma lower :
    1 - Real.cos q.1 ≤ 2 * freq q.2.2 * A (compact q) := by
  simp only [A, compact, pulse]
  est [Real.cos_le_one q.1, Real.neg_one_le_cos q.1, h.freq_pos, h.ecc_le_one, h.valid.ecc_pos]

lemma nonneg : 0 ≤ A (compact q) := by
  est [h.lower, h.freq_pos, Real.cos_le_one q.1]

lemma pos_of_cos (hc : Real.cos q.1 < 1) : 0 < A (compact q) := by
  est [h.lower, h.freq_pos, hc]

lemma clock_partial (v : Anom) (hv : v.2.2 = 0) :
    fderiv ℝ clock q v = A (compact q) * v.1 + B (compact q) * v.2.1.2 := by
  have d : ContDiffAt ℝ ω freq q.2.2 := by unfold freq; cd; exact h.pos.ne'
  simp only [A, B, compact, pulse]
  unfold clock Elem.ecc
  fd [d]
  · rw [hv, map_zero]
    vector
  · exact ne_of_gt h.valid
  · exact h.freq_pos.ne'

end Ell

def formIn (p : PE) (v w : Anom) : ℝ :=
  v.2.1.1 * w.2.1.2 - w.2.1.1 * v.2.1.2 -
    ((A p * v.1 + B p * v.2.1.2) * w.2.2 - (A p * w.1 + B p * w.2.1.2) * v.2.2) / 2

lemma Ell.canon {q : Anom} (h : Ell q.2) (hq : 0 < A (compact q)) (v w : Anom) :
    pull (canon (V 2)) (fderiv ℝ pair q) v w = formIn (compact q) v w := by
  have i : (fun x : Anom => x.2.time (universal x)) =ᶠ[𝓝 q] clock :=
    (continuous_snd.continuousAt.eventually h.eventually).mono fun x hx => hx.time_eq
  unfold pair
  rw [Elem.pull_pair differentiableAt_snd (h.cd_universal.differentiableAt (by decide))
    (h.regular_iff.mpr hq), i.fderiv_eq]
  have j := h.clock_partial (w.2.2 • v - v.2.2 • w) (by vector)
  simp only [fderiv_snd, ContinuousLinearMap.coe_snd', formIn]
  vector [j]

/-! ### Unit-binding launch and outer free track -/

def initial (p : FP.Param) : Elem := (p.1, 1)

def startX (d : TailData) : V 2 :=
  let p := d.2.2.2
  (free 0 d.2.1 (clock (d.2.2.1, initial p) - p.2.1) ((packet p).impact d.1)).1

def startU (d : TailData) : V 2 := d.2.1 • dir 0

lemma universal_initial (a : ℝ) (p : FP.Param) : universal (a, initial p) = a := by
  simp [universal, initial]

lemma launch_eq (d : TailData) (h : Ell (initial d.2.2.2)) :
    send d = state d.1 (startX d, startU d) (pair (d.2.2.1, initial d.2.2.2)) := by
  have e := Ell.time_eq (q := (d.2.2.1, initial d.2.2.2)) h
  rw [universal_initial] at e
  simp only [send, launch, startX, Coords.clock, pair]
  rw [Coords.elem_zero, universal_initial, ← e]; rfl

def radial (a : ℝ) := a - Real.sin a

lemma radial_zero : radial 0 = 0 := by simp [radial]

lemma radial_deriv (a : ℝ) : HasDerivAt radial (1 - Real.cos a) a := by
  unfold radial; cd; vector

lemma radial_top : Tendsto radial atTop atTop :=
  tendsto_atTop_mono (f := fun a => a - 1)
    (fun a => sub_le_sub_left (Real.sin_le_one a) a) (tendsto_atTop_add_const_right _ (-1) tendsto_id)

lemma ell_zero : Ell (initial 0) :=
  ⟨by simp [Elem.Valid, initial], one_pos⟩

lemma clock_initial (a : ℝ) (p : FP.Param) :
    clock (a, initial p) = a - (initial p).ecc * Real.sin a := by
  simp [clock, initial, freq]

lemma clock_zero (a : ℝ) : clock (a, initial 0) = radial a := by
  rw [clock_initial]
  simp [initial, radial, Elem.ecc]

lemma radial_mono : StrictMono radial := by
  let b := initial 0
  have e : b.time = radial := by
    funext a
    have i := Ell.time_eq (q := (a, initial 0)) ell_zero
    rw [universal_initial, clock_zero] at i
    exact i
  rw [← e]
  exact Kepler.strictMono_time one_pos ell_zero.valid.kepler.gamma_pos

lemma cd_initial : ContDiff ℝ ω initial := by unfold initial; cd

lemma cd_startX (t : ℝ) : ContDiffAt ℝ ω startX (0, 1, t, 0) := by
  unfold startX
  let i := (packet 0).impact 0
  let s := clock (t, initial 0) - ((0 : FP.Param).2.1)
  unfold Coords.impact packet Coords.j Coords.l Coords.z
  cd [cd_initial, Ell.cd_clock (q := (t, initial 0)) ell_zero, cd_free 0 s i one_ne_zero]
  rfl

lemma cd_startU : ContDiff ℝ ω startU := by unfold startU; cd

def track (a : ℝ) (p : FP.Param) : V 2 :=
  (clock (a, initial p) - p.2.1) • dir 0 - p.2.2 • tans 0

lemma startX_track (a : ℝ) (p : FP.Param) : startX (0, 1, a, p) = track a p := by
  simp [startX, free, track, Coords.impact, Coords.j, packet]

lemma track_zero (a : ℝ) : track a 0 = radial a • dir 0 := by
  simp [track, clock_zero]

lemma A_initial (a : ℝ) (p : FP.Param) :
    A (compact (a, initial p)) = 1 - (initial p).ecc * Real.cos a := by
  simp [A, compact, initial, pulse, freq]

lemma deriv_track (t h : ℝ) (p : FP.Param) :
    HasDerivAt (fun u => track (t + u) p) (A (compact (t + h, initial p)) • dir 0) h := by
  simp only [track, A_initial, clock_initial]
  cd
  vector

lemma cos_small {x : ℝ} (h : 0 < x) (g : x < 1) : Real.cos x < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨h.le, by est [g, Real.two_le_pi]⟩ h

lemma cos_punctured (t h : ℝ) :
    ∀ᶠ k in 𝓝 h, k ≠ h → Real.cos (t + k) < 1 := by
  rcases (Real.cos_le_one (t + h)).lt_or_eq with hh | hh
  · filter_upwards [(Real.continuous_cos.comp (continuous_const.add continuous_id')).continuousAt.eventually
      (gt_mem_nhds hh)] with k hk
    exact fun _ => hk
  have s : Real.sin (t + h) = 0 := by
    have a := Real.sin_sq_add_cos_sq (t + h)
    rw [hh] at a
    simpa using a
  filter_upwards [Metric.ball_mem_nhds h one_pos] with k hk
  rw [Metric.mem_ball, Real.dist_eq] at hk
  intro n
  rw [show t + k = t + h + (k - h) by ring, Real.cos_add, hh, s, zero_mul, one_mul, sub_zero,
    ← Real.cos_abs]
  exact cos_small (abs_pos.mpr (sub_ne_zero.mpr n)) hk

end Tail

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## The anomaly-time equations

In scaled variables. Store separately

* `rate`, converts anomaly time to physical time after division by e³;
* `accel`, `response`, giving the derivatives of velocity and elliptic elements
  after factoring off the suitable smallness/decay.

The independent variable is eccentric anomaly. In the formulas for
the rates there is an extra compactifying scale s multiplying outer
position. This keeps the arguments and the regularity cutoffs uniform,
even over the infinite forward tail. In checking the formula for the
derivative of the Hamiltonian, that auxiliary scale can be held fixed.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

namespace Tail

/-! ### The potential with the pulse as an argument -/

def nudge (p : PE) (w : Anom) : PE :=
  ((-p.1.2 * w.1, p.1.1 * w.1), w.2)

lemma compact_deriv (q w : Anom) :
    fderiv ℝ compact q w = nudge (compact q) w := by
  unfold nudge compact pulse
  fd

lemma cd_nudge : ContDiff ℝ ω (fun p : PE × Anom => nudge p.1 p.2) := by
  unfold nudge
  cd

abbrev Probe := ℝ × V 2 × PE

variable (m : Model)

def grav (p : Probe) := m.pot p.1 (p.2.1, Y p.2.2)
def tidal (p : Probe) := m.tide p.1 (p.2.1, Y p.2.2)

open InnerProductSpace

def forceX (p : Probe) :=
  (toDual ℝ (V 2)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (fderiv ℝ (fun x => grav m (p.1, x, p.2.2)) p.2.1)

def K (p : Probe) (v : Anom) :=
  fderiv ℝ (tidal m) p (0, 0, nudge p.2.2 v)

structure Clear (p : Probe) : Prop where
  ell : Ell p.2.2.2
  safe : m.Safe p.1 (p.2.1, Y p.2.2)

variable {m}

namespace Clear

variable {p : Probe} (h : Clear m p)
include h

lemma eventually : ∀ᶠ q in 𝓝 p, Clear m q := by
  have d : ContDiffAt ℝ ω (fun q : Probe => (q.1, q.2.1, Y q.2.2)) p := by
    cd [h.ell.cd_Y (p := p.2.2)]
  filter_upwards [d.continuousAt.eventually h.safe.eventually,
    continuous_snd.snd.snd.continuousAt.eventually h.ell.eventually] with q a b
  exact ⟨b, a⟩

lemma cd_grav : ContDiffAt ℝ ω (grav m) p := by
  unfold grav
  cd [h.safe.cd_pot, h.ell.cd_Y (p := p.2.2)]

lemma cd_tidal : ContDiffAt ℝ ω (tidal m) p := by
  unfold tidal
  cd [h.safe.cd_tide, h.ell.cd_Y (p := p.2.2)]

lemma cd_forceX : ContDiffAt ℝ ω (forceX m) p := by
  unfold forceX
  cd [h.cd_grav]

lemma cd_K (v : Anom) : ContDiffAt ℝ ω (fun p => K m p v) p := by
  unfold K
  cd [h.cd_tidal, cd_nudge]

lemma derivative (v : V 2) (w : Anom) :
    fderiv ℝ (grav m) p (0, v, nudge p.2.2 w) =
      ⟪forceX m p, v⟫ + p.1 ^ 2 * K m p w := by
  have i : grav m =ᶠ[𝓝 p] (fun q => m.mono q.2.1 + q.1 ^ 2 * tidal m q) :=
    h.eventually.mono fun _ k => k.safe.expand
  have a := DFunLike.congr_fun (i.fderiv_eq (𝕜 := ℝ)) (0, 0, nudge p.2.2 w)
  fd rhs [m.cd_mono h.safe.ne, h.cd_tidal] at a
  have b : ⟪forceX m p, v⟫ = fderiv ℝ (grav m) p (0, v, 0) := by
    change ⟪(toDual ℝ (V 2)).symm (fderiv ℝ (fun x => grav m (p.1, x, p.2.2)) p.2.1), v⟫ = _
    rw [toDual_symm_apply]
    fd [h.cd_grav]
  rw [b, K]
  vector [a]

end Clear

def dot (u v : Anom) :=
  u.1 * v.1 + u.2.1.1 * v.2.1.1 + u.2.1.2 * v.2.1.2 + u.2.2 * v.2.2

variable (m)

def coeff (p : Probe) : Anom :=
  (K m p (1, 0), (K m p (0, (1, 0), 0), K m p (0, (0, 1), 0)), K m p (0, 0, 1))

lemma K_eq (p : Probe) (v : Anom) : K m p v = dot (coeff m p) v := by
  unfold dot coeff K nudge
  vector

lemma Clear.cd_coeff {m} {p : Probe} (h : Clear m p) : ContDiffAt ℝ ω (coeff m) p :=
  (h.cd_K _).prodMk (((h.cd_K _).prodMk (h.cd_K _)).prodMk (h.cd_K _))

/-! ### Inner anomaly rates -/

def den (p : Probe) : ℝ :=
  1 + p.1 ^ 3 * (2 * (coeff m p).2.2 - B p.2.2 * (coeff m p).2.1.1)

def rate (p : Probe) := A p.2.2 / den m p

/-- Rate of the elliptic elements after removing a factor like the cube
of the nominal distance ratio. -/
def response (p : Probe) : Elem :=
  (((-A p.2.2 * (coeff m p).2.1.2 + B p.2.2 * (coeff m p).1) / den m p,
    rate m p * (coeff m p).2.1.1),
    -2 * (coeff m p).1 / den m p)

def motion (p : Probe) : Anom :=
  (1, p.1 ^ 3 • response m p)

def testIn (p : Probe) (w : Anom) : ℝ :=
  - w.2.2 / 2 - p.1 ^ 3 * K m p w

lemma inner_transport {p : Probe} (h : den m p ≠ 0) (w : Anom) :
    formIn p.2.2 (motion m p) w = rate m p * testIn m p w := by
  unfold formIn motion response rate testIn
  rw [K_eq]
  unfold dot
  have d : den m p = _ := den.eq_def m p
  vector [d, h]

lemma test_motion {p : Probe} (h : den m p ≠ 0) :
    testIn m p (motion m p) = 0 := by
  rw [testIn, K_eq]
  unfold motion response rate dot
  vector [den.eq_def m p, h]

structure Stable (p : Probe) : Prop extends Clear m p where
  pos : 0 < den m p
  bound : 2 * freq p.2.2.2.2 * den m p < 4

lemma den_zero (x : V 2) (r : PE) : den m (0, x, r) = 1 := by simp [den]

lemma stable_zero (x : V 2) (hx : x ≠ 0) (r : Pulse) :
    Stable m (0, x, r, initial 0) :=
  ⟨⟨ell_zero, m.safe_zero hx⟩, by rw [den_zero]; exact one_pos,
    by rw [den_zero]; norm_num [initial, freq]⟩

variable {m}

lemma Clear.cd_den {p : Probe} (h : Clear m p) :
    ContDiffAt ℝ ω (den m) p := by
  unfold den
  cd [h.cd_coeff, h.ell.cd_B (p := p.2.2)]

namespace Stable

variable {p : Probe} (h : Stable m p)
include h

lemma eventually : ∀ᶠ q in 𝓝 p, Stable m q := by
  have d : ContDiffAt ℝ ω (fun q : Probe => 2 * freq q.2.2.2.2 * den m q) p := by
    unfold freq
    cd [h.cd_den]
    exact h.ell.pos.ne'
  filter_upwards [h.toClear.eventually, h.cd_den.continuousAt.eventually (lt_mem_nhds h.pos),
    d.continuousAt.eventually (gt_mem_nhds h.bound)] with q a b c
  exact ⟨a, b, c⟩

lemma cd_rate : ContDiffAt ℝ ω (rate m) p := by
  unfold rate
  cd [h.ell.cd_A (p := p.2.2), h.cd_den]
  exact h.pos.ne'

lemma cd_response : ContDiffAt ℝ ω (response m) p := by
  unfold response
  cd [h.ell.cd_A (p := p.2.2), h.ell.cd_B (p := p.2.2), h.cd_coeff, h.cd_den, h.cd_rate]
  all_goals exact h.pos.ne'

end Stable

/-! ### Pullback of the physical Hamiltonian -/

abbrev Scene := Pair × Anom

def probe (e s : ℝ) (x : Scene) : Probe := (e * s, s • x.1.1, compact x.2)

def encode (e : ℝ) (x : Scene) : Pt 2 := state e x.1 (pair x.2)

def Ordinary (x : Scene) : Prop := 0 < A (compact x.2)

lemma cd_probe (e s : ℝ) : ContDiff ℝ ω (probe e s) := by
  unfold probe
  cd [cd_compact]

variable (m)

/-- Virtual energy (defined also at collision). -/
def value (e : ℝ) (x : Scene) : ℝ :=
  ⟪x.1.2, x.1.2⟫ / 2 - e ^ 2 * x.2.2.2 / 2 - e ^ 3 * grav m (e, x.1.1, compact x.2)

lemma value_aux (e : ℝ) {s : ℝ} (hs : 0 < s) :
    value m e = fun x => ⟪x.1.2, x.1.2⟫ / 2 - e ^ 2 * x.2.2.2 / 2 - e ^ 3 * (s * grav m (probe e s x)) := by
  funext x
  simp only [value, grav]
  rw [m.pot_scale e hs]
  rfl

def accel (p : Probe) := rate m p • forceX m p

lemma Stable.cd_accel {m} {p : Probe} (h : Stable m p) :
    ContDiffAt ℝ ω (accel m) p := h.cd_rate.smul h.cd_forceX

def velocity (e s : ℝ) (x : Scene) : Scene :=
  let p := probe e s x
  ((rate m p • x.1.2, (e ^ 3 * s ^ 2) • accel m p), motion m p)

structure Fine (e s : ℝ) (x : Scene) : Prop extends Stable m (probe e s x) where
  epos : 0 < e
  spos : 0 < s

namespace Fine

variable {m} {e s : ℝ} {x : Scene} (h : Fine m e s x)
include h

lemma elliptic : Ell x.2.2 := h.ell

lemma regular (hx : Ordinary x) : x.2.2.Regular (universal x.2) :=
  h.elliptic.regular_iff.mpr hx

lemma exterior : m.Safe e (x.1.1, (pair x.2).1) := by
  rw [h.elliptic.fst_pair]
  exact Model.Safe.unscale (s := s) h.safe

lemma eventually : ∀ᶠ y in 𝓝 x, Fine m e s y :=
  ((cd_probe e s).continuous.continuousAt.eventually h.toStable.eventually).mono
    fun _ g => ⟨g, h.epos, h.spos⟩

lemma eventually_ord (hx : Ordinary x) : ∀ᶠ y in 𝓝 x, Ordinary y := by
  have d : ContDiffAt ℝ ω (fun y : Scene => A (compact y.2)) x := by
    cd [cd_compact, h.elliptic.cd_A (p := compact x.2)]
  exact d.continuousAt.eventually (lt_mem_nhds hx)

lemma mem (hx : Ordinary x) : encode e x ∈ m.s.dom m.m :=
  Model.mem_state h.epos h.exterior (h.regular hx).pos_ne

lemma H_eq (hx : Ordinary x) : m.s.H m.m (encode e x) = value m e x := by
  have i : Kepler.energy 1 (pair x.2).1 (pair x.2).2 = -x.2.2.2 / 2 :=
    (h.regular hx).energy
  rw [encode, m.H_state h.epos, i, h.elliptic.fst_pair, value, grav, real_inner_self_eq_norm_sq]
  dsimp only
  ring

lemma cd_value : ContDiffAt ℝ ω (value m e) x := by
  rw [value_aux m e h.spos]
  cd [cd_probe e s, h.cd_grav]

lemma derivative (w : Scene) :
    fderiv ℝ (value m e) x w =
      ⟪x.1.2, w.1.2⟫ - (e ^ 3 * s ^ 2) * ⟪forceX m (probe e s x), w.1.1⟫ +
        e ^ 2 * testIn m (probe e s x) w.2 := by
  have d : fderiv ℝ (probe e s) x w = (0, s • w.1.1, nudge (probe e s x).2.2 w.2) := by
    unfold probe
    fd [cd_compact]
    rw [compact_deriv]
  rw [value_aux m e h.spos]
  fd lhs [cd_probe e s, h.cd_grav]
  rw [d, h.toClear.derivative]
  unfold testIn probe
  vector

lemma conserved :
    fderiv ℝ (value m e) x (velocity m e s x) = 0 := by
  rw [h.derivative]
  dsimp only [velocity]
  rw [test_motion m h.pos.ne']
  unfold accel
  vector

lemma cd_encode (hx : Ordinary x) : ContDiffAt ℝ ω (encode e) x := by
  unfold encode state
  cd [h.elliptic.cd_pair hx]

lemma pull_encode (hx : Ordinary x) (v w : Scene) :
    e ^ 3 * pull (form 2) (fderiv ℝ (encode e) x) v w =
      canon (V 2) v.1 w.1 + e ^ 2 * formIn (compact x.2) v.2 w.2 := by
  have d := h.elliptic.cd_pair hx
  unfold encode
  rw [pull_state h.epos differentiableAt_fst (by cd [d]),
    ← h.elliptic.canon hx, pull_apply, pull_apply, pull_apply]
  fd lhs [d]

omit h in
lemma ker_formIn {p : PE} (hp : 0 < A p) (v : Anom)
    (hv : ∀ w, formIn p v w = 0) : v = 0 := by
  unfold formIn at hv
  vector [hp, hv (1, 0), hv (0, (1, 0), 0), hv (0, (0, 1), 0), hv (0, 0, 1)]

lemma reconstruction (hx : Ordinary x) :
    fderiv ℝ (encode e) x (velocity m e s x) =
      (rate m (probe e s x) / e ^ 3) • m.s.vec m.m (encode e x) := by
  have a : m.s.H m.m ∘ encode e =ᶠ[𝓝 x] value m e := by
    filter_upwards [h.eventually, h.eventually_ord hx] with y hy ho
    exact hy.H_eq ho
  refine m.transport ?_ (pow_ne_zero _ h.epos.ne') ((h.cd_encode hx).differentiableAt
    (by decide)) (h.mem hx) a ?_ ?_
  · simp [Scene, Pair, Anom, Elem, V, Module.finrank_prod]
  · intro v hv
    simp only [h.pull_encode hx] at hv
    apply Prod.ext
    · apply (isSymp_canon _).ext_right
      intro w
      simpa [formIn] using hv (w, 0)
    · apply ker_formIn hx
      intro w
      simpa [h.epos.ne'] using hv (0, w)
  · intro w
    rw [h.pull_encode hx, h.derivative]
    dsimp only [velocity]
    rw [canon_apply, show compact x.2 = (probe e s x).2.2 from rfl,
      inner_transport m h.pos.ne']
    unfold accel
    vector

lemma rate_pos (hx : Ordinary x) : 0 < rate m (probe e s x) :=
  div_pos hx h.pos

lemma rate_lower :
    1 - Real.cos x.2.1 ≤ 4 * rate m (probe e s x) := by
  have b : 2 * freq x.2.2.2 * den m (probe e s x) < 4 := h.bound
  change _ ≤ 4 * (A (compact x.2) / den m (probe e s x))
  est [h.elliptic.lower, h.elliptic.nonneg, b, h.pos]

end Fine

end Tail

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
