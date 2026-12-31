module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapForce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Dimple

/-!
# Displacement Ward identities

ADS §hmem, transverse Hartree system. This file proves the dimple interface
(`Mem.Dimple`, result here `Hart.dimpleLaw`). The trick: to read off four
geometric levels in a linearized solution, test it against infinitesimal
displacements. Compare “Which displacements have zero cost?”: these are the four matched displacements surviving
antipodal symmetry. Here we do not classify null vectors; we use these
modes as exact null vectors, also at modulated data. Other side of the picture:
solvability of the *pinned*
system, with a particular choice of stationary branch.

Guide to the proof (`Hart.Displacement`).

* The four rows k move by (dy,dp)/s in one oscillator phase plane,
  where s is species `width`:
  - 0 and 1 horizontal, dy or dp a unit step, constant in longitude ψ;
  - 2 and 3 vertical, respectively (sin ψ, σ cos ψ), (-cos ψ, σ sin ψ),
    before dividing by s; σ is ruling sign.

  `drift` is infinitesimal Weyl translation, skew-adjoint. `motion` is
  the corresponding array Dr u at states u. For interacting species, at
  quadrature angle θ, physical translation in the quadrature coordinate
  is the same on both sides: `measured` and end of `interaction`, using
  θ = σ(ψ−φ)/2 for ψ,φ the two longitudes (φ on the opposite ruling).

* `drift_trap` for two species at a single crossing: when those translations
  agree, drifting the log-trap output equals summing the actions on each input
  (target ket, source ket, source bra). For this commute the drift through
  oscillator rotation. In the rotated coordinates the varying source density
  changes by spatial translation only (`along_cross`; the phase cancels).
  So varying source changes the multiplier by spatial translation in target
  coordinates (`along_pot`, using differentiation through the logarithmic
  potential); conclude by product rule.

  Therefore at stationary u, at active species and any longitude

      (diagonal + exchange)(Dr u) = 0.

  Indeed this is the same single-crossing identity integrated against
  opposite waves, after cancelling costs by stationarity. We prove in
  weak form (`interaction`, `kernel_test`): instead of applying drift to
  an integral, pair each contribution with minus the drift of a test wave.
  Thus also (`test`), by symmetry, summing over active species and
  integrating in ψ with the mass weights m,

      ∑∫ m ⟨Dr u, (diagonal + exchange)(v)⟩ = 0

  for admissible v, brackets denoting real part of the orbital inner product.
  (Exchange symmetry and other pairing algebra: `Hart.Pair`.)

* Apply in `ward` to v solving the linearized equation with source
  pin levels g together with a bow observable (or no bow if off).
  We can ignore projection along u since Dr u there is orthogonal to u
  by parity (`drift_zero`). The source is divided by the opposite ruling
  share; multiply the tested equation by the product of both shares,
  replacing the weight m on source terms by own-share × m (for each species,
  average of this in ψ denoted W here, `Pairing.weight`).

  These source brackets are explicit. For linear position/momentum observable
  L, twice ⟨Dr u,L u⟩ just measures displacement through L (`read` by
  canonical commutator and parity). Normalize the tests (multiply by
  `meter`) to make testing the four pins at narrow return identity
  (`read_pin`); then testing bow returns (`read_bow`) minus

      F = diag(R⁻¹,R,1.5,1.5)

  plus a zero-mean angular ripple; R is radius. Thus with bow l on,

      W(narrow) g(k) ≈ (∑ W) F(k,l);

  the sole error is from integrating ripple against the tiny variation
  in m (`leak_tiny`; variation negligible in haze, shares bounded in haze,
  so total error infinitesimal).

* Finally `tail` is an independent cancellation for the primary pair at
  constant tangent perturbation v of the two states. Testing the exchange
  arriving at i against its own state costs zero in the real bracket.
  Indeed this follows in angular mean (`tail_mean`) from exchange symmetry:
  switch species and test twice the full trap there against v; this
  vanishes by stationarity. For constant data the arriving exchange too
  is constant in ψ, so the result is pointwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Pack ZoomCalc
open scoped ComplexConjugate

namespace Displacement
open scoped OClear ZoomCalc.KGrow

variable [Zoom]

section
variable {u v : Orbital} (j : Fin 2)

/-- Generator for a displacement by `(a,b)` in the given phase plane. -/
def drift (a b : K) (u : Orbital) : Orbital :=
  KC.I • (b • yOp j u - a • pOp j u)

theorem drift_apply (a b : K) (u : Orbital) (y : Y) :
    drift j a b u y = (-a) • difZ u y (Pi.single j 1) + (b * y j) • (KC.I * u y) := by
  unfold drift
  simp only [Pi.smul_apply, Pi.sub_apply, yOp, pOp, smul_eq_mul]
  rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← mul_assoc, mul_neg, KC.I_mul_I,
    neg_neg, one_mul, mul_smul, neg_smul]
  abel

variable [ModeTheory]

theorem drift_skew (hu : SoftZ u) (hv : SoftZ v) (a b : K) :
    kip2 (drift j a b u) v = -kip2 u (drift j a b v) := by
  rw [drift, drift, kip2_smul_left, kip2_smul_right, kip2_sub_left, kip2_sub_right,
    kip2_real_left, kip2_real_left, kip2_real_right, kip2_real_right,
    kip2_yOp, kip2_pOp j hu hv, KC.conj_I, neg_mul]

theorem soft_drift (hu : SoftZ u) (a b : K) : SoftZ (drift j a b u) :=
  (((soft_yOp j hu).const_smul b).sub ((soft_pOp j hu).const_smul a)).const_smul KC.I

variable [QuadTheory]

theorem conjugate_pOp (hu : SoftZ u) (θ : K) :
    qRot θ (pOp j (qRot (-θ) u)) =
      K.sin θ • yOp j u + K.cos θ • pOp j u := by
  have fold {v : Orbital} (hv : SoftZ v) : qRot θ (qRot (-θ) v) = v := by
    rw [← qRot_add hv, add_neg_cancel, qRot_zero hv]
  rw [pOp_ladder, kCreate_qRot hu, kAnnih_qRot hu, qRot_smul, qRot_sub_state,
    qRot_smul, qRot_smul, neg_neg,
    fold (softZ_kCreate _ _ hu), fold (softZ_kAnnih _ _ hu)]
  rw [yOp_ladder, pOp_ladder]
  rw [kc_phase, kc_phase, K.cos_neg, K.sin_neg, KC.ofK_neg, ← oc_ofK_smul, ← oc_ofK_smul]
  match_scalars
  all_goals linear_combination -(θ.sin : KC) * (K.sqrt 2 : KC) / 2 * KC.I_mul_I

theorem conjugate_drift (hu : SoftZ u) (θ a b : K) :
    qRot θ (drift j a b (qRot (-θ) u)) =
    drift j (K.cos θ * a + K.sin θ * b) (K.cos θ * b - K.sin θ * a) u := by
  rw [drift, drift, qRot_smul, qRot_sub_state, qRot_smulK, qRot_smulK,
    qRot_yOp _ hu, conjugate_pOp _ hu]
  congr 1
  module

theorem rotated (hu : SoftZ u) (θ a b : K) :
    qRot (-θ) (drift j a b u) =
    drift j (K.cos θ * a - K.sin θ * b) (K.cos θ * b + K.sin θ * a) (qRot (-θ) u) := by
  simpa only [← qRot_add hu, neg_add_cancel, add_neg_cancel, qRot_zero hu,
    neg_neg, K.cos_neg, K.sin_neg, neg_mul, sub_eq_add_neg] using
      conjugate_drift j (soft_qRot hu (-θ)) (-θ) a b

theorem rotate_out (hu : SoftZ u) (θ a b : K) :
    drift j a b (qRot θ u) =
    qRot θ (drift j (K.cos θ * a - K.sin θ * b) (K.cos θ * b + K.sin θ * a) u) := by
  have h := rotated j (soft_qRot hu θ) θ a b
  rw [← qRot_add hu, neg_add_cancel, qRot_zero hu] at h
  rw [← h, ← qRot_add (soft_drift _ (soft_qRot hu _) _ _),
    add_neg_cancel, qRot_zero (soft_drift _ (soft_qRot hu _) _ _)]

/-! ## A single interaction -/

variable [ArcTheory]

omit [ModeTheory] [QuadTheory] in
theorem along (hu : SoftZ u) (a b : K) (y : Y) :
    HasDifZ u y (-a • Pi.single j 1)
      (drift j a b u y - (b * y j) • (KC.I * u y)) := by
  rw [drift_apply, add_sub_cancel_right]
  exact (hu.hasDifZ _ _).dir_smul _

theorem along_cross (hu : SoftZ u) (hv : SoftZ v) (θ a b : K) (y : Y) :
    difZ (qCross θ u v) y (-(K.cos θ * a - K.sin θ * b) • Pi.single j 1) =
    qCross θ (drift j a b u) v y + qCross θ u (drift j a b v) y := by
  let b' := K.cos θ * b + K.sin θ * a
  let starL : KC →ₗ[K] KC := ⟨⟨_, map_add (starRingEnd KC)⟩, kc_conj_smul⟩
  have h : HasDifZ (qCross θ u v) y (-(K.cos θ * a - K.sin θ * b) • Pi.single j 1)
      (conj _ * _ + conj _ * _) :=
    ((along j (soft_qRot hv (-θ)) _ b' y).linear starL).mul
      (along j (soft_qRot hu (-θ)) _ b' y)
  rw [h.difZ, qCross, qCross, rotated j hu, rotated j hv]
  rw [map_sub, kc_conj_smul, map_mul, KC.conj_I, sub_mul, smul_mul_assoc,
    mul_sub, mul_smul_comm, ← mul_assoc _ KC.I, neg_mul, neg_mul, smul_neg,
    mul_comm KC.I]
  abel

variable [ForceTheory] [PolarTheory]
variable {s t : K}

theorem along_pot (hu : SoftZ u) (hv : SoftZ v) (hs : s ≠ 0) (ht : t ≠ 0) {θ a b r : K}
    (agree : s * r = t * (K.cos θ * a - K.sin θ * b)) (y : Y) :
    HasDifZ (qPot s t θ u v) y (-r • Pi.single j 1)
      (qPot s t θ (drift j a b u) v y + qPot s t θ u (drift j a b v) y) := by
  have h := hasDifZ_logPotential (soft_qCross hu hv θ) ((s / t) • y)
    (-(K.cos θ * a - K.sin θ * b) • Pi.single j 1)
  simp_rw [along_cross j hu hv] at h
  rw [qPot_eq (soft_drift j hu _ _) hv hs ht, qPot_eq hu (soft_drift j hv _ _) hs ht,
    drift_skew j hv hu, smul_neg, add_add_add_comm, add_neg_cancel]
  have e (x : Y) (f g : Orbital) :
      logPotential f x + logPotential g x = logPotential (fun y => f y + g y) x :=
    (logPair_add _ _).symm
  rw [e]
  refine (h.add (.const (K.log t • kip2 v u))).congr_line ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [qPot_eq hu hv hs ht, smul_add, smul_comm (s / t) z, smul_smul (s / t)]
    rw [mul_neg, div_mul_eq_mul_div, agree, mul_div_cancel_left₀ _ ht]

/-- Infinitesimal covariance of a single interaction. -/
theorem drift_trap {w : Orbital} (hu : SoftZ u) (hv : SoftZ v) (hw : SoftZ w)
    (hs : s ≠ 0) (ht : t ≠ 0) {θ a b c d : K}
    (agree : s * (K.cos θ * a - K.sin θ * b) = t * (K.cos θ * c - K.sin θ * d)) :
    drift j a b (logTrap s t θ u v w) =
      logTrap s t θ u v (drift j a b w) +
      (logTrap s t θ (drift j c d u) v w + logTrap s t θ u (drift j c d v) w) := by
  have soft : SoftZ (qPot s t θ u v * qRot (-θ) w) := by
    obtain ⟨p, u⟩ := hu
    obtain ⟨q, v⟩ := hv
    obtain ⟨r, hr⟩ := exists_price (s / t)
    let m := max 0 (max p q)
    have pu : p ≤ m := (le_max_left ..).trans (le_max_right ..)
    have qv : q ≤ m := (le_max_right ..).trans (le_max_right ..)
    have ratio : Price (m - (m - r)) (s / t) := by rwa [sub_sub_cancel]
    exact (field_qPot (u.mono pu pu) (v.mono qv qv) (le_max_left ..) ht ratio θ).soft_mul
      (soft_qRot hw _)
  rw [logTrap_qPot, rotate_out j soft, logTrap_qPot, logTrap_qPot, logTrap_qPot,
    ← qRot_add_state, ← qRot_add_state, rotated j hw]
  congr 1
  funext y
  have h := (along_pot j hu hv hs ht agree y).mul
    (along j (soft_qRot hw (-θ)) _ (K.cos θ * b + K.sin θ * a) y)
  have e := (along j soft _ (K.cos θ * b + K.sin θ * a) y).difZ.symm.trans h.difZ
  simp only [Pi.add_apply, Pi.mul_apply] at e ⊢
  rw [sub_eq_iff_eq_add] at e
  rw [e, mul_sub, mul_smul_comm, mul_left_comm _ KC.I, add_mul]
  abel

end

/-! ## Simultaneous displacements -/

variable (k : Fin 4)

def dy (ψ : K) : K :=
  arr4 1 0 (K.sin ψ) (-K.cos ψ) k

def dp (i : Species) (ψ : K) : K :=
  arr4 0 1 (i.σ * K.cos ψ) (i.σ * K.sin ψ) k

variable (p : Pairing)

def sy (i : Species) (ψ : K) := dy k ψ / p.width i ψ
def sp (i : Species) (ψ : K) := dp k i ψ / p.width i ψ

def shift (i : Species) (ψ : K) := drift (pinAxis k) (sy k p i ψ) (sp k p i ψ)

/-- Displacement mode for row `k`. -/
def motion (u : States) : States :=
  fun i ψ => shift k p i ψ (u i ψ)

variable {p} {primary : Bool} {i j : Species}

/-- Phase-plane displacement as seen in a quadrature measurement.
The result is the same for both interacting species. -/
theorem measured {ψ : K} (n : p.width i ψ ≠ 0) (θ : K) :
    p.width i ψ * (K.cos θ * sy k p i ψ - K.sin θ * sp k p i ψ) =
      arr4 (K.cos θ) (-K.sin θ) (K.sin (ψ-i.σ * θ)) (-K.cos (ψ-i.σ * θ)) k := by
  unfold sy sp
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_div_cancel₀ _ n]
  fin_cases k <;> simp [dy, dp]
  all_goals rw [sub_eq_add_neg ψ]
  all_goals cases h : i.side <;> simp [Species.σ, h, K.sin_add, K.cos_add] <;> ring

variable [ModeTheory] {r : ℝ} {u v : States}

theorem motion_cov (h : p.Sound primary) (hu : Covered primary r u) :
    Covered primary r (motion k p u) := by
  intro i hi
  have hy : Lifts (dy k) := by
    unfold dy
    fin_cases k <;> simp <;> oclear
  have hp : Lifts (dp k i) := by
    unfold dp
    fin_cases k <;> simp <;> oclear
  have hw := h.width_lifts (present_of_active hi)
  unfold motion shift drift sy sp
  oclear [hu i hi, fun x => (h.width_pos (present_of_active hi) x).ne']

variable [ArcTheory]

theorem motion_active (h : p.Sound primary) (hu : ActiveWave primary r u) :
    ActiveWave primary r (motion k p u) where
  lifts _ hi := by simpa using (motion_cov k h hu.covered _ hi).lifts
  band _ hi := (motion_cov k h hu.covered).band hi
  periodic i hi ψ _ hn := by
    unfold motion shift sy sp dy dp
    rw [PeriodicAngle.cos ψ hn, PeriodicAngle.sin ψ hn,
      h.width_periodic (present_of_active hi) ψ hn, hu.periodic i hi ψ hn]
  half i hi ψ y := by
    have e : motion k p u i (ψ + K.pi) = i.parity • mirror 1 (motion k p u i ψ) := by
      have hy : dy k (ψ + K.pi) = axisSign 1 (pinAxis k) * dy k ψ := by
        fin_cases k <;> simp [dy, axisSign, pinAxis, K.sin_add, K.cos_add]
      have hp : dp k i (ψ + K.pi) = axisSign 1 (pinAxis k) * dp k i ψ := by
        fin_cases k <;> simp [dp, axisSign, pinAxis, K.sin_add, K.cos_add]
      have s := hu.covered.soft hi ψ
      unfold motion shift drift sy sp
      rw [hu.half_mirror hi, hy, hp, h.width_half (present_of_active hi),
        mirror_csmul, smul_comm i.parity KC.I, mirror_sub, mirror_smul, mirror_smul,
        mirror_yOp, mirror_pOp _ _ s, yOp_smul, pOp_smul _ (soft_mirror _ s)]
      congr 1
      module
    rw [e, Pi.smul_apply, mirror_apply, axis1]

section

open Pairing
variable [QuadTheory] [ForceTheory] [PolarTheory]
variable [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem interaction (h : p.Sound primary) (hu : Covered primary r u) (hi : i ∈ active primary)
    (ψ) {a : Orbital} (ha : SoftZ a) :
    kip2 a (p.op primary u i ψ (motion k p u i ψ) +
      p.exchange primary u (motion k p u) i ψ) =
    -kip2 (shift k p i ψ a) (p.op primary u i ψ (u i ψ)) := by
  simp only [exchange, op, potential, kip2_add_right, kip2_sum_right,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj, ne⟩ := Finset.mem_filter.mp hj
  have n := (h.width_pos (present_of_active hi) ψ).ne'
  have sd : SoftZ (shift k p i ψ a) := soft_drift _ ha _ _
  have m := motion_cov k h hu
  rw [h.kip_fromOne hj (hu j hj) (hu j hj) (m.soft hi _) ha.lifts n,
    h.kip_fromOne hj (m j hj) (hu j hj) (hu.soft hi _) ha.lifts n,
    h.kip_fromOne hj (hu j hj) (m j hj) (hu.soft hi _) ha.lifts n,
    h.kip_fromOne hj (hu j hj) (hu j hj) (hu.soft hi _) sd.lifts n,
    ← integralZ_add, ← integralZ_add, ← integralZ_neg]
  refine integralZ_congr fun x _ => ?_
  simp only [ray, kip2_real_right, ← smul_add, ← smul_neg, ← kip2_add_right, motion, shift]
  have z := hu.soft hj (ψ - x)
  have n' := (h.width_pos (present_of_active hj) (ψ - x)).ne'
  rw [drift_skew _ ha (soft_logTrapβ z z (hu.soft hi _) n n' _ _), neg_neg]
  simp only [logTrapβ_nil]
  rw [← drift_trap _ z z (hu.soft hi _) n n']
  rw [measured k n, measured k n']
  have e : ψ - i.σ * (-j.σ * x / 2) = ψ - x - j.σ * (-j.σ * x / 2) := by
    cases h : i.side <;> cases h' : j.side <;>
      simp [Species.σ, h, h'] at ne ⊢ <;> ring
  rw [e]

/-- The displacement mode annihilates the linearization, weak formulation. -/
theorem kernel_test (h : p.Sound primary) (hu : Covered primary r u)
    (station : p.Stationary primary u) (hi : i ∈ active primary)
    (ψ) {a : Orbital} (ha : SoftZ a) :
    kip2 a (p.diagonal primary u i ψ (motion k p u i ψ)) +
      kip2 a (p.exchange primary u (motion k p u) i ψ) = 0 := by
  rw [diagonal, kip2_sub_right, sub_add_eq_add_sub, ← kip2_add_right,
    interaction k h hu hi ψ ha, (station i (present_of_active hi) ψ).2,
    kip2_real_right, kip2_real_right, shift, drift_skew _ ha (hu.soft hi ψ), smul_neg,
    neg_neg, motion, shift, sub_self]

/-- Displacement Ward identity. -/
theorem test (h : p.Sound primary) (hr : 0 ≤ r)
    (hu : ActiveWave primary r u) (station : p.Stationary primary u)
    (hv : ActiveWave primary r v) :
    ∑ i ∈ active primary, ∫ᶻ ψ, p.m i ψ * (kip2 (motion k p u i ψ)
      (p.diagonal primary u i ψ (v i ψ) + p.exchange primary u v i ψ)).re ∂circleZ = 0 := by
  have m := motion_active k h hu
  simp only [kip2_add_right, KC.add_re, mul_add, integralZ_add, Finset.sum_add_distrib]
  rw [h.adj_exchange hr hu hv m, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← integralZ_add]
  refine (integralZ_congr (g := fun _ => 0) fun ψ _ => ?_).trans (integralZ_zero _)
  have c := hv.covered.soft hi ψ
  rw [h.adj_diagonal (present_of_active hi) hu.covered c (m.covered.soft hi ψ),
    ← kip2_conj_symm _ (v i ψ), KC.conj_re, ← mul_add, ← KC.add_re,
    kernel_test k h hu.covered station hi ψ c, KC.zero_re, mul_zero]

end

/-! ## Reading off the motion -/

variable [IntegrationTheory] [LinChangeTheory]

/-- Linear position/momentum observable at one spatial axis. -/
def probe (q : Fin 2) (a b : K) (w : Orbital) :=
  a • yOp q w + b • pOp q w

section
variable {w : Orbital} (hw : SoftZ w) (cen : Centered i w)
include hw cen

omit [ModeTheory] [IntegrationTheory] [LinChangeTheory] in
theorem mirror_probe (q z : Fin 2) (c d : K) :
    mirror q (probe z c d w) = axisSign q z • i.axisParity q • probe z c d w := by
  rw [probe, mirror_add, mirror_smul, mirror_smul,
    mirror_yOp, mirror_pOp _ _ hw, cen.mirror_eq, yOp_smul, pOp_smul _ hw]
  module

omit [ModeTheory] [IntegrationTheory] [LinChangeTheory] in
theorem mirror_drift (q : Fin 2) (a b : K) :
    mirror q (drift q a b w) = -(i.axisParity q • drift q a b w) := by
  rw [drift, sub_eq_add_neg, ← neg_smul, ← probe, mirror_csmul, mirror_probe hw cen,
    show axisSign q q = (-1:K) from by simp [axisSign],
    neg_one_smul, smul_neg, smul_comm KC.I]

theorem drift_zero (q : Fin 2) (a b : K) : kip2 w (drift q a b w) = 0 :=
  cen.kip_zero hw (soft_drift _ hw _ _) (mirror_drift hw cen q a b)

theorem read (nn : kip2 w w = 1) (q z : Fin 2) (a b c d : K) :
    2 * (kip2 (drift q a b w) (probe z c d w)).re =
      if q = z then a * c + b * d else 0 := by
  split
  next e =>
    subst z
    have self (x : Orbital) : (kip2 x x).im = 0 := by
      have t := congrArg KC.im (kip2_conj_symm x x)
      rw [KC.conj_im] at t
      linarith
    have cr : (kip2 (pOp q w) (yOp q w)).im = -(kip2 (yOp q w) (pOp q w)).im := by
      rw [← KC.conj_im, kip2_conj_symm]
    simp only [drift, probe, kip2_add_right, kip2_smul_left, kip2_sub_left, kip2_real_left,
      kip2_real_right, KC.conj_I, KC.smul_def]
    simp [self, cr, kip2_yOp_pOp q hw nn]
    ring
  next e =>
    have s : SoftZ (probe z c d w) :=
      ((soft_yOp _ hw).const_smul c).add ((soft_pOp _ hw).const_smul d)
    have t := kip2_mirror q (soft_drift q hw a b) s
    rw [mirror_drift hw cen, mirror_probe hw cen,
      show axisSign q z = (1:K) from by simp [axisSign, e],
      one_smul, kip2_neg_left, kip2_real_left, kip2_real_right, smul_smul,
      Species.axisParity_mul, one_smul] at t
    rw [neg_eq_self.mp t, KC.zero_re, mul_zero]

variable (nn : kip2 w w = 1) (h : p.Sound primary) (hi : i ∈ active primary)
include nn h hi

theorem local_read (l : Fin 4) (ψ y z : K) :
    (2 * p.R) * (kip2 (shift k p i ψ w)
      ((p.D i ψ)⁻¹ • probe (pinAxis l) y z w)).re =
    if pinAxis k = pinAxis l then dy k ψ * y + dp k i ψ * z else 0 := by
  rw [shift, kip2_real_right, KC.smul_re]
  rw [show ∀ x, 2 * p.R * ((p.D i ψ)⁻¹ * x) = p.width i ψ * (2 * x)
    from fun _ => by unfold Pairing.width; ring]
  rw [read hw cen nn]
  split
  · have := h.width_pos (present_of_active hi) ψ
    unfold sy sp
    field_simp
  · rw [mul_zero]
end

def rate (p : Pairing) := arr4 (-p.R⁻¹) (-1) 1 1 k

/-- Test factor normalizing the readings from pins. -/
def meter (p : Pairing) := rate k p * (2*p.R)

theorem read_pin {w : Orbital} (hw : SoftZ w) (cen : Centered .narrow w)
    (nn : kip2 w w = 1) (h : p.Sound primary) (l : Fin 4) (ψ) :
    meter k p * (kip2 (shift k p .narrow ψ w) (p.pin ψ l w)).re = if k = l then 1 else 0 := by
  have e : p.pin ψ l w = (p.D .narrow ψ)⁻¹ • probe (pinAxis l)
      (arr4 (-p.R) 0 (K.sin ψ) (-K.cos ψ) l)
      (arr4 0 (-1) (K.cos ψ) (K.sin ψ) l) w := by
    fin_cases l <;> simp [Pairing.pin, pinLead, probe, pinAxis]
  rw [e, meter, mul_assoc, local_read k hw cen nn h (narrow_active primary)]
  have n := h.r_pos.ne'
  fin_cases k <;> fin_cases l <;> simp [rate, pinAxis, dy, dp, n, show Species.narrow.σ = 1 from rfl]
  · linear_combination K.sin_sq_add_cos_sq ψ
  · ring
  · ring
  · linear_combination K.sin_sq_add_cos_sq ψ

def factor (p : Pairing) := arr4 p.R⁻¹ p.R 1.5 1.5 k

/-- Oscillatory part of the bow reading matrix. -/
def ripple (l : Fin 4) (ψ : K) : K :=
  let s := K.sin ψ
  let c := K.cos ψ
  arr4 0 0
    (arr4 0 0 (s^2 - 0.5) (-(s*c)) l)
    (arr4 0 0 (-(s*c)) (0.5 - s^2) l) k

theorem read_bow {w : Orbital} (hw : SoftZ w) (cen : Centered i w) (nn : kip2 w w = 1)
    (h : p.Sound primary) (hi : i ∈ active primary) (l : Fin 4) (ψ) :
    meter k p * (kip2 (shift k p i ψ w) (p.bowed i ψ l w)).re =
    -(if k = l then factor k p else 0) + ripple k l ψ := by
  have e : p.bowed i ψ l w = (p.D i ψ)⁻¹ • probe (pinAxis l)
      (arr4 1 0 (-K.sin ψ) (K.cos ψ) l)
      (arr4 0 p.R (-(2*i.σ*K.cos ψ)) (-(2*i.σ*K.sin ψ)) l) w := by
    fin_cases l <;> simp [Pairing.bowed, probe, pinAxis, sub_eq_add_neg]
  have red (x y : K) : i.σ * x * (2 * i.σ * y) = x * (2 * y) := by
    cases e : i.side <;> simp [Species.σ, e]
  rw [e, meter, mul_assoc, local_read k hw cen nn h hi]
  fin_cases k <;> fin_cases l <;> simp [rate, pinAxis, dy, dp, red, factor, ripple]
  · linear_combination -2 * K.sin_sq_add_cos_sq ψ
  · ring
  · ring
  · linear_combination -K.sin_sq_add_cos_sq ψ

theorem read_pinOp {w : Orbital} (hw : SoftZ w) (cen : Centered i w)
    (nn : kip2 w w = 1) (h : p.Sound primary) (g) (ψ) :
    meter k p * (kip2 (shift k p i ψ w) (p.pinOp i ψ g w)).re =
    if i = .narrow then g k else 0 := by
  unfold Pairing.pinOp
  split
  next e =>
    subst i
    rw [kip2_sum_right, KC.re_sum, Finset.mul_sum]
    simp_rw [kip2_real_right, KC.smul_re, mul_left_comm (meter k p), read_pin k hw cen nn h]
    simp
  next => rw [kip2_zero_right, KC.zero_re, mul_zero]

section
omit [ModeTheory] [ArcTheory] [LinChangeTheory]

theorem ripple_info (l) :
    Lifts (ripple k l) ∧ (∀ x, ripple k l x ≲ₖ 1) ∧ integralZ circleZ (ripple k l) = 0 := by
  have cases :
      ripple k l = (fun _ => 0) ∨
      ripple k l = (fun x => K.sin x ^ 2 - 0.5) ∨
      ripple k l = (fun x => -(K.sin x * K.cos x)) ∨
      ripple k l = (fun x => 0.5 - K.sin x ^ 2) := by
    unfold ripple
    fin_cases k <;> fin_cases l <;> simp
  have lifts : Lifts (ripple k l) := by
    rcases cases with h|h|h|h <;> rw [h] <;> oclear
  refine ⟨lifts, fun x => ?_, ?_⟩
  · rcases cases with h|h|h|h <;> rw [h] <;> kgrow []
  have per : PeriodicAngle (ripple k l) := by
    intro x _ hn
    unfold ripple
    rw [PeriodicAngle.sin x hn, PeriodicAngle.cos x hn]
  have e (x) : -(ripple k l x) = ripple k l (x + K.pi / 2) := by
    rcases cases with h|h|h|h <;> simp [h, K.sin_add, K.cos_add]
    · linear_combination -K.sin_sq_add_cos_sq x
    · ring
    · linear_combination K.sin_sq_add_cos_sq x
  apply neg_eq_self.mp
  rw [← integralZ_neg]
  simp_rw [e]
  exact circleZ_translate _ per lifts

variable [GenericTheory] {share : Bool → K}

def leak (p : Pairing) (i : Species) (l : Fin 4) :=
  ∫ᶻ ψ, p.m i ψ * ripple k l ψ ∂circleZ

theorem leak_tiny (h : p.Sound primary) (d : p.Dimple primary share)
    (hi : i ∈ active primary) (l) :
    leak k p i l ≺ₖ[haze] 1 := by
  obtain ⟨lift, bound, zero⟩ := ripple_info k l
  let t := integralZ circleZ (p.m i)
  have e :
      (∫ᶻ ψ, (p.m i ψ - t) * ripple k l ψ ∂circleZ) = leak k p i l := by
    simp only [sub_mul, integralZ_sub, integralZ_const_mul, zero, mul_zero, sub_zero, leak]
  have f (x) : p.m i x - t ≺ₖ[haze] 1 := d.flat hi x
  rw [← e]
  have lft : LiftsOn (fun ψ => (p.m i ψ - t) * ripple k l ψ) circleZ.set := by
    oclear [(h.mass hi).lifts]
  rcases BoundVia.integral lft with h0 | ⟨x, _, sx⟩
  · rw [h0]
    kgrow []
  rw [circleZ_mass] at sx
  kgrow [sx, f x, bound x]
end

/-! ## Reading off pin levels -/

omit [ArcTheory] [IntegrationTheory] [ModeTheory] [LinChangeTheory] in
theorem wave (hu : BranchOK primary p u) : ActiveWave primary 0 u where
  lifts i hi := hu.lifts i (present_of_active hi)
  band i hi ψ := (hu.tame i (present_of_active hi) ψ).band
  periodic i hi := hu.periodic i (present_of_active hi)
  half i hi ψ y := by
    have hi' := present_of_active hi
    rw [hu.half i hi', (hu.centered i hi' ψ y).2, smul_smul, Species.parity_mul, one_smul]

/-- Reading off the pins in the presence of the indicated bow. -/
theorem ward [QuadTheory] [ForceTheory] [PolarTheory] [GenericTheory] [KIPTheory]
    {share : Bool → K} {on : Bool} {l : Fin 4} {g : Pin}
    (h : p.Sound primary) (d : p.Dimple primary share)
    (hu : BranchOK primary p u) (hv : ActiveWave primary 0 v)
    (eqn : ∀ i ∈ active primary, ∀ ψ,
      p.diagonal primary u i ψ (v i ψ) = perp (u i ψ)
        ((share (!i.side))⁻¹ • (p.pinOp i ψ g (u i ψ) +
          (if on then p.bowed i ψ l (u i ψ) else 0)) - p.exchange primary u v i ψ)) :
    p.weight share .narrow * g k -
      (if on ∧ k = l then p.feature primary share k else 0) ≺ₖ 1 := by
  let pred := if on ∧ k = l then factor k p else 0
  let R := if on then ripple k l else fun _ => 0
  let both := share false * share true
  have point i (hi : i ∈ active primary) ψ :
      both * meter k p * (kip2 (motion k p u i ψ)
          (p.diagonal primary u i ψ (v i ψ) + p.exchange primary u v i ψ)).re =
        share i.side * ((if i = .narrow then g k else 0) - pred + R ψ) := by
    have sf := (wave hu).covered.soft hi ψ
    have cn := hu.centered i (present_of_active hi) ψ
    have nn := (hu.station i (present_of_active hi) ψ).1
    have z : kip2 (u i ψ) (motion k p u i ψ) = 0 := drift_zero sf cn _ _ _
    have b : both * (share (!i.side))⁻¹ = share i.side := by
      unfold both
      cases i.side <;> simp <;> field_simp [d.ne]
    rw [kip2_add_right, eqn i hi ψ, kip_perp, perp_of z, kip2_sub_right, sub_add_cancel,
      kip2_real_right, KC.smul_re, ← mul_assoc, mul_right_comm both, b, mul_assoc,
      motion, kip2_add_right, KC.add_re, mul_add (meter k p), read_pinOp k sf cn nn h]
    unfold pred R
    by_cases e : on = true
    · simp only [e, ite_true, true_and]
      rw [read_bow k sf cn nn h hi, sub_eq_add_neg, add_assoc]
    · simp [e, kip2_zero_right]
  let err (i : Species) := share i.side * ∫ᶻ ψ, p.m i ψ * R ψ ∂circleZ
  have id :
      ∑ i ∈ active primary,
        (p.weight share i * (if i = .narrow then g k else 0) -
          p.weight share i * pred + err i) = 0 := by
    trans both * meter k p * ∑ i ∈ active primary, ∫ᶻ ψ, p.m i ψ *
      (kip2 (motion k p u i ψ)
        (p.diagonal primary u i ψ (v i ψ) + p.exchange primary u v i ψ)).re ∂circleZ
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold err Pairing.weight
      rw [← mul_sub, mul_assoc, ← mul_add, ← integralZ_mul_const, ← integralZ_add,
        ← integralZ_const_mul, ← integralZ_const_mul]
      refine integralZ_congr fun ψ _ => ?_
      rw [← mul_add, mul_left_comm (both * _), point i hi ψ, mul_left_comm]
    · rw [test k h le_rfl (wave hu) hu.station hv, mul_zero]
  have predEq :
      (∑ i ∈ active primary, p.weight share i) * pred =
      if on ∧ k = l then p.feature primary share k else 0 := by
    unfold pred
    rw [mul_ite, mul_zero]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, predEq] at id
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', narrow_active, ite_true] at id
  rw [eq_neg_of_add_eq_zero_left id]
  rcases BoundVia.sum (active primary) err with e | ⟨i, hi, b⟩
  · rw [e]
    kgrow []
  have tiny : err i ≺ₖ[haze] 1 := by
    unfold err R
    by_cases e : on = true
    · rw [ite_eq_left e, ← leak]
      kgrow [leak_tiny k h d hi l, d.bound i.side]
    · simp only [ite_eq_right e, mul_zero, integralZ_zero]
      kgrow []
  kgrow [tiny, b]

/-! ## Cancellation for a doublet -/

omit [ArcTheory] [ModeTheory] [LinChangeTheory]
open Pairing

theorem tail_mean [QuadTheory] [GenericTheory] [KIPTheory]
    (h : p.Sound true) (hu : BranchOK true p u)
    (hv : ActiveWave true 0 v)
    (tan : ∀ i ∈ active true, ∀ ψ, kip2 (u i ψ) (v i ψ) = 0)
    (hi : i ∈ active true) :
    (∫ᶻ ψ, p.m i ψ * (kip2 (u i ψ) (p.exchange true u v i ψ)).re ∂circleZ) = 0 := by
  have w := wave hu
  rw [kip_exchange_eq]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨hj, sides⟩ := Finset.mem_filter.mp hj
  rw [h.exchange_fromOne hi hj sides.symm le_rfl (w.covered i hi) (w.covered i hi)
    (w.covered j hj) (hv.covered j hj) (w.periodic i hi) (w.periodic i hi)
    (w.periodic j hj) (hv.periodic j hj)]
  refine (integralZ_congr (g := fun _ => 0) fun ψ _ => ?_).trans (integralZ_zero _)
  have s := (hu.station j (present_of_active hj) ψ).2
  have single : (active true).filter (·.side ≠ j.side) = {i} := by
    simp [active] at hi hj
    revert hj
    rcases hi with rfl|rfl <;> rintro (rfl|rfl) <;> first | contradiction | decide
  rw [op, potential, single, Finset.sum_singleton] at s
  rw [kip2_add_right, s, kip2_real_right, ← kip2_conj_symm, tan j hj, map_zero, smul_zero,
    add_zero, KC.zero_re, mul_zero]

/-- Primary-pair cancellation for the exchange. -/
theorem tail [QuadTheory] [GenericTheory] [KIPTheory]
    {R F G : K} (init : Initial R F G) (hu : BranchOK true (doublet R F G) u)
    (constant : DoubletOK u (K.sqrt (G/F)))
    (hv : ActiveWave true 0 v)
    (tan : ∀ i ∈ active true, ∀ ψ, kip2 (u i ψ) (v i ψ) = 0 ∧ v i ψ = v i 0)
    (hi : i ∈ active true) :
    (kip2 (u i 0) ((doublet R F G).exchange true u v i 0)).re = 0 := by
  let p := doublet R F G
  have eq (ψ) : p.exchange true u v i ψ = p.exchange true u v i 0 := by
    unfold exchange potential
    rw [constant.const i (present_of_active hi) ψ,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).1
    congr 1 <;> (funext y; refine integralZ_congr fun x _ => ?_)
      <;> rw [constant.const j (present_of_active hj') (ψ-x),
        constant.const j (present_of_active hj') (0-x), (tan j hj' (ψ-x)).2,
        (tan j hj' (0-x)).2] <;> rfl
  refine (circleZ_const _).symm.trans ?_
  refine Eq.trans ?_ (tail_mean init.sound hu hv (fun j hj x => (tan j hj x).1) hi)
  refine integralZ_congr fun ψ _ => ?_
  have m : (doublet R F G).m i ψ = 1 := by simp [doublet, hi]
  rw [m, one_mul, constant.const i (present_of_active hi) ψ, eq ψ]

end Displacement

variable [Request] [Design] [Block] [Selection] [Limit] [Theory]
variable [IntegrationTheory] [LinChangeTheory] [GenericTheory] [ArcTheory]
variable [KIPTheory] [ModeTheory] [QuadTheory] [ForceTheory] [PolarTheory]

theorem dimpleLaw : DimpleLaw where
  ward ha d _ _ hv eq k := Displacement.ward k (ha.sound ⟨Selection.plain, Selection.small⟩) d
    (Theory.laws.regular ha).branch hv (fun i hi ψ => (eq i hi ψ).2)
  tail ha := by
    have hu := (Theory.laws.regular ha).branch
    rw [Allowed, ite_eq_left rfl] at ha
    obtain ⟨R, F, G, rfl, init⟩ := ha
    exact fun _ hv tan _ hi => Displacement.tail init hu (Theory.laws.doublet init) hv tan hi

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.dimpleLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
