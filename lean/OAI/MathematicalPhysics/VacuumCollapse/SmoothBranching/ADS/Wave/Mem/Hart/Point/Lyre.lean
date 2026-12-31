module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Relax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartScale

/-!
# Quadratic oscillators

We diagonalize a real quadratic operator without interaction between axes.
Use both for the leading isotropic oscillator of the narrow species and
for its current quadratic part, possibly anisotropic. In resonance exclusions
one tracks even this small anisotropy, comparing to the quartic scale.

This file also covers:
* Identification of the incident oscillator (`PreludeQ.tune`, frequency
  `gamma tune = gap`), and the price of displacement.
* The strict upper bound on the quartic moment in this oscillator.
* Asymptotic expectation shifting on fine scales (`Lyre.ClearTone.shift`),
  so we don't have to explicitly track quartic matrices on subclusters
  to carry out the resonance test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage
variable {u v : Orbital} {i : Fin 2}

/-- Coefficients of a one-axis quadratic Hamiltonian: position²,
position-momentum (+ reverse), momentum². -/
abbrev Tri := Fin 3 → K

/-- The full coefficient list. -/
abbrev Dyad := Fin 2 → Tri

namespace Lyre

def axis (k : Tri) (i) (u : Orbital) :=
  k 0 • yOp i (yOp i u) +
  k 1 • (pOp i (yOp i u) + yOp i (pOp i u)) +
  k 2 • pOp i (pOp i u)

def sing (k : Dyad) (u : Orbital) := axis (k 0) 0 u + axis (k 1) 1 u

def determinant (k : Tri) := k 0 * k 2 - (k 1)^2

def note (k : Tri) := K.sqrt (determinant k)

def Strong (k : Tri) := 0 < k 2 ∧ 0 < determinant k

def gamma (k : Dyad) := note (k 0) + note (k 1)

def cost (k : Dyad) (m : Y) :=
  note (k 0) * (2*m 0+1) + note (k 1) * (2*m 1+1)

/-- The position-square in the rotated quadrature. -/
def chord (θ : K) : Tri := ![K.cos θ^2, -K.sin θ*K.cos θ, K.sin θ^2]

def voice (u : Orbital) : Dyad →ₗ[K] Orbital where
  toFun k := sing k u
  map_add' k l := by
    simp only [sing, axis, Pi.add_apply, add_smul]
    abel
  map_smul' c k := by
    simp only [sing, axis, Pi.smul_apply, RingHom.id_apply, smul_add,
      smul_eq_mul, mul_smul]

theorem sing_smul (c : K) (k u) : sing (c • k) u = c • sing k u :=
  (voice u).map_smul c k

theorem sing_sub (k l u) : sing (k-l) u = sing k u - sing l u :=
  (voice u).map_sub k l

theorem sing_integral {α : Type} (μ : MeasureZ α) (f : α → Dyad) (u y) :
    sing (integralZ μ f) u y = ∫ᶻ x, sing (f x) u y ∂μ := by
  simp only [sing, axis, integralZ_apply, Pi.smul_apply, Pi.add_apply, integralZ_add,
    integralZ_smul_const]

theorem axis_smul (c : K) (k i u) : axis (c • k) i u = c • axis k i u := by
  simp only [axis, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

section
variable [Stage]

theorem soft_axis (s : SoftZ u) (k i) : SoftZ (axis k i u) :=
  ((soft_real _ (soft_yOp _ (soft_yOp _ s))).add (soft_real _
    ((soft_pOp _ (soft_yOp _ s)).add (soft_yOp _ (soft_pOp _ s))))).add
      (soft_real _ (soft_pOp _ (soft_pOp _ s)))

theorem soft_sing (s : SoftZ u) (k) : SoftZ (sing k u) :=
  (soft_axis s _ _).add (soft_axis s _ _)

theorem adj_axis (s : SoftZ u) (t : SoftZ v) (k i) :
    kip2 (axis k i u) v = kip2 u (axis k i v) := by
  simp only [axis, kip2_add_left, kip2_real_left, kip2_add_right, kip2_real_right]
  rw [kip2_yOp, kip2_yOp, kip2_yOp i (pOp i u),
    kip2_pOp i (soft_yOp _ s) t, kip2_yOp,
    kip2_pOp i s (soft_yOp _ t), kip2_pOp i (soft_pOp _ s) t,
    kip2_pOp i s (soft_pOp _ t), add_comm (kip2 u (yOp i (pOp i v)))]

theorem adj_sing (s : SoftZ u) (t : SoftZ v) (k) :
    kip2 (sing k u) v = kip2 u (sing k v) := by
  rw [sing, sing, kip2_add_left, kip2_add_right, adj_axis s t, adj_axis s t]

end

def pipe (a b : K) (i) (u) := a • yOp i u + b • pOp i u

def song (a b : K) : Tri := ![a^2,a*b,b^2]

theorem chord_eq (θ) : chord θ = song (K.cos θ) (-K.sin θ) := by
  rw [chord, song, neg_sq, mul_comm]

theorem pipe_scale (c : K) (a b i u) : pipe (c*a) (c*b) i u = c • pipe a b i u := by
  rw [pipe, pipe, mul_smul, mul_smul, smul_add]

section
open scoped OEst
variable [Stage]

theorem soft_pipe (s : SoftZ u) (a b i) : SoftZ (pipe a b i u) :=
  (soft_real _ (soft_yOp _ s)).add (soft_real _ (soft_pOp _ s))

theorem pipe_rot (s : SoftZ u) (θ i) :
    pipe (K.cos θ) (-K.sin θ) i u = qRot θ (yOp i (qRot (-θ) u)) := by
  rw [qRot_yOp i s, pipe, neg_smul, sub_eq_add_neg]

theorem square (s : SoftZ u) (a b i) :
    axis (song a b) i u = pipe a b i (pipe a b i u) := by
  change a^2 • _ + (a*b) • _ + b^2 • _ = _
  unfold pipe
  rw [yOp_add, yOp_smul, yOp_smul,
    pOp_add i (soft_real _ (soft_yOp _ s)) (soft_real _ (soft_pOp _ s)),
    pOp_smul i (soft_yOp _ s), pOp_smul i (soft_pOp _ s)]
  simp only [smul_add, smul_smul, sq, mul_comm b a]
  abel

theorem chord_rot (s : SoftZ u) (θ i) :
    Lyre.axis (chord θ) i u = qRot θ (yOp i (yOp i (qRot (-θ) u))) := by
  rw [chord_eq, square s, pipe_rot (soft_pipe s ..), pipe_rot s,
    ← qRot_add (soft_yOp _ (soft_qRot s _)), neg_add_cancel, qRot_zero (soft_yOp _ (soft_qRot s _))]

theorem chant (s : SoftZ u) (a : Y) (θ) :
    sing (fun i => a i • chord θ) u = qAct θ
      (fun y => (a 0 * y 0 ^ 2 + a 1 * y 1 ^ 2) • (1:KC)) u := by
  rw [sing, axis_smul, axis_smul, chord_rot s, chord_rot s, ← qRot_smulK, ← qRot_smulK,
    ← qRot_add_state, qAct]
  congr 1
  funext y
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, yOp, smul_mul_assoc, one_mul, smul_smul,
    add_smul, sq, add_mul]

theorem sing_bound {k : Dyad} {w : K} (r : Regular u) (c : ∀ i j, k i j ≺ₖ₀ w) (j) :
    sob j (sing k u) ≺ₖ₀ w := by
  unfold sing axis
  oest [c, r.sob]
  exact .const r.band

end

/-! ## Diagonalization

Two steps to standard oscillators. First remove the cross terms by a
quadratic phase; then unsqueeze each axis. -/

def rate (h y : Y) :=
  (h 0 / 2) * (y 0 * y 0) + (h 1 / 2) * (y 1 * y 1)

def ringOut (h : Y) : Orbital →ₗ[K] Orbital where
  toFun u y := KC.phase (rate h y) * u y
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_smul_comm ..

theorem ring_apply (h u y) : ringOut h u y = KC.phase (rate h y) * u y := rfl

theorem soft_ring [ElemTheory] (s : SoftZ u) (h) : SoftZ (ringOut h u) := by
  obtain ⟨p,b⟩ := s
  obtain ⟨q,l⟩ := exists_price (fun i => h i / 2)
  let r := max (max p (-p)) (p-q)
  have r' : p ≤ r ∧ -p ≤ r ∧ p-q ≤ r :=
    ⟨le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..), le_max_right ..⟩
  apply PhaseBand.softZ (p:=p) (q:=r)
  constructor
  · exact .mul (.phase (.add (.mul (.const _) (.mul (.apply .id _) (.apply .id _)))
        (.mul (.const _) (.mul (.apply .id _) (.apply .id _))))) b.lifts
  · exact fun y n => b.support y (fun e => n (by rw [ring_apply, e, mul_zero]))
  intro x f a d
  have close {t v} (ht : t ∈ delta) (hv : v ∈ delta) : Price r (f t - f v) := by
    simpa using (mem_disc.mp (d ht)).price.sub (mem_disc.mp (d hv)).price
  by_cases z : ∀ v ∈ delta, u (f v) = 0
  · exact (Arc.const 0).congr fun v hv => by rw [ring_apply, z v hv, mul_zero]
  obtain ⟨v,hv,n⟩ := not_forall₂.mp z
  have w {t} (ht : t ∈ delta) : Price (-p) (f t) := by
    simpa using ((close ht hv).mono r'.2.1).add (b.support _ n)
  refine Arc.mul ?_ ((b.mono le_rfl r'.1).hol x a d)
  apply Arc.phase
  · exact .add (.mul (.const _) (.mul (a.apply _) (a.apply _)))
        (.mul (.const _) (.mul (a.apply _) (a.apply _)))
  intro t ht
  have g (i) : Price 0 (h i/2 * ((f t + f 0) i * (f t - f 0) i)) :=
    ((l.apply i).mul ((((w ht).add (w zero_mem_delta)).apply i).mul
      ((close ht zero_mem_delta).apply i))).mono (by linarith only [r'.2.2])
  convert (g 0).add (g 1) using 1
  simp only [rate, Pi.sub_apply, Pi.add_apply]
  karith

theorem ring_y (h u i) : yOp i (ringOut h u) = ringOut h (yOp i u) :=
  funext fun _ => (mul_smul_comm ..).symm

theorem rate_dif (h y i) :
    HasDifZ (rate h) y (Pi.single i 1) (h i * y i) := by
  have t := HasDifZ.id (x:=y) (v:=Pi.single i 1)
  have b (j) := (HasDifZ.const (h j / 2)).mul ((t.apply j).mul (t.apply j))
  unfold rate
  convert! (b 0).add (b 1) using 1
  fin_cases i <;> simp <;> karith

theorem ring_p [Stage] [ElemTheory] (s : SoftZ u) (h i) :
    pOp i (ringOut h u) = ringOut h (pipe (h i) 1 i u) := by
  funext y
  have d : difZ (ringOut h u) y (Pi.single i 1) = _ :=
    ((rate_dif h y i).phase.mul (s.hasDifZ _ _)).difZ
  rw [pOp, d, ring_apply, pipe, Pi.add_apply, Pi.smul_apply, yOp, one_smul, pOp, smul_smul,
    KC.smul_def]
  rw [mul_add, mul_add]
  have z : -KC.I * KC.I = 1 := by simp
  linear_combination KC.phase (rate h y) * (↑(h i * y i)) * u y * z

theorem ring_kip (h u v) :
    kip2 (ringOut h u) (ringOut h v) = kip2 u v := by
  unfold kip2
  refine integralZ_congr fun y _ => ?_
  rw [kip_kc, kip_kc]
  rw [ring_apply, ring_apply, map_mul, mul_mul_mul_comm, KC.conj_phase, ← KC.phase_add,
    neg_add_cancel, KC.phase_zero, one_mul]

def scaleMap (d : Y) := Matrix.toLin' (Matrix.diagonal d)
def det (d : Y) := d 0 * d 1

def stretch (d : Y) : Orbital →ₗ[K] Orbital where
  toFun u y := K.sqrt (det d) • u (scaleMap d y)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

theorem scale_apply (d y i) : scaleMap d y i = d i * y i := by
  rw [scaleMap, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem stretch_apply (d u y) : stretch d u y = K.sqrt (det d) • u (scaleMap d y) := rfl

theorem det_scale (d) : LinearMap.det (scaleMap d) = det d := by
  rw [scaleMap, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two, det]

theorem scale_single (d i) : scaleMap d (Pi.single i 1) = d i • Pi.single i 1 := by
  funext j
  rw [scale_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split
  · subst j; rfl
  · rw [mul_zero, mul_zero]

section
variable {d : Y} (p : 0 < det d)

def scaled (p : 0 < det d) : Y ≃ₗ[K] Y :=
  (scaleMap d).equivOfDetNeZero (by rw [det_scale]; exact p.ne')

include p
theorem soft_stretch (s : SoftZ u) : SoftZ (stretch d u) :=
  soft_real _ (s.precomp _ (scaled p).injective)

theorem kip_stretch [Stage] (s : SoftZ u) (t : SoftZ v) :
    kip2 (stretch d u) (stretch d v) = kip2 u v := by
  change kip2 (K.sqrt (det d) • (u ∘ scaled p)) (K.sqrt (det d) • (v ∘ scaled p)) = _
  have m : IntegrableZ (fun y => kip (u y) (v y)) volumeZ := by
    simp only [kip_kc]
    exact (s.conj.mul t).integrableZ
  have l : kip2 (u ∘ scaled p) (v ∘ scaled p) = |LinearMap.det (scaleMap d)|⁻¹ • kip2 u v :=
    LinChangeTheory.volumeZ_comp_linearEquiv m (scaled p)
  rw [kip2_real_left, kip2_real_right, smul_smul, ← sq, K.sq_sqrt p.le, l, det_scale,
    abs_of_pos p, smul_smul, mul_inv_cancel₀ p.ne', one_smul]

end

theorem stretch_y (d u i) : stretch d (yOp i u) = d i • yOp i (stretch d u) := by
  funext y
  rw [stretch_apply, Pi.smul_apply, yOp, yOp, scale_apply, stretch_apply, smul_comm, mul_smul]

theorem stretch_p [Stage] (s : SoftZ u) (d i) :
    pOp i (stretch d u) = d i • stretch d (pOp i u) := by
  funext y
  have h : HasDifZ (fun y => u (scaleMap d y)) y (Pi.single i 1)
      (difZ u (scaleMap d y) (scaleMap d (Pi.single i 1))) := by
    simp only [HasDifZ, map_add, map_smul]
    exact s.hasDifZ _ _
  rw [scale_single, (s.holAt _).difZ_dir_smul] at h
  have e : difZ (stretch d u) y (Pi.single i 1) = _ :=
    (h.const_smul (K.sqrt (det d))).difZ
  rw [pOp, e, Pi.smul_apply, stretch_apply, pOp, mul_smul_comm, mul_smul_comm, smul_comm]

def center (k : Dyad) (i : Fin 2) := k i 1 / k i 2

def width (k : Dyad) (i : Fin 2) := K.sqrt (k i 2 / note (k i))

def sound (k : Dyad) := (stretch (width k)).comp (ringOut (center k))

theorem Strong.pos {k} (s : Strong k) : 0 < note k := K.sqrt_pos.mpr s.2

theorem Strong.sq {k} (s : Strong k) : note k ^ 2 = k 0 * k 2 - (k 1)^2 :=
  K.sq_sqrt s.2.le

def ClearTone (k : Dyad) := ∀ i, Strong (k i)

namespace ClearTone

variable {k : Dyad} (p : ClearTone k)
include p

theorem width_pos (i) : 0 < width k i := K.sqrt_pos.mpr (div_pos (p i).1 (p i).pos)

theorem det_pos : 0 < det (width k) := mul_pos (p.width_pos 0) (p.width_pos 1)

theorem width_sq (i) : width k i ^ 2 = k i 2 / note (k i) :=
  K.sq_sqrt (div_pos (p i).1 (p i).pos).le

variable [Stage]

theorem square_axis (s : SoftZ u) (i) :
    axis (k i) i u =
      (determinant (k i)/k i 2) • yOp i (yOp i u) +
      k i 2 • pipe (center k i) 1 i (pipe (center k i) 1 i u) := by
  have c : k i 2 * (center k i * 1) = k i 1 := by
    rw [mul_one, center, mul_div_cancel₀ _ (p i).1.ne']
  have g : determinant (k i) / k i 2 + k i 2 * (center k i)^2 = k i 0 := by
    unfold determinant center
    field_simp [(p i).1.ne']
    karith
  rw [← square s, axis, axis, song]
  change _ = _ + k i 2 • ((center k i)^2 • _ + (center k i * 1) • _ + 1^2 • _)
  symm
  rw [smul_add, smul_add, smul_smul, smul_smul _ (center k i * 1), c,
    ← add_assoc, ← add_assoc, ← add_smul, g, one_pow, one_smul]

variable [ElemTheory]

omit [Stage] in
theorem soft (s : SoftZ u) : SoftZ (sound k u) :=
  soft_stretch p.det_pos (soft_ring s _)

theorem kip (s : SoftZ u) (t : SoftZ v) :
    kip2 (sound k u) (sound k v) = kip2 u v :=
  (kip_stretch p.det_pos (soft_ring s _) (soft_ring t _)).trans (ring_kip ..)

theorem norm (s : SoftZ u) : knorm2 (sound k u) = knorm2 u := by
  rw [knorm2, knorm2, ← kip2_re, p.kip s s, kip2_re]

omit [Stage] [ElemTheory] p in
theorem through_y (i) : sound k (yOp i u) = width k i • yOp i (sound k u) := by
  rw [sound, LinearMap.comp_apply, LinearMap.comp_apply, ← ring_y, stretch_y]

theorem through_pipe (s : SoftZ u) (i) :
    sound k (pipe (center k i) 1 i u) = (width k i)⁻¹ • pOp i (sound k u) := by
  rw [sound, LinearMap.comp_apply, LinearMap.comp_apply, stretch_p (soft_ring s _),
    inv_smul_smul₀ (p.width_pos i).ne', ring_p s]

theorem through_axis (s : SoftZ u) (i) :
    sound k (axis (k i) i u) = note (k i) •
      (yOp i (yOp i (sound k u)) + pOp i (pOp i (sound k u))) := by
  rw [p.square_axis s, map_add, map_smul, map_smul, through_y, through_y, yOp_smul,
    p.through_pipe (soft_pipe s ..), p.through_pipe s, pOp_smul _ (soft_pOp _ (p.soft s)),
    smul_smul (width ..), smul_smul ((width ..)⁻¹), smul_smul, smul_smul,
    ← sq, ← sq, inv_pow, p.width_sq, smul_add]
  rw [div_mul_div_cancel₀ (p i).1.ne', inv_div, mul_div_cancel₀ _ (p i).1.ne',
    determinant, ← (p i).sq, sq, mul_div_cancel_right₀ _ (p i).pos.ne']

end ClearTone

variable [Stage]

theorem kip_sum (s : SoftZ u) (t : SoftZ v) (i) :
    kip2 u (yOp i (yOp i v)) + kip2 u (pOp i (pOp i v)) =
      kip2 u (kAnnih 1 i (kCreate 1 i v)) + kip2 u (kCreate 1 i (kAnnih 1 i v)) := by
  have z : (↑(K.sqrt 2) : KC)^2 = 2 := by exact_mod_cast (K.sq_sqrt zero_le_two)
  have g : conj ((↑(K.sqrt 2) : KC)/2) * (↑(K.sqrt 2) / 2) = 1/2 := by
    simp [map_ofNat]
    karith [z]
  have f : conj (KC.I * ↑(K.sqrt 2)/2) * (KC.I * ↑(K.sqrt 2)/2) = 1/2 := by
    rw [mul_div_assoc, map_mul, mul_mul_mul_comm, g]
    simp
  rw [← kip2_yOp, ← kip2_pOp i s (soft_pOp _ t),
    ← kip2_kCreate _ i s (softZ_kCreate _ i t), ← kip2_kAnnih _ i s (softZ_kAnnih _ i t),
    yOp_ladder, yOp_ladder, pOp_ladder, pOp_ladder,
    kip2_smul_left, kip2_smul_right, ← mul_assoc, g,
    kip2_smul_left, kip2_smul_right, ← mul_assoc, f]
  simp only [kip2_add_left, kip2_add_right, kip2_sub_left, kip2_sub_right]
  karith

theorem block (s : SoftZ u) (i) {m} (h : ModeIndex m) :
    kCoeff 1 (yOp i (yOp i u) + pOp i (pOp i u)) m = (2*m i+1) • kCoeff 1 u m := by
  have a : 0 ≤ m i + 1 := add_nonneg (h.nonneg i) zero_le_one
  rw [kCoeff, kip2_add_right, kip_sum (softZ_kMode unitary_one m) s]
  change kCoeff 1 (kAnnih 1 i (kCreate 1 i u)) m +
    kCoeff 1 (kCreate 1 i (kAnnih 1 i u)) m = _
  rw [kCoeff_kAnnih unitary_one i (softZ_kCreate _ _ s),
    kCoeff_kCreate unitary_one i (softZ_kAnnih _ _ s),
    kCoeff_kAnnih unitary_one i s, kCoeff_kCreate unitary_one i s,
    Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel, sub_add_cancel,
    add_sub_cancel_right, smul_smul, smul_smul, ← add_smul, ← sq, ← sq, K.sq_sqrt a,
    K.sq_sqrt (h.nonneg i)]
  congr 1
  karith

variable [ElemTheory] {k : Dyad}

theorem ClearTone.diagonal (p : ClearTone k) (s : SoftZ u) {m} (h : ModeIndex m) :
    kCoeff 1 (sound k (sing k u)) m = cost k m • kCoeff 1 (sound k u) m := by
  rw [sing, map_add, p.through_axis s, p.through_axis s, kCoeff_add,
    kCoeff_real, kCoeff_real, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    block (p.soft s) 0 h, block (p.soft s) 1 h, smul_smul, smul_smul, ← add_smul, cost]

/-! ## Expectation shifting -/

omit [ElemTheory] in
theorem int_little {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Pos] {f g : α → K}
    (l : IntegrableZ f μ) (k : IntegrableZ g μ) (nn : ∀ x, 0 ≤ g x) (h : ∀ x, f x ≺ₖ₀ g x) :
    integralZ μ f ≺ₖ₀ integralZ μ g := by
  refine klittle_base_iff.mpr fun r p => ?_
  rw [abs_of_nonneg (integralZ_nonneg k (fun x _ => nn x)), ← integralZ_const_mul]
  have z (x) := abs_le.mp (abs_of_nonneg (nn x) ▸ klittle_base_iff.mp (h x) r p :
    |f x| ≤ K.real r * g x)
  rw [abs_le, ← integralZ_neg]
  exact ⟨integralZ_mono (k.const_smul (K.real r)).neg l fun x _ => (z x).1,
    integralZ_mono l (k.const_smul (K.real r)) fun x _ => (z x).2⟩

def tally (u v : Orbital) (m : Y) := (conj (kCoeff 1 u m) * kCoeff 1 v m).re

omit [ElemTheory] in
theorem tally_int (s : SoftZ u) (t : SoftZ v) : IntegrableZ (tally u v) gridZ :=
  (((exists_modeBand_kCoeff unitary_one s).choose_spec.integrableZ.comp (g:=conj)
    (.conj .id) (map_zero _)).mul (exists_modeBand_kCoeff unitary_one t).choose_spec.integrableZ).comp
      (g:=KC.re) (.re .id) KC.zero_re

omit [ElemTheory] in
theorem kip_tally (s : SoftZ u) (t : SoftZ v) :
    (kip2 u v).re = integralZ gridZ (tally u v) := by
  rw [parseval_kCoeff unitary_one s t, re_integralZ]
  rfl

omit [Stage] [ElemTheory] in
theorem tally_self (u m) : tally u u m = (kCoeff 1 u m).abs^2 := by
  rw [tally, mul_comm, KC.mul_conj, KC.ofK_re, KC.sq_abs]

omit [ElemTheory] in
theorem norm_tally (s : SoftZ u) :
    knorm2 u ^ 2 = integralZ gridZ (tally u u) := by
  rw [← kip_tally s s, s.integrableZ.kip2_self, KC.ofK_re]

omit [ElemTheory] in
theorem tally_shift (s : SoftZ u) (t : SoftZ v) (τ : K)
    (h : ∀ m, ModeIndex m → ∃ r : K,
      kCoeff 1 v m = r • kCoeff 1 u m ∧ (r ≺ₖ₀ τ ∨ τ ≺ₖ₀ r)) :
    τ * (kip2 u v).re ≺ₖ₀ τ^2 * knorm2 u^2 + knorm2 v^2 := by
  rw [norm_tally s, norm_tally t, kip_tally s t, ← integralZ_const_mul, ← integralZ_const_mul,
    ← integralZ_add]
  refine int_little ((tally_int s t).const_smul τ)
      (((tally_int s s).const_smul (τ^2)).add (tally_int t t)) ?_ ?_
  · intro m
    rw [tally_self, tally_self]
    positivity
  intro m
  rw [tally_self, tally_self, tally]
  by_cases g : ModeIndex m
  · obtain ⟨r,e,b⟩ := h m g
    rw [e, mul_smul_comm, mul_comm (conj _), KC.mul_conj, KC.smul_re, KC.ofK_re, ← KC.sq_abs,
      KC.smul_def, KC.abs_mul, KC.abs_ofK, mul_pow, sq_abs, ← add_mul]
    rcases b with b|b <;> kgrow [b]
  · simp [kCoeff_of_not _ g]
    kgrow []

/-- Residual-size accuracy and absence of levels at precisely that distance
from a frequency improve the expectation to higher accuracy there. -/
theorem ClearTone.shift (p : ClearTone k) (s : SoftZ u) (n : knorm2 u = 1)
    {τ e : K} (ne : τ ≠ 0)
    (l : ∀ m, ModeIndex m → cost k m - e ≺ₖ₀ τ ∨ τ ≺ₖ₀ cost k m - e)
    (a : knorm2 (sing k u - e • u) ≲ₖ τ) :
    (kip2 u (sing k u)).re - e ≺ₖ₀ τ := by
  let v := sing k u - e • u
  have t : SoftZ v := (soft_sing s _).sub (soft_real _ s)
  have z : τ * (kip2 u v).re ≺ₖ₀ τ^2 * knorm2 u^2 + knorm2 v^2 := by
    rw [← p.kip s t, ← p.norm s, ← p.norm t]
    refine tally_shift (p.soft s) (p.soft t) τ (fun m h => ⟨_,?_,l m h⟩)
    unfold v
    rw [map_sub, map_smul, kCoeff_sub, kCoeff_real, Pi.sub_apply, Pi.smul_apply, p.diagonal s h,
      sub_smul]
  unfold v at z
  rw [kip2_sub_right, kip2_real_right, KC.sub_re, KC.smul_re,
      s.integrableZ.kip2_self, KC.ofK_re, n, one_pow, mul_one] at z
  kgrow [z, a, ne]

end Lyre

open Lyre
section
variable [Stage]

theorem stretch_norm {d} (p : 0 < Lyre.det d) (s : SoftZ u) :
    knorm2 (stretch d u) = knorm2 u := by
  rw [knorm2, knorm2, ← kip2_re, kip_stretch p s s, kip2_re]

theorem Regular.yPos (s : Regular u) (i) : Regular (yOp i u) :=
  ⟨soft_yOp i s.soft, fun j => (sob_yOp i s.soft j).trans (s.sob _)⟩

theorem Regular.pMom (s : Regular u) (i) : Regular (pOp i u) :=
  ⟨soft_pOp i s.soft, fun j => (sob_pOp i s.soft j).trans (s.sob _)⟩

theorem annih_bound (s : SoftZ u) {j i}
    (y : sob j (yOp i u) ≲ₖ 1) (p : sob j (pOp i u) ≲ₖ 1) :
    sob j (kAnnih 1 i u) ≲ₖ 1 := by
  have eq : kAnnih 1 i u = (K.sqrt 2)⁻¹ • (yOp i u + KC.I • pOp i u) := by
    funext z
    rw [kAnnih_one, Pi.smul_apply, Pi.add_apply, yOp, Pi.smul_apply, pOp, smul_eq_mul, ← mul_assoc]
    simp [KC.smul_def, div_eq_inv_mul, mul_add]
  rw [eq, sob_smulK]
  have h := sob_add_le (soft_yOp i s) (soft_smul KC.I (soft_pOp i s)) j
  rw [sob_smul, KC.abs_I] at h
  kgrow [h, y, p, sob_nonneg j (yOp i u + KC.I • pOp i u), K.sq_sqrt zero_le_two]

theorem Regular.stretched (s : Regular u) {d} (p : 0 < Lyre.det d) (l : ∀ i, d i ≐ₖ 1) :
    Regular (stretch d u) := by
  refine ⟨soft_stretch p s.soft, ?_⟩
  intro j
  induction j generalizing u with
  | zero => rw [sob_zero (soft_stretch p s.soft), stretch_norm p s.soft]; exact s.norm
  | succ j ih =>
    refine (sob_succ (soft_stretch p s.soft) j).1.trans ?_
    rw [stretch_norm p s.soft, Fin.sum_univ_two]
    have h (i) : Mem.sob j (kAnnih 1 i (stretch d u)) ≲ₖ 1 := by
      apply annih_bound (soft_stretch p s.soft)
      · have t := ih (s.yPos i)
        rw [stretch_y, sob_smulK] at t
        kgrow [t, l i]
      · rw [stretch_p s.soft, sob_smulK]
        kgrow [ih (s.pMom i), l i]
    kgrow [s.norm, h 0, h 1]

end

/-! ## The incident quadratic -/

namespace PreludeQ

def σ := K.real squeeze
def d := K.sqrt σ

theorem σ_pos : 0 < σ := by simpa [σ] using K.real_strictMono squeeze_pos
theorem σ_lt : σ < 1 := by simpa [σ] using K.real_strictMono squeeze_lt_one
theorem σ_lim : σ ≐ₖ 1 := by
  unfold σ
  kgrow [squeeze_pos]
theorem d_pos : 0 < d := K.sqrt_pos.mpr σ_pos
theorem d_sq : d ^ 2 = σ := K.sq_sqrt σ_pos.le
theorem d_lim : d ≐ₖ 1 := by kgrow [d_sq, σ_lim]

variable [Stage]

def high := (2 - K.real edge)/4
def low := -K.real edge/4

theorem rate_eq : low = high * σ^2 := by
  have h : -edge/4 = (2-edge)/4 * squeeze^2 := by
    rw [squeeze_sq]
    field_simp [show 2-edge ≠ 0 by karith [edge_neg]]
  simpa [low, high, σ, map_ofNat] using congrArg K.real h

theorem high_pos : 0 < high :=
  div_pos (by have h : K.real edge < 0 := by simpa using K.real_strictMono edge_neg
              karith [h]) (by norm_num)

theorem high_lim : high ≐ₖ 1 := by
  have e : high = K.real ((2-edge)/4) := by simp [high, map_ofNat]
  rw [e]
  kgrow [show 0 < (2-edge)/4 by karith [edge_neg]]

def tune : Dyad := fun _ => ![low, 0, high]

theorem det_tune (i) : determinant (tune i) = (high*σ)^2 := by
  change low * _ - 0^2 = _
  rw [rate_eq]
  change _ * high - _ = _
  karith

theorem clear : ClearTone tune := fun i =>
  ⟨high_pos, by rw [det_tune]; exact pow_pos (mul_pos high_pos σ_pos) _⟩

theorem note_tune (i) : note (tune i) = high*σ := by
  rw [note, det_tune, K.sqrt_sq (mul_pos high_pos σ_pos).le]

theorem gamma_tune : gamma tune = 2*(high*σ) := by rw [gamma, note_tune, note_tune, two_mul]

theorem gamma_pos : 0 < gamma tune := by
  rw [gamma_tune]
  exact mul_pos zero_lt_two (mul_pos high_pos σ_pos)

theorem gamma_lim : gamma tune ≐ₖ 1 := by rw [gamma_tune]; kgrow [high_lim, σ_lim]

theorem width_tune : Lyre.width tune = fun _ => d⁻¹ := by
  funext i
  rw [Lyre.width, note_tune]
  change K.sqrt (high/_) = _
  rw [← div_div, div_self high_pos.ne', one_div, ← d_sq,
    ← inv_pow, K.sqrt_sq (inv_nonneg.mpr d_pos.le)]

omit [Stage] in
theorem chord_zero (x) : chord (x/2) 0 = (1 + K.cos x)/2 := by
  have h := double_cos (x/2)
  rw [show 2*(x/2) = x by karith] at h
  change K.cos _ ^ 2 = _
  karith [h]

omit [Stage] in
theorem chord_two (x) : chord (x/2) 2 = (1 - K.cos x)/2 := by
  have h : K.cos _ ^ 2 = _ := chord_zero x
  change K.sin _ ^ 2 = _
  karith [h, K.sin_sq_add_cos_sq (x/2)]

omit [Stage] in
theorem chord_one (x) : chord (x/2) 1 = -K.sin x/2 := by
  have h := double_sin (x/2)
  rw [show 2*(x/2) = x by karith] at h
  change -K.sin _ * K.cos _ = _
  karith [h]

theorem chord_avg (i j) :
    (∫ᶻ x, beam ground x * chord (x/2) j ∂circleZ) = 2 * tune i j := by
  have c (w) (h : ∀ x, 2* (beam ground x * chord (x/2) j) = w x)
      (l : integralZ circleZ w = 4 * tune i j) :
      (∫ᶻ x, beam ground x * chord (x/2) j ∂circleZ) = 2 * tune i j := by
    have r := integralZ_congr (μ:=circleZ) (fun x _ => h x)
    rw [integralZ_const_mul, l] at r
    karith [r]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> decide) with rfl|rfl|rfl
  · apply c (fun x => beam ground x + beam ground x * K.cos x)
    · intro x; rw [chord_zero]; karith
    · rw [integralZ_add, beam_mass, beam_cos]
      change _ = 4 * low
      unfold low
      karith
  · apply c (fun x => -(beam ground x * K.sin x))
    · intro x; rw [chord_one]; karith
    · rw [integralZ_neg, beam_sin]
      change _ = 4 * 0
      karith
  · apply c (fun x => beam ground x - beam ground x * K.cos x)
    · intro x; rw [chord_two]; karith
    · rw [integralZ_sub, beam_mass, beam_cos]
      change _ = 4 * high
      unfold high
      karith

theorem tune_avg : tune = ∫ᶻ x, (1 - K.cos x) •
    (fun _ => (focus (x/2) / 2) • chord (x/2)) ∂circleZ := by
  funext i j
  rw [integralZ_apply, integralZ_apply]
  apply (mul_right_inj' (show (2:K) ≠ 0 by norm_num)).mp
  rw [← chord_avg, ← integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, focus_half, smul_eq_mul, smul_eq_mul, beam]
  karith

theorem Q_eq (s : SoftZ u) : Q u = sing tune u := by
  funext y
  rw [Q, tune_avg, sing_integral]
  refine integralZ_congr fun x _ => ?_
  rw [sing_smul, chant s (fun _ => focus (x/2)/2), Pi.smul_apply]
  have e : quad (x/2) = fun z =>
      (focus (x/2)/2 * z 0^2 + focus (x/2)/2 * z 1^2) • (1:KC) := by
    funext z
    rw [quad, dot_plane]
    congr 1
    karith
  rw [e]

theorem flat (u) : sound tune u = stretch (fun _ => d⁻¹) u := by
  rw [sound, LinearMap.comp_apply, width_tune]
  have c (i) : center tune i = 0 := zero_div _
  have h : ringOut (center tune) u = u := by
    funext y
    simp [ring_apply, rate, c]
  rw [h]

theorem soft_sound (s : Regular u) : Regular (sound tune u) := by
  rw [flat, ← width_tune]
  exact s.stretched clear.det_pos (by rw [width_tune]; intro i; kgrow [d_lim])

theorem cost_tune (m) : cost tune m = gamma tune * (1+kDeg m) := by
  rw [cost, note_tune, note_tune, gamma_tune, kDeg, Fin.sum_univ_two]
  karith

theorem sing_bulk [ElemTheory] (s : SoftZ u) :
    sound tune (sing tune u) = gamma tune • bulk (sound tune u) :=
  kCoeff_ext unitary_one (clear.soft (soft_sing s _)) (soft_real _ (soft_bulk (clear.soft s)))
    fun m h => by
      rw [clear.diagonal s h, cost_tune, kCoeff_real, Pi.smul_apply,
        bulk_eq (clear.soft s), kCoeff_add, Pi.add_apply, kCoeff_kNumber unitary_one (clear.soft s),
        mul_smul, add_smul, one_smul]

omit [Stage] in
theorem stretch_const {c : K} (p : 0 ≤ c) (u y) :
    stretch (fun _ => c) u y = c • u (c • y) := by
  rw [stretch_apply, Lyre.det, ← sq, K.sqrt_sq p]
  rw [show scaleMap (fun _ => c) y = c • y from funext fun i => scale_apply ..]

omit [Stage] in
theorem squeezed_eq : squeezed = stretch (fun _ => d) kVac := by
  have g : K.sqrt (K.real squeeze/K.pi) = d * (K.sqrt K.pi)⁻¹ := by
    have e : σ/K.pi = (d * (K.sqrt K.pi)⁻¹)^2 := by
      rw [mul_pow, d_sq, inv_pow, K.sq_sqrt K.pi_pos.le, div_eq_mul_inv]
    exact (congrArg K.sqrt e).trans (K.sqrt_sq (mul_nonneg d_pos.le (inv_nonneg.mpr (K.sqrt_nonneg _))))
  funext y
  rw [squeezed, stretch_const d_pos.le, kVac, dim_Y, inv_pow,
    K.sq_sqrt (K.sqrt_nonneg _), pairZ_smul_left, pairZ_smul_right, ← mul_assoc d, ← sq, d_sq, g,
    σ, neg_mul, KC.smul_def, mul_one, KC.smul_def, ← KC.ofK_mul, mul_assoc]

theorem vac_regular : Regular kVac := by
  have s : SoftZ (kVac : Orbital) := softZ_kVac
  refine ⟨s, fun j => ?_⟩
  refine (.trans (.of_le (sob_nonneg ..) (sob_mono s (Nat.le_add_right j 2))) ?_)
  have h := (sob_number s j).1
  rwa [knorm2_kVac, kNumber_kVac, show sob j 0 = 0 from (sob_eq_zero SoftZ.zero j).mpr rfl, add_zero] at h

theorem squeezed_regular : Regular squeezed := by
  rw [squeezed_eq]
  exact vac_regular.stretched (mul_pos d_pos d_pos) (fun _ => d_lim)

theorem play_squeezed : sound tune squeezed = kVac := by
  funext y
  rw [flat, stretch_const (inv_pos.mpr d_pos).le, squeezed_eq, stretch_const d_pos.le,
    smul_smul, smul_smul, inv_mul_cancel₀ d_pos.ne', mul_inv_cancel₀ d_pos.ne', one_smul, one_smul]

theorem play_injective : Function.Injective (sound tune) := by
  intro u v h
  funext y
  have z := congrFun h (d • y)
  rw [flat, flat, stretch_const (inv_pos.mpr d_pos).le, stretch_const (inv_pos.mpr d_pos).le,
    inv_smul_smul₀ d_pos.ne'] at z
  exact smul_right_injective _ (inv_pos.mpr d_pos).ne' z

variable [ElemTheory]

theorem unit : kip2 squeezed squeezed = 1 := by
  rw [← clear.kip squeezed_regular.soft squeezed_regular.soft, play_squeezed, kip2_kVac]

theorem norm : knorm2 squeezed = 1 := by
  rw [← clear.norm squeezed_regular.soft, play_squeezed, knorm2_kVac]

theorem eigen : Q squeezed = gamma tune • squeezed := by
  apply play_injective
  rw [Q_eq squeezed_regular.soft, sing_bulk squeezed_regular.soft, map_smul, play_squeezed,
    bulk_eq vac_regular.soft, kNumber_kVac, add_zero]

theorem gap_eq : gap = gamma tune := by
  rw [gap, eigen, kip2_real_right, unit, KC.smul_re, KC.one_re, mul_one]

omit [ElemTheory] in
theorem adj_Q (s : SoftZ u) (t : SoftZ v) : kip2 (Q u) v = kip2 u (Q v) := by
  rw [Q_eq s, Q_eq t, adj_sing s t]

omit [Stage] [ElemTheory] in
theorem one_deg {m : Y} (h : ModeIndex m) (ne : m ≠ 0) : 1 ≤ kDeg m := by
  have p : 0 < kDeg m := lt_of_not_ge fun e => ne (funext fun i =>
    le_antisymm ((h.le_deg i).trans e) (h.nonneg i))
  simpa using IntK.zero.add_one_le (int_kDeg h.cartInt) p

omit [ElemTheory] in
theorem bulk_gap (s : SoftZ u) :
    2 * knorm2 u ^ 2 ≤ (kip2 u (bulk u)).re + (kip2 kVac u).abs ^ 2 := by
  have g : knorm2 (kVac : Orbital) ^ 2 = 1 := by rw [knorm2_kVac, one_pow]
  rw [← mul_one ((kip2 kVac u).abs ^ 2), ← g, norm_tally vac_regular.soft, norm_tally s,
    kip_tally s (soft_bulk s), ← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_add]
  refine integralZ_mono ((tally_int s s).const_smul (2:K))
    ((tally_int s (soft_bulk s)).add
      ((tally_int vac_regular.soft vac_regular.soft).const_smul ((kip2 kVac u).abs ^ 2))) ?_
  intro m _
  rw [tally_self, tally_self, tally, bulk_eq s, kCoeff_add, Pi.add_apply,
    kCoeff_kNumber unitary_one s,
    show ∀ z : KC, z + kDeg m • z = (1 + kDeg m) • z from fun z => by rw [add_smul, one_smul],
    mul_smul_comm, mul_comm (conj _), KC.mul_conj, KC.smul_re, KC.ofK_re, ← KC.sq_abs]
  by_cases z : m = 0
  · subst m
    rw [kCoeff, kCoeff, kMode_zero unitary_one, kip2_kVac, KC.abs_one, show kDeg (0:Y) = 0 by
      simp [kDeg]]
    karith
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases h : ModeIndex m
  · exact mul_le_mul_of_nonneg_right (by karith [one_deg h z]) (sq_nonneg _)
  simp [kCoeff_of_not _ h]

theorem gap_Q (s : SoftZ u) :
    2 * gap * knorm2 u ^ 2 ≤ (kip2 u (Q u)).re + gap * (kip2 squeezed u).abs ^ 2 := by
  rw [gap_eq, Q_eq s, ← clear.kip s (soft_sing s _), ← clear.kip squeezed_regular.soft s,
    sing_bulk s, play_squeezed, kip2_real_right, KC.smul_re, ← clear.norm s]
  karith [gamma_pos * bulk_gap (clear.soft s)]

omit [Stage] [ElemTheory] in
theorem mirror : Mirror false squeezed := by
  have h (y : Y) : squeezed y = (↑(K.sqrt (K.real squeeze / K.pi) *
      K.exp (-K.real squeeze * (y 0 * y 0 + y 1 * y 1) / 2)) : KC) := by
    rw [squeezed, dot_plane, KC.smul_def, mul_one]
  constructor
  · intro y; simp [h]
  · intro y; simp [h]
  · intro y; simp [h]

section
omit [ElemTheory]

def bird (i : Fin 2) : Orbital := kMode 1 (Pi.single i 1)
def halfRoot : K := K.sqrt 2 / 2

theorem wing (i) :
    yOp i kVac = halfRoot • bird i ∧ pOp i kVac = KC.I • yOp i kVac := by
  have g : kCreate 1 i (kVac : Orbital) = bird i := by
    rw [← kMode_zero unitary_one, kCreate_kMode unitary_one, Pi.zero_apply, zero_add,
      K.sqrt_one, one_smul, zero_add, bird]
  have l : kAnnih 1 i (kVac : Orbital) = 0 := by
    rw [← kMode_zero unitary_one, kAnnih_kMode unitary_one, Pi.zero_apply, K.sqrt_zero, zero_smul]
  rw [yOp_ladder, pOp_ladder, g, l, add_zero, sub_zero]
  constructor
  · funext y
    rw [Pi.smul_apply, Pi.smul_apply, KC.smul_def, halfRoot, KC.ofK_div, KC.ofK_ofNat]
    rfl
  · rw [smul_smul, mul_div_assoc]

def shot : K := d⁻¹ * halfRoot
def variance := 1 / (2 * σ)

omit [Stage] in
theorem shot_sq : shot ^ 2 = variance := by
  rw [shot, halfRoot, mul_pow, inv_pow, d_sq, div_pow, K.sq_sqrt zero_le_two, variance, ← div_div]
  karith

theorem y_bird (i) : sound tune (yOp i squeezed) = shot • bird i := by
  rw [ClearTone.through_y, play_squeezed, (wing i).1, width_tune, smul_smul, shot]

theorem p_formula (i) :
    pOp i squeezed = KC.I • σ • yOp i squeezed := by
  -- apply sound, or from stretch
  rw [squeezed_eq, stretch_p vac_regular.soft, (wing i).2, ← d_sq, sq]
  rw [mul_smul, ← stretch_y (fun _ => d)]
  funext y
  simp only [Pi.smul_apply, stretch_apply]
  rw [smul_comm _ KC.I, smul_comm _ KC.I]

theorem bird_kip (i j) : kip2 (bird i) (bird j) = if i=j then 1 else 0 := by
  rw [bird, bird, kip2_kMode unitary_one (.single i)]
  have h : (Pi.single i 1 : Y) = Pi.single j 1 ↔ i=j := by
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    by_contra n
    simpa [n] using congrFun e i
  simp only [h]

end

theorem y_kip (i j) :
    kip2 (yOp i squeezed) (yOp j squeezed) = if i=j then variance • (1:KC) else 0 := by
  have s := squeezed_regular.soft
  rw [← clear.kip (soft_yOp _ s) (soft_yOp _ s), y_bird, y_bird, kip2_real_left, kip2_real_right,
    smul_smul, ← sq, shot_sq, bird_kip]
  split <;> simp

omit [ElemTheory] in
theorem bird_loss (s : SoftZ u) (i) :
    knorm2 (u - kip2 (bird i) u • bird i)^2 = knorm2 u^2 - (kip2 (bird i) u).abs^2 := by
  have t : SoftZ (u - kip2 (bird i) u • bird i) :=
    s.sub (soft_smul _ (softZ_kMode unitary_one _))
  rw [← KC.ofK_inj]
  rw [← t.integrableZ.kip2_self, KC.ofK_sub, ← s.integrableZ.kip2_self,
    kip2_sub_left, kip2_sub_right, kip2_smul_left, kip2_sub_right, kip2_smul_right, kip2_smul_right,
    bird_kip, ite_eq_left rfl, mul_one, sub_self, mul_zero, sub_zero, KC.sq_abs,
    ← KC.mul_conj, kip2_conj_symm]

omit [ElemTheory] in
theorem bessel (s : SoftZ u) :
    ∑ i, (kip2 (bird i) u).abs^2 ≤ knorm2 u^2 := by
  have t : SoftZ (u - kip2 (bird 0) u • bird 0) :=
    s.sub (soft_smul _ (softZ_kMode unitary_one _))
  rw [Fin.sum_univ_two, ← le_sub_iff_add_le', ← bird_loss s 0]
  have e : kip2 (bird 1) (u - kip2 (bird 0) u • bird 0) = kip2 (bird 1) u := by
    rw [kip2_sub_right, kip2_smul_right, bird_kip, ite_eq_right (by decide), mul_zero, sub_zero]
  rw [← e, ← sub_nonneg, ← bird_loss t]
  exact sq_nonneg _

theorem y_bessel (s : SoftZ u) :
    ∑ i, (kip2 (yOp i squeezed) u).abs^2 ≤ variance * knorm2 u^2 := by
  have g (i) :
      (kip2 (yOp i squeezed) u).abs^2 = variance * (kip2 (bird i) (sound tune u)).abs^2 := by
    rw [← clear.kip (soft_yOp _ squeezed_regular.soft) s, y_bird, kip2_real_left, KC.smul_def,
      KC.abs_mul, KC.abs_ofK, mul_pow, sq_abs, shot_sq]
  simp_rw [g]
  rw [← Finset.mul_sum, ← clear.norm s]
  exact mul_le_mul_of_nonneg_left (bessel (clear.soft s)) (shot_sq ▸ sq_nonneg shot)

/-! ## Price of displacement -/

section
omit [ElemTheory]

omit [Stage] in
theorem price_angle (θ) (a b : KC) :
    (K.cos θ • a - K.sin θ • b).abs^2 =
      chord θ 0 * a.abs^2 + chord θ 2 * b.abs^2 +
      chord θ 1 * (2 * (conj a * b).re) := by
  rw [KC.sq_abs, KC.sq_abs, KC.sq_abs]
  change _ = K.cos _ ^ 2 * _ + K.sin _ ^ 2 * _ + (-K.sin _ * K.cos _) * _
  simp only [KC.normSq_apply, KC.sub_re, KC.sub_im, KC.smul_re, KC.smul_im,
    KC.mul_re, KC.conj_re, KC.conj_im]
  karith

theorem price_one (k y p i) :
    (∫ᶻ x, beam ground x * (displace k y p x i).abs^2 ∂circleZ) =
      2*low * (y i).abs^2 + 2*high * (p i).abs^2 := by
  have g (x) : beam ground x * (displace k y p x i).abs^2 =
      beam ground x * chord (x/2) 0 * (y i).abs^2 +
      beam ground x * chord (x/2) 2 * (p i).abs^2 +
      beam ground x * chord (x/2) 1 * (2 * (conj (y i)*p i).re) := by
    rw [displace, KC.abs_mul, KC.abs_phase, one_mul, price_angle]
    karith
  simp_rw [g]
  rw [integralZ_add, integralZ_add, integralZ_mul_const, integralZ_mul_const, integralZ_mul_const,
    chord_avg i, chord_avg i, chord_avg i, show tune i 1 = 0 from rfl, mul_zero, zero_mul, add_zero]
  rfl

theorem price_displace (k y p) :
    direct (displace k y p) =
      ∑ i, (2*low * (y i).abs^2 + 2*high * (p i).abs^2) := by
  unfold direct
  simp_rw [focus_half, show ∀ x, (1-K.cos x)*glow ground x = beam ground x from fun _ => rfl,
    Finset.mul_sum]
  rw [integralZ_sum]
  simp_rw [price_one]

omit [Stage] in
theorem parallelogram (a b : KC) :
    (a+b).abs^2 + (a-b).abs^2 = 2*(a.abs^2 + b.abs^2) := by
  simp only [KC.sq_abs, KC.normSq_apply, KC.add_re, KC.add_im, KC.sub_re, KC.sub_im]
  karith

theorem price_mean (a b i) :
    2*low * (yMean a b i).abs^2 + 2*high * (pMean a b i).abs^2 =
      4*low * ((kip2 (yOp i squeezed) a).abs^2 + (kip2 (yOp i squeezed) b).abs^2) := by
  let x := kip2 (yOp i squeezed) a
  let y := kip2 b (yOp i squeezed)
  have t : pMean a b i = -KC.I * (σ • (x-y)) := by
    rw [pMean, LinkedPair.moment, p_formula, kip2_smul_left, kip2_smul_right, kip2_real_left,
      kip2_real_right, KC.conj_I, smul_sub, mul_sub, neg_mul, neg_mul, sub_neg_eq_add]
  rw [t, KC.abs_mul, KC.abs_neg, KC.abs_I, one_mul, KC.smul_def, KC.abs_mul, KC.abs_ofK,
    mul_pow, sq_abs, ← kip2_conj_symm _ b, KC.abs_conj, rate_eq]
  change 2*_*(x+y).abs^2 + _ = _
  karith [parallelogram x y * (high * σ^2)]

theorem gain_variance : 4*low * variance = gamma tune := by
  rw [variance, gamma_tune, rate_eq]
  field_simp [σ_pos.ne']
  karith

theorem low_pos : 0 < low := by rw [rate_eq]; exact mul_pos high_pos (pow_pos σ_pos _)

end

theorem direct_le (s : SoftZ u) (t : SoftZ v) (k) :
    direct (displace k (yMean u v) (pMean u v)) ≤ gap * (knorm2 u ^ 2 + knorm2 v ^ 2) := by
  rw [price_displace, gap_eq, ← gain_variance]
  simp_rw [price_mean]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc _ variance, mul_add variance]
  exact mul_le_mul_of_nonneg_left (add_le_add (y_bessel s) (y_bessel t))
    (mul_nonneg (by norm_num) low_pos.le)

end PreludeQ

/-! ## Quartic moment bound on a number shell -/

namespace Lyre
open scoped KArith.Vector

def span (u) := Zbar (Zop u)
def cross (p q) := K.sqrt p * K.sqrt q

theorem adj_span (u v) : kip2 u (span v) = kip2 (span u) v := by
  rw [span, span, kip_Zbar, kip_Zop]

theorem span_apply (u y) : span u y = pairZ y y • u y := by
  rw [span, Zbar, Zop, ← mul_assoc, dot_z, mul_comm (conj _), KC.mul_conj, KC.ofK_re, KC.smul_def]

theorem span_eq (u) : span u = yOp 0 (yOp 0 u) + yOp 1 (yOp 1 u) := by
  funext y
  rw [span_apply, dot_plane, add_smul, mul_smul, mul_smul]
  rfl

def Single (m : K) (u : Orbital) : Prop := ∀ p q, cf u p q ≠ 0 → 1+p+q = m

variable {m : K} [Stage]

theorem soft_span (s : SoftZ u) : SoftZ (span u) := soft_Zbar (soft_Zop s)

theorem cf_span (s : SoftZ u) (p q) :
    cf (span u) p q =
      (1+p+q) • cf u p q -
      cross (p+1) (q+1) • cf u (p+1) (q+1) -
      cross p q • cf u (p-1) (q-1) := by
  rw [span, Zbar_eq, cf_sub, cf_annih0 (soft_Zop s), cf_create1 (soft_Zop s),
    Zop_eq, cf_sub, cf_sub, cf_create0 s, cf_annih1 s, cf_create0 s, cf_annih1 s]
  rw [add_sub_cancel_right, sub_add_cancel, cross, cross]
  by_cases z : cf u p q = 0
  · rw [z]; kmodule K
  obtain ⟨hp,hq⟩ := valid_cf z
  kmodule K [K.sq_sqrt (add_nonneg hp.nn zero_le_one) * cf u p q,
    K.sq_sqrt hq.nn * cf u p q]

omit [Stage] in
theorem Single.zero (h : Single m u) {p q} (n : 1+p+q ≠ m) : cf u p q = 0 := by
  by_contra z
  exact n (h p q z)

theorem cf_double (s : SoftZ u) (h : Single m u) (p q) (z : cf u p q ≠ 0) :
    cf (span (span u)) p q = (m^2 + m + 2*p*q) • cf u p q := by
  obtain ⟨hp,hq⟩ := valid_cf z
  have e := h p q z
  rw [cf_span (soft_span s), cf_span s, cf_span s, cf_span s,
    add_sub_cancel_right, add_sub_cancel_right, sub_add_cancel, sub_add_cancel,
    h.zero (p:=p+1) (q:=q+1) (by karith [e]), h.zero (p:=p-1) (q:=q-1) (by karith [e]),
    h.zero (p:=p+1+1) (q:=q+1+1) (by karith [e]), h.zero (p:=p-1-1) (q:=q-1-1) (by karith [e])]
  have t : (1+p+q)^2 + cross (p+1) (q+1) ^ 2 + cross p q ^ 2 = m^2+m+2*p*q := by
    rw [cross, cross, mul_pow, mul_pow]
    rw [K.sq_sqrt hp.nn, K.sq_sqrt hq.nn, K.sq_sqrt (add_nonneg hp.nn zero_le_one),
      K.sq_sqrt (add_nonneg hq.nn zero_le_one), ← e]
    karith
  kmodule K [t * cf u p q]

theorem fourth_bound (s : SoftZ u) (h : Single m u) :
    (m^2+m) * knorm2 u ^ 2 ≤ knorm2 (span u) ^ 2 ∧
    knorm2 (span u) ^ 2 ≤ ((3*m^2+1)/2) * knorm2 u ^ 2 := by
  rw [← kip_re s, ← kip_re (soft_span s), ← adj_span u, ← KC.smul_re,
    ← kip2_real_right, ← KC.smul_re, ← kip2_real_right]
  have t := soft_span (soft_span s)
  constructor
  · refine form_le s (soft_real _ s) s t fun p q hp hq => ?_
    by_cases z : cf u p q = 0
    · simp [z]
    rw [cf_double s h p q z, cf_real, conj_prod_smul, conj_prod_smul, conj_prod]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    karith [hp.nn * hq.nn]
  · refine form_le s t s (soft_real _ s) fun p q _ _ => ?_
    by_cases z : cf u p q = 0
    · simp [z]
    rw [cf_double s h p q z, cf_real, conj_prod_smul, conj_prod_smul, conj_prod]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← h p q z]
    karith [sq_nonneg (p-q)]

theorem single_rot (s : SoftZ u) (h : Single m u) (θ) :
    qRot θ u = KC.phase (-θ*(m-1)) • u := by
  refine cf_ext (soft_qRot s _) (soft_smul _ s) fun p q _ _ => ?_
  rw [cf_rot s, cf_smul]
  by_cases z : cf u p q = 0
  · rw [z, mul_zero, mul_zero]
  rw [show p+q = m-1 by karith [h p q z]]

theorem single_span_rot (s : SoftZ u) (h : Single m u) (θ) :
    knorm2 (span (qRot θ u)) = knorm2 (span u) := by
  have e (c : KC) : span (c • u) = c • span u := by
    funext y; rw [span_apply, Pi.smul_apply, Pi.smul_apply, span_apply, smul_comm]
  rw [single_rot s h, e, knorm2_smul, KC.abs_phase, one_mul]

def isolate (m) (u : Orbital) := kProj (m-1) u - kProj (m-2) u

theorem soft_isolate (s : SoftZ u) (m) : SoftZ (isolate m u) :=
  (softZ_kProj _ s).sub (softZ_kProj _ s)

theorem single_isolate (s : SoftZ u) (i : IntK m) : Single m (isolate m u) := by
  intro p q z
  obtain ⟨hp,hq⟩ := valid_cf z
  rw [isolate, cf_sub, cf_proj s, cf_proj s] at z
  by_contra ne
  rcases lt_or_gt_of_ne ne with l|l
  · have r := ((IntK.one.add hp.int).add hq.int).add_one_le i l
    rw [ite_eq_left (by karith [r]), ite_eq_left (by karith [r]), sub_self] at z
    exact z rfl
  · rw [ite_eq_right (by karith [l]), ite_eq_right (by karith [l]), sub_self] at z
    exact z rfl

theorem cf_bulk (s : SoftZ u) (p q) : cf (bulk u) p q = (1+p+q) • cf u p q := by
  rw [bulk_eq s, cf_add, cf_number s, add_assoc, add_smul 1, one_smul]

theorem isolate_bound (s : SoftZ u) (i : IntK m) :
    sob 2 (u - isolate m u) ≤ (1+|m|) * knorm2 (bulk u - m • u) := by
  rw [← abs_of_nonneg (show 0 ≤ 1+|m| by positivity), ← knorm2_smulK]
  change knorm2 (bulk _) ≤ _
  refine cf_compare (soft_bulk (soft_sub s (soft_isolate s m)))
    (soft_real _ (soft_sub (soft_bulk s) (soft_real _ s))) fun p q hp hq => ?_
  rw [cf_bulk (soft_sub s (soft_isolate s m)), cf_sub, cf_real, cf_sub,
    cf_bulk s, cf_real, ← sub_smul, abs_smul, abs_smul, abs_smul]
  by_cases z : 1+p+q=m
  · rw [isolate, cf_sub, cf_proj s, cf_proj s, ite_eq_left (by karith [z]), ite_eq_right (by karith [z]),
      sub_zero, sub_self, KC.abs_zero, mul_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (KC.abs_nonneg _))
  rw [(single_isolate s i).zero z, sub_zero, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (KC.abs_nonneg _)
  have nz : 1 ≤ |1+p+q-m| := by
    have j := (IntK.one.add hp.int).add hq.int
    rcases lt_or_gt_of_ne z with l|l
    · karith [j.add_one_le i l, neg_le_abs (1+p+q-m)]
    · karith [i.add_one_le j l, le_abs_self (1+p+q-m)]
  rw [abs_of_nonneg (show 0 ≤ 1+|m| by positivity)]
  have h := abs_add_le (1+p+q-m) m
  rw [sub_add_cancel] at h
  karith [h, abs_nonneg m * nz]

theorem norm_diff (s : SoftZ u) (t : SoftZ v) :
    |knorm2 u - knorm2 v| ≤ knorm2 (u-v) := by
  have r := soft_sub s t
  have l := sob_add_le r t 0
  have h := sob_sub_le s r 0
  rw [sub_add_cancel, sob_zero s, sob_zero t, sob_zero r] at l
  rw [sub_sub_cancel, sob_zero s, sob_zero t, sob_zero r] at h
  exact abs_le.mpr ⟨by karith [h], by karith [l]⟩

theorem norm_span (s : SoftZ u) : knorm2 (span u) ≤ 6 * sob 2 u := by
  rw [← sob_zero (soft_span s), span]
  karith [sob_Zbar (soft_Zop s) 0, sob_Zop s 1]

structure Bounds (m F : K) : Prop where
  limited : F ≲ₖ 1
  lo : m^2+m ≤ F
  hi : F ≤ (3*m^2+1)/2

theorem moment_control (s : Regular u) (n : knorm2 u = 1)
    (i : IntK m) (l : m ≲ₖ 1) (a : knorm2 (bulk u - m • u) ≺ₖ 1) :
    ∃ F, Bounds m F ∧ ∀ θ, knorm2 (span (qRot θ u)) ^ 2 - F ≺ₖ 1 := by
  let v := isolate m u
  have t : SoftZ v := soft_isolate s.soft _
  have g : Single m v := single_isolate s.soft i
  have z : sob 2 (u-v) ≺ₖ 1 := by
    unfold v
    kgrow [isolate_bound s.soft i, sob_nonneg 2 (u-isolate m u), a, l]
  have j : 1 - knorm2 v ≺ₖ 1 := by
    have r := (norm_diff s.soft t).trans (norm_sob (soft_sub s.soft t) 2)
    rw [n] at r
    kgrow [r,z]
  have b : knorm2 v ≐ₖ 1 := by kgrow [j]
  have p : 0 < knorm2 v ^ 2 := by
    have : knorm2 v ≠ 0 := by kgrow [b]
    positivity
  obtain ⟨low,hi⟩ := fourth_bound t g
  have lim : knorm2 (span v) ≲ₖ 1 := by kgrow [hi,l,b]
  refine ⟨_, ⟨?_, (le_div_iff₀ p).mpr low, (div_le_iff₀ p).mpr hi⟩, fun θ => ?_⟩
  · kgrow [lim,b]
  have h : knorm2 (span (qRot θ u)) - knorm2 (span v) ≺ₖ 1 := by
    have r := norm_diff (soft_span (soft_qRot s.soft θ)) (soft_span (soft_qRot t θ))
    have e : span (qRot θ u) - span (qRot θ v) = span (qRot θ (u-v)) := by
      funext y
      rw [Pi.sub_apply, span_apply, span_apply, span_apply, qRot_sub_state, Pi.sub_apply, smul_sub]
    rw [e, single_span_rot t g] at r
    have b := r.trans (norm_span (soft_qRot (soft_sub s.soft t) θ))
    rw [sob_qRot (soft_sub s.soft t)] at b
    kgrow [b,z]
  have z : knorm2 (span (qRot θ u)) - knorm2 (span v) / knorm2 v ≺ₖ 1 := by
    rw [sub_div' (show knorm2 v ≠ 0 by kgrow [b])]
    rw [show ∀ x y z : K, x*z-y = (x-y)*z - y*(1-z) from fun x y z => by karith]
    kgrow [j,b,h,lim]
  rw [← div_pow, sq_sub_sq]
  kgrow [b,h,z,lim]

end Lyre

namespace PreludeQ

/-- Relative variance of the squeezed state in quadrature θ. -/
def ratio (θ) := K.cos θ ^ 2 * σ⁻¹ + K.sin θ ^ 2 * σ

theorem ellipse (θ) : ∃ c β, c^2 = ratio θ ∧
    K.cos θ * d⁻¹ = c * K.cos β ∧
    K.sin θ * d = c * K.sin β := by
  let a := K.cos θ * d⁻¹
  let b := K.sin θ * d
  let w := (a:KC) + KC.I * b
  have r : w.re = a := by simp [w]
  have i : w.im = b := by simp [w]
  obtain ⟨β,h⟩ := phase_exists w
  refine ⟨w.abs, β, ?_, ?_, ?_⟩
  · rw [KC.sq_abs, KC.normSq_apply, r, i]
    unfold a b
    rw [mul_pow, mul_pow, inv_pow, d_sq, ratio]
  · simpa [r] using congrArg KC.re h.symm
  · simpa [i] using congrArg KC.im h.symm

theorem ratio_lim (θ) : ratio θ ≲ₖ 1 := by
  unfold ratio
  kgrow [σ_lim, K.sin_sq_add_cos_sq θ]

variable [Stage]

theorem pipe_stretch (s : SoftZ u) (a b i) :
    sound tune (pipe a b i u) = pipe (a*d⁻¹) (b*d) i (sound tune u) := by
  rw [flat, flat, pipe, map_add, map_smul, map_smul, stretch_y, pipe, stretch_p s,
    mul_smul, mul_smul, smul_smul d, mul_inv_cancel₀ d_pos.ne', one_smul]

variable [ElemTheory]

theorem axis_stretch (s : SoftZ u) {θ β c}
    (e : K.cos θ * d⁻¹ = c * K.cos β) (f : K.sin θ * d = c * K.sin β) (i) :
    sound tune (Lyre.axis (chord θ) i u) = c^2 • Lyre.axis (chord β) i (sound tune u) := by
  have t := clear.soft s
  rw [chord_eq, chord_eq, Lyre.square s, pipe_stretch (soft_pipe s ..), pipe_stretch s,
    ← Lyre.square t, e, neg_mul, f, ← mul_neg]
  rw [← axis_smul]
  congr 1
  funext j
  fin_cases j <;> simp [Lyre.song] <;> karith

def swing (u) (θ) := Lyre.axis (chord θ) 0 u + Lyre.axis (chord θ) 1 u

omit [ElemTheory] in
theorem norm_swing (s : SoftZ u) (θ) :
    knorm2 (swing u θ) = knorm2 (span (qRot (-θ) u)) := by
  rw [swing, chord_rot s, chord_rot s, ← qRot_add_state, ← span_eq,
    knorm2_qRot (soft_span (soft_qRot s _))]

theorem fourth_transfer (s : SoftZ u) (θ) :
    ∃ β, knorm2 (span (qRot (-θ) u))^2 =
      ratio θ ^ 2 * knorm2 (span (qRot (-β) (sound tune u)))^2 := by
  obtain ⟨c,β,r,e,f⟩ := ellipse θ
  refine ⟨β,?_⟩
  rw [← norm_swing s, ← norm_swing (clear.soft s), swing, swing,
    ← clear.norm (soft_add (soft_axis s ..) (soft_axis s ..)), map_add,
    axis_stretch s e f, axis_stretch s e f, ← smul_add, knorm2_smulK, mul_pow, sq_abs, r]

/-- At the p-th squeezed shell, a strict quartic moment bound for p>1.
The same moment factor works for every quadrature, as a consequence of
the number-shell invariance. -/
theorem fourth {m} (s : Regular u) (n : knorm2 u = 1)
    (i : IntK m) (l : m ≲ₖ 1)
    (a : knorm2 (sing tune u - (m*gamma tune) • u) ≺ₖ 1) :
    ∃ F, Bounds m F ∧ ∀ θ,
      knorm2 (span (qRot (-θ) u))^2 - ratio θ ^ 2 * F ≺ₖ 1 := by
  rw [← clear.norm (soft_sub (soft_sing s.soft _) (soft_real _ s.soft)), map_sub,
    map_smul, sing_bulk s.soft, mul_comm m, mul_smul, ← smul_sub, knorm2_smulK] at a
  have n' : knorm2 (sound tune u) = 1 := (clear.norm s.soft).trans n
  obtain ⟨F,r,e⟩ := moment_control (soft_sound s) n' i l (by kgrow [a, gamma_lim])
  refine ⟨F,r,fun θ => ?_⟩
  obtain ⟨β,b⟩ := fourth_transfer s.soft θ
  rw [b, ← mul_sub]
  kgrow [ratio_lim θ, e (-β)]

theorem fourth_first (θ) :
    knorm2 (span (qRot (-θ) squeezed))^2 - ratio θ ^ 2 * 2 ≺ₖ 1 := by
  obtain ⟨F,r,e⟩ := fourth squeezed_regular norm IntK.one (by kgrow [])
    (by rw [← Q_eq squeezed_regular.soft, eigen, one_mul, sub_self, knorm2_zero]; kgrow [])
  rw [← show F = 2 by karith [r.lo,r.hi]]
  exact e θ

theorem second (θ i j) :
    kip2 (yOp i (qRot (-θ) squeezed)) (yOp j (qRot (-θ) squeezed)) =
      if i=j then (ratio θ / 2) • (1:KC) else 0 := by
  let w : KC := ↑(K.cos θ) - K.sin θ • σ • KC.I
  have g : w.normSq * variance = ratio θ / 2 := by
    simp [KC.normSq_apply, w, KC.smul_re, KC.smul_im, ratio, variance]
    field_simp [σ_pos.ne']
  have s := squeezed_regular.soft
  have t := soft_qRot s (-θ)
  have e (i) : qRot θ (yOp i (qRot (-θ) squeezed)) = w • yOp i squeezed := by
    rw [qRot_yOp _ s, p_formula]
    funext y
    simp [w, KC.smul_def]
    karith
  rw [← kip2_qRot (soft_yOp _ t) (soft_yOp _ t) θ, e, e, kip2_smul_left, kip2_smul_right, y_kip]
  split
  · rw [← mul_assoc, mul_comm (conj _), KC.mul_conj, KC.smul_def, ← mul_assoc,
      ← KC.ofK_mul, g, KC.smul_def]
  · rw [mul_zero, mul_zero]

end PreludeQ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
