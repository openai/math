module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Pointwise symbol and polarization algebra

References: Rf2; [ADS], "The characteristic and its current"; [CV],
"A potential for the rescaled curvature".

We describe the kinetic symbol for the Lorentz-valued one-form a,
and the lifts associated with its null polarizations. For statistical
evolution we also describe a gauged, damped symbol, its splitting,
and several identities important to wave transport and interaction.

All pointwise identities on real vector spaces; no complexification
required here (extension to complex multi-linear expressions can be
used later).

Contracts:

* `LiftAPI`: screen TT projector; lift polarizations to solutions of
  the leading equations; mean-square current; matched frequencies identity.
* `KineticAPI`: kernel, image, inversion of kinetic symbol.
* `FeedbackAPI`: feedback for the kinetic block, yielding
  spectral splitting into two wave modes (where left TT reads are
  available) and the complement.
* `InteractionAPI`: angular order and WKB transport in TT projection.

A gauge-independent way to define the kinetic symbol is
`k ∧ kinetic e a`. This equals `hWedge e (k∧a)`. Sign/weight
convention for the wave lifts (`waveA` for a, `waveU` for U):

* k is the actual covector, so the Fourier derivative symbol is ik.
* Use amplitudes i `waveA` and `waveU`. Then both the kinetic
  symbol and the principal F equation hold.
* In physical gauge the coframe part of `waveU` is half the TT
  variation plus longitudinal. Thus the amplitude parameter is
  normalized as metric TT amplitude.
* Accordingly, the current takes a factor 1/4, not yet counting
  any multiplicity from summing over TT dimensions or over signs.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

open scoped Extensions.Matrix VRing

sb_fix_matrix

/-! ## Symbol and wave lift -/

def kin (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :=
  hWedge (colegs m) (wedgeK k a)

def quad (m : Mat 4 4) (k : V 4) :=
  mdot (pull₁ m⁻¹ k) (pull₁ m⁻¹ k)

def raiseSlot (k : V 4) := join (-k 0) (tail k)

def dualVec (m : Mat 4 4) (k : V 4) :=
  push m⁻¹ (raiseSlot (pull₁ m⁻¹ k))

def freq (m : Mat 4 4) (t : ℝ) (n : V 3) :=
  pull₁ m (t • join 1 n)

def rayInt (t : ℝ) (n : V 3) :=
  t • join (-1) n

def ray (m : Mat 4 4) (t : ℝ) (n : V 3) :=
  push m⁻¹ (rayInt t n)

/-- Polarization parameters. Both slots are spatial in the internal frame. -/
abbrev Pol := Sp3 (V 3)

def dotPol (v w : Pol) := sum3 fun i => dot (v i) (w i)

def tracePol (v : Pol) := sum3 fun i => v i i

def polUnit (ij : Fin 3 × Fin 3) : Pol :=
  fun i j => if (i,j) == ij then 1 else 0

structure IsTT (n : V 3) (v : Pol) : Prop where
  transverse : contract3 n v = 0
  symm (i j : Fin 3) : v i j = v j i
  trace : tracePol v = 0

def screen (n w : V 3) := w - dot n w • n

/-- Orthogonal projector onto TT for n unit.
Half the difference of:
(1) screen projection in both slots;
(2) n× in both slots. -/
def tt (n : V 3) (v : Pol) : Pol :=
  let v₁ := v - long3 n (contract3 n v)
  fun i => (2:ℝ)⁻¹ • (screen n (v₁ i) - cross n (cross3 n v i))

/-- Embed v/2 (projected) as V-valued one-form. -/
def polForm (m : Mat 4 4) (n : V 3) (v : Pol) : Frm (V 4) :=
  pull₁ m (join 0 fun i => (2:ℝ)⁻¹ • join 0 (tt n v i))

def polPair (m : Mat 4 4) (n : V 3) (v : Pol) : Frm HP :=
  fun i =>
    let x := polForm m n v i
    (x, join 0 (-cross n (tail x)))

/-- Lift to a (real convention; use i times this at phase). -/
def waveA (m : Mat 4 4) (t : ℝ) (n : V 3) (v : Pol) : Frm LorAlg :=
  fun i => skew (polForm m n v i) (rayInt t n)

/-- Lift to U, with prescribed longitudinal vector l. -/
def waveU (m : Mat 4 4) (I : Tcr) (t : ℝ) (n : V 3) (v : Pol) (l : V 4) : Frm TAlg :=
  (fun i => couple I (0, polPair m n v i)) +
    long4 (E := TAlg) (freq m t n) (0,l,0,0)

/-- Coframe component of the lift. -/
def waveE (m : Mat 4 4) (Ω t : ℝ) (n : V 3) (v : Pol) (l : V 4) :=
  Ω • polForm m n v + long4 (freq m t n) l

/-- `waveA` in spatial slots, in internal frame, with t=1 -/
def inject (n : V 3) (v : Pol) : MaxA :=
  (2:ℝ)⁻¹ • fun i => ((tt n v i, cross n (tt n v i)) : LorAlg)

/-! ### Some elementary identities -/

lemma kin_eq (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    kin m k a = w12 (· • ·) k (kinetic (colegs m) a) := by vring

lemma kin_low (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    lowSlot (colegs m) (kin m k a) = 0 :=
  lowSlot_hWedge _ _

lemma kin_div (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    contract4 k (kin m k a) = 0 := by
  rw [kin_eq]
  generalize kinetic _ _ = ℓ
  vring

lemma kin_long (m : Mat 4 4) (k : V 4) (b : LorAlg) :
    kin m k (long4 k b) = 0 := by
  rw [kin, show wedgeK k (long4 k b) = 0 by vring]
  vring

lemma int_freq {m : Mat 4 4} (hm : m.det ≠ 0) (t : ℝ) (n : V 3) :
    pull₁ m⁻¹ (freq m t n) = t • join 1 n := by
  rw [freq, ← pull₁_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
    pull₁_one]

lemma raise_freq {m : Mat 4 4} (hm : m.det ≠ 0) (t : ℝ) (n : V 3) :
    raiseSlot (pull₁ m⁻¹ (freq m t n)) = rayInt t n := by
  rw [int_freq hm]; vring

lemma dualVec_freq {m : Mat 4 4} (hm : m.det ≠ 0) (t : ℝ) (n : V 3) :
    dualVec m (freq m t n) = ray m t n := by
  rw [dualVec, raise_freq hm]; rfl

lemma quad_freq {m : Mat 4 4} (hm : m.det ≠ 0) (t : ℝ) {n : V 3} (hn : dot n n = 1) :
    quad m (freq m t n) = 0 := by
  rw [quad, int_freq hm, show mdot (t • join 1 n) _ = (t*t)*(dot n n-1) by vring,
    hn, sub_self, mul_zero]

lemma freq_scale (m : Mat 4 4) (c t : ℝ) (n : V 3) :
    freq m (c*t) n = c • freq m t n := by vring

lemma tt_neg (n : V 3) (v : Pol) : tt (-n) v = tt n v := by vring

lemma waveA_scale (m : Mat 4 4) (c t : ℝ) (n : V 3) (v : Pol) :
    waveA m (c*t) n v = c • waveA m t n v := by
  unfold waveA; generalize polForm m n v = f; vring

lemma waveU_scale (m : Mat 4 4) (I : Tcr) (c t : ℝ) (n : V 3) (v : Pol) (l : V 4) :
    waveU m I (c*t) n v l = waveU m I t n v (c • l) := by
  rw [waveU, waveU, freq_scale]
  congr 1
  generalize freq m t n = f; vring

lemma legs_waveU (m : Mat 4 4) (I : Tcr) (t : ℝ) (n : V 3) (v : Pol) (l : V 4) :
    legs (waveU m I t n v l) = waveE m I.Ω t n v l := by
  unfold waveU waveE polPair
  generalize polForm m n v = f, freq m t n = k
  vring

lemma waveU_physical (m : Mat 4 4) (t : ℝ) (n : V 3) (v : Pol) (l : V 4) :
    waveU m (1,0,0) t n v l = fun i => (0,waveE m 1 t n v l i,0,0) := by
  unfold waveU waveE polPair
  generalize polForm m n v = f, freq m t n = k
  vring

lemma dotPol_flip (v w : Pol) : dotPol v w = dotPol w v := by vring

lemma dotPol_eq (v w : Pol) :
    dotPol v w = ∑ ij : Fin 3 × Fin 3, v ij.1 ij.2 * w ij.1 ij.2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ]
  vring

lemma dotPol_unit (ij : Fin 3 × Fin 3) (v : Pol) :
    dotPol (polUnit ij) v = v ij.1 ij.2 := by
  rw [dotPol_eq]
  simp [polUnit, ite_mul]

/-! ### Lift identities -/

class LiftAPI : Prop where
  isTT_tt {n : V 3} (hn : dot n n = 1) (v : Pol) :
    IsTT n (tt n v)

  tt_fixed {n : V 3} (hn : dot n n = 1) {v : Pol} (hv : IsTT n v) :
    tt n v = v

  tt_idem {n : V 3} (hn : dot n n = 1) (v : Pol) :
    tt n (tt n v) = tt n v

  dotPol_tt (n : V 3) (v w : Pol) :
    dotPol (tt n v) w = dotPol v (tt n w)

  trace_tt {n : V 3} (hn : dot n n = 1) :
    ∑ ij, dotPol (tt n (polUnit ij)) (tt n (polUnit ij)) = 2

  /-- Projection built into the lifts -/
  waveA_tt (m : Mat 4 4) (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    waveA m t n (tt n v) = waveA m t n v

  waveU_tt (m : Mat 4 4) (I : Tcr) (t : ℝ) {n : V 3} (hn : dot n n = 1)
      (v : Pol) (l : V 4) :
    waveU m I t n (tt n v) l = waveU m I t n v l

  in_frame {m : Mat 4 4} (hm : m.det ≠ 0) (t : ℝ) (n : V 3) (v : Pol) :
    pull₁ m⁻¹ (waveA m t n v) = join 0 (t • inject n v)

  /-- In this polarization kinetic 2-form is frequency-exact -/
  kinetic_wave (m : Mat 4 4) (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    kinetic (colegs m) (waveA m t n v) = -wedgeK (freq m t n) (polPair m n v)

  /-- H equation on the wave -/
  kin_wave (m : Mat 4 4) (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    kin m (freq m t n) (waveA m t n v) = 0

  /-- F equation on the wave -/
  waveU_lift (m : Mat 4 4) (I : Tcr) (t : ℝ) {n : V 3} (hn : dot n n = 1)
      (v : Pol) (l : V 4) :
    wedgeK (freq m t n) (waveU m I t n v l) +
      map₂ (couple I) (pair₂ 0 (kinetic (colegs m) (waveA m t n v))) = 0

  /-- In particular torsion equation -/
  waveE_lift (m : Mat 4 4) (Ω t : ℝ) {n : V 3} (hn : dot n n = 1)
      (v : Pol) (l : V 4) :
    wedgeK (freq m t n) (waveE m Ω t n v l) +
      Ω • w11 LorAlg.act (waveA m t n v) (colegs m) = 0

  /-- Current on real waves (matched pair convention) -/
  current_wave {m : Mat 4 4} (hm : m.det ≠ 0) (t : ℝ) {n : V 3} (hn : dot n n = 1)
      (v : Pol) :
    waveCurrent (colegs m) (waveA m t n v) =
      (dotPol (tt n v) (tt n v) / 4) •
        (m.det • long4 (ray m t n) (rayInt t n))

  /-- Commuting polarizations -/
  br_wave (m : Mat 4 4) (t r : ℝ) {n : V 3} (hn : dot n n = 1)
      (v w : Pol) (i j : Fin 4) :
    (waveA m t n v i).br (waveA m r n w j) = 0

  /-- Mean interaction in H -/
  mean_wave (m : Mat 4 4) (Ω t : ℝ) {n : V 3} (hn : dot n n = 1)
      (v : Pol) (l : V 4) :
    let a := waveA m t n v
    hWedge (waveE m Ω t n v l) (-wedgeK (freq m t n) a)
        + Ω • hWedge (colegs m) (lSquare a) =
      -hTarget Ω (waveCurrent (colegs m) a)

  /- Regularity -/

  linear_kin (m : Mat 4 4) (k : V 4) :
    IsLinearMap ℝ (kin m k)

  linear_tt (n : V 3) :
    IsLinearMap ℝ (tt n)

  linear_waveA (m : Mat 4 4) (t : ℝ) (n : V 3) :
    IsLinearMap ℝ (waveA m t n)

  linear_waveU (m : Mat 4 4) (I : Tcr) (t : ℝ) (n : V 3) :
    IsLinearMap ℝ (fun x : Pol × V 4 => waveU m I t n x.1 x.2)

  cd_kin (m : ℕ∞ω) :
    ContDiff ℝ m (fun x : Mat 4 4 × V 4 × Frm LorAlg => kin x.1 x.2.1 x.2.2)

  cd_tt (m : ℕ∞ω) :
    ContDiff ℝ m (fun x : V 3 × Pol => tt x.1 x.2)

  cd_waveA (m : ℕ∞ω) :
    ContDiff ℝ m (fun x : Mat 4 4 × ℝ × V 3 × Pol =>
      waveA x.1 x.2.1 x.2.2.1 x.2.2.2)

  cd_waveU (m : ℕ∞ω) :
    ContDiff ℝ m (fun x : Mat 4 4 × Tcr × ℝ × V 3 × Pol × V 4 =>
      waveU x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

/-! ## Inverting the kinetic symbol

Away from the null cone, an inverse on the range is given by
dividing the following numerator `pole` by k². Its formula is
interior product into an ASD lift of the Maxwell extraction.
-/

/-- Interior product with (w,Sw) in mixed/spatial components -/
def poleContract (v : V 4) (w : MaxA) : Frm LorAlg :=
  join (-contract3 (tail v) w) (v 0 • w - rotA (tail v) w)

def pole (m : Mat 4 4) (k : V 4) (h : Tri HP) :=
  pull₁ m (poleContract (raiseSlot (pull₁ m⁻¹ k)) (readAt m h))

/-! We also give an inverse on the cone, with the two TT slots there
forming cokernel. Underlying this is a useful structure of the
symbol in the flat coframe at (1,n). Spatial a splits orthogonally
into:

* longitudinal n,
* two TT slots at ±n, injected by `inject`,
* the component determined by the spatial constraint.

The constraint is just a reading of trace and skew on the boost
and rotation matrices in n×a. `sectionC` is a right inverse. -/

def select (n : V 3) (a : MaxA) : Pol :=
  tt n fun i => (a i).1 - cross n (a i).2

def obstruction (m : Mat 4 4) (n : V 3) (h : Tri HP) :=
  select n (readAt m h)

def traceSkewLift (n : V 3) (τ : ℝ) (v : V 3) : Pol :=
  fun i =>
    let y := screen n (fun j => if i == j then 1 else 0)
    (τ * (2:ℝ)⁻¹) • y + cross y (v - (2:ℝ)⁻¹ • dot n v • n)

def sectionC (n : V 3) (p : HP) : MaxA :=
  let z : MaxA := fun i => (traceSkewLift n (p.1 0) (tail p.2) i,
                             traceSkewLift n (-p.2 0) (tail p.1) i)
  Neg.neg (cross3 n z)

def nullSolveFlat (n : V 3) (h : Tri HP) : Frm LorAlg :=
  let b := sectionC n (h 0)
  let r := readH h - maxSymb (join 1 n) (join 0 b)
  join (-contract3 n r) (b + (2:ℝ)⁻¹ • inject (-n) (select (-n) r))

def nullSolve (m : Mat 4 4) (t : ℝ) (n : V 3) (h : Tri HP) :=
  t⁻¹ • pull₁ m (nullSolveFlat n (pull₃ m⁻¹ h))

/-- Obstruction representatives -/
def obstructLift (m : Mat 4 4) (n : V 3) (v : Pol) :=
  pull₃ m (hBuild (inject n v) 0)

/-- Read polarizations of a kernel element at `freq m t n`. -/
def readWave (m : Mat 4 4) (t : ℝ) (n : V 3) (a : Frm LorAlg) :=
  t⁻¹ • select n (tail (pull₁ m⁻¹ a))

class KineticAPI : Prop where
  pole_kin {m : Mat 4 4} (hm : m.det ≠ 0) (k : V 4) (a : Frm LorAlg) :
    pole m k (kin m k a) =
      quad m k • a - long4 k (contract4 (dualVec m k) a)

  kin_pole {m : Mat 4 4} (hm : m.det ≠ 0)
      {k : V 4} {h : Tri HP} (hl : lowSlot (colegs m) h = 0) (hd : contract4 k h = 0) :
    kin m k (pole m k h) = quad m k • h

  exists_freq {m : Mat 4 4} (hm : m.det ≠ 0) {k : V 4} (hk : k ≠ 0) (hq : quad m k = 0) :
    ∃ t n, t ≠ 0 ∧ dot n n = 1 ∧ k = freq m t n

  obstruction_kin {m : Mat 4 4} (hm : m.det ≠ 0)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (a : Frm LorAlg) :
    obstruction m n (kin m (freq m t n) a) = 0

  tt_obstruction (m : Mat 4 4) {n : V 3} (hn : dot n n = 1) (h : Tri HP) :
    tt n (obstruction m n h) = obstruction m n h

  obstruction_lift {m : Mat 4 4} (hm : m.det ≠ 0)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    let h := obstructLift m n v
    lowSlot (colegs m) h = 0 ∧
      contract4 (freq m t n) h = 0 ∧ obstruction m n h = tt n v

  /-- Thus in particular gives right inverse when obstruction vanishes. -/
  kin_nullSolve {m : Mat 4 4} (hm : m.det ≠ 0)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1)
      {h : Tri HP} (hl : lowSlot (colegs m) h = 0)
      (hd : contract4 (freq m t n) h = 0) :
    kin m (freq m t n) (nullSolve m t n h) = h - obstructLift m n (obstruction m n h)

  /-- Transverse crossing -/
  obstruction_wave {m : Mat 4 4} (hm : m.det ≠ 0)
      (k : V 4) (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    obstruction m n (kin m k (waveA m t n v)) =
      (-(contract4 k (ray m t n))) • tt n v

  tt_readWave (m : Mat 4 4) (t : ℝ) {n : V 3} (hn : dot n n = 1) (a : Frm LorAlg) :
    tt n (readWave m t n a) = readWave m t n a

  readWave_wave {m : Mat 4 4} (hm : m.det ≠ 0)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    readWave m t n (waveA m t n v) = tt n v

  readWave_long {m : Mat 4 4} (hm : m.det ≠ 0)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (b : LorAlg) :
    readWave m t n (long4 (freq m t n) b) = 0

  null_kernel {m : Mat 4 4} (hm : m.det ≠ 0)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1)
      {a : Frm LorAlg} (ha : kin m (freq m t n) a = 0) :
    a = waveA m t n (readWave m t n a) +
      long4 (freq m t n) (t⁻¹ • pull₁ m⁻¹ a 0)

  finrank_kernel {m : Mat 4 4} (hm : m.det ≠ 0)
      {k h : V 4} (hkh : contract4 k h = 1)
      (S : Submodule ℝ (Frm LorAlg))
      (hS : ∀ a, a ∈ S ↔ kin m k a = 0 ∧ contract4 h a = 0) :
    Module.finrank ℝ S = if quad m k = 0 then 2 else 0

  current_long {m : Mat 4 4} {k : V 4} {a : Frm LorAlg} (ha : kin m k a = 0)
      (b : LorAlg) :
    waveCurrent (colegs m) (a + long4 k b) = waveCurrent (colegs m) a

  /-- Current bracket tests cokernel: it annihilates the image... -/
  pair_kin {m : Mat 4 4} {k : V 4} {a : Frm LorAlg} (ha : kin m k a = 0)
      (c : Frm LorAlg) :
    w13 pairCurrent a (kin m k c) = 0

  /-- ... and its internal-time slot detects the TT obstruction. -/
  pair_wave {m : Mat 4 4} (hm : m.det ≠ 0)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) (h : Tri HP) :
    w13 pairCurrent (waveA m t n v) h 0 = -(m.det * t / 2) * dotPol v (obstruction m n h)

  linear_pole (m : Mat 4 4) (k : V 4) : IsLinearMap ℝ (pole m k)
  linear_obstruction (m : Mat 4 4) (n : V 3) : IsLinearMap ℝ (obstruction m n)
  linear_obstructLift (m : Mat 4 4) (n : V 3) : IsLinearMap ℝ (obstructLift m n)
  linear_readWave (m : Mat 4 4) (t : ℝ) (n : V 3) : IsLinearMap ℝ (readWave m t n)
  linear_nullSolve (m : Mat 4 4) (t : ℝ) (n : V 3) : IsLinearMap ℝ (nullSolve m t n)

  cd_pole (j : ℕ∞ω) (x : Mat 4 4 × V 4 × Tri HP) (hx : x.1.det ≠ 0) :
    ContDiffAt ℝ j (fun y => pole y.1 y.2.1 y.2.2) x

  cd_obstruction (j : ℕ∞ω) (x : Mat 4 4 × V 3 × Tri HP) (hx : x.1.det ≠ 0) :
    ContDiffAt ℝ j (fun y => obstruction y.1 y.2.1 y.2.2) x

  cd_obstructLift (j : ℕ∞ω) :
    ContDiff ℝ j (fun y : Mat 4 4 × V 3 × Pol => obstructLift y.1 y.2.1 y.2.2)

  cd_readWave (j : ℕ∞ω) (x : Mat 4 4 × ℝ × V 3 × Frm LorAlg)
      (hx : x.1.det ≠ 0) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ j (fun y => readWave y.1 y.2.1 y.2.2.1 y.2.2.2) x

  cd_nullSolve (j : ℕ∞ω) (x : Mat 4 4 × ℝ × V 3 × Tri HP)
      (hx : x.1.det ≠ 0) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ j (fun y => nullSolve y.1 y.2.1 y.2.2.1 y.2.2.2) x

/-! ## Evolution in adapted frame

We now describe the feedback for the kinetic block, with the
coframe adapted to the slicing. Parameters m, t, n as above (t can
have either sign). The spatial frequency η is the spatial part of
`freq m t n`, which stays unchanged under negating both t and n.
This yields the two null branches (+) and (−) with same η.

The evolution equation for a corresponds to

```
EA H = Afb s (H 0)
```

with temporal slot determined by `Tfb`. Here s stands for the
temporal frequency we want for the damped cluster, such as i
times the spatial modulus (so i s strictly negative).
We present this algebraically: the feedback symbols are **affine**
in arbitrary real s, so identities can also be used with complex s
by comparing coefficients.
-/

structure Adapt (m : Mat 4 4) : Prop extends TimeFrame m where
  hor : tail (m 0) = 0

def EA (m : Mat 4 4) (h : Tri HP) :=
  timeSolve m (readAt m h)

def left (m : Mat 4 4) (t : ℝ) (n : V 3) (x : MaxA) :=
  readWave m t n (join 0 x)

def proj (m : Mat 4 4) (t : ℝ) (n : V 3) (x : MaxA) :=
  tail (waveA m t n (left m t n x))

/-- Component reading longitudinal part (in units η) -/
def longCoeff (m : Mat 4 4) (t : ℝ) (n : V 3) (x : MaxA) :=
  t⁻¹ • contract3 n (tail (pull₁ m⁻¹ (join 0 x)))

/-- Temporal feedback: sends η to s; on transverse input
arranges frame-time component zero. -/
def Tfb (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :=
  let v := tail (pull₁ m⁻¹ (join 0 x))
  let f := pull₁ m (t • join 0 n)
  pull₁ m (join 0 v) 0 + (s - f 0) • longCoeff m t n x

/-- KA: spatial constraint symbol at spatial frequency η -/
def KA (m : Mat 4 4) (η : V 3) (x : MaxA) :=
  kin m (join 0 η) (join 0 x) 0

/-- Right inverse of constraint symbol on constraint component;
time included, set to zero in frame. -/
def Cfb (m : Mat 4 4) (t : ℝ) (n : V 3) (p : HP) :=
  pull₁ m (join 0 (sectionC n ((m.det * m⁻¹ 0 0 * t)⁻¹ • p)))

/-- Addition to damp constraint component at the same rate -/
def Afb (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :=
  EA m (kin m (join s (tail (pull₁ m (t • join 0 n)))) (Cfb m t n p))

lemma charge_kin (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    kin m k a 0 = KA m (tail k) (tail a) := by vring

/-- Principal spatial symbol of RHS of solved evolution, without i -/
def spatialGen (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :=
  let η := tail (freq m t n)
  Afb m t n s (KA m η x) -
    EA m (kin m (join 0 η) (join (Tfb m t n s x) x))

/-- Build allowed h from EA output and charge, as in MaxwellAPI. -/
def EAinv (m : Mat 4 4) (x : MaxA) (p : HP) :=
  buildAt m (antiAt m (x,0)) p

/-! Basic identities, not requiring adapted frame. -/

section
variable [MaxwellAPI] {m : Mat 4 4} (hm : TimeFrame m)
include hm
open MaxwellAPI

lemma EA_hWedge (x : MaxA) : EA m (hWedge (colegs m) (x,0)) = x := by
  rw [EA, readAt_hWedge hm.det, timeSolve_antiAt hm]

lemma EA_kin (k : V 4) (a : Frm LorAlg) :
    EA m (kin m k a) = k 0 • tail a + EA m (kin m (join 0 (tail k)) a) := by
  let z := k 0 • tail a
  have h : kin m k a = hWedge (colegs m) (z,0) + kin m (join 0 (tail k)) a := by vring
  have hadd (x y) : EA m (x+y) = EA m x + EA m y := by
    rw [EA, (linear_readAt m).map_add, (linear_timeSolve m).map_add]; rfl
  rw [h, hadd, EA_hWedge hm]

lemma EAinv_charge (x : MaxA) (p : HP) : EAinv m x p 0 = p :=
  buildAt_charge hm _ _

lemma EAinv_low (x : MaxA) (p : HP) : lowSlot (colegs m) (EAinv m x p) = 0 :=
  lowSlot_build hm _ _

lemma EA_right (x : MaxA) (p : HP) : EA m (EAinv m x p) = x := by
  rw [EAinv, EA, readAt_build hm, timeSolve_antiAt hm]

lemma EA_left {h : Tri HP} (hh : lowSlot (colegs m) h = 0) :
    EAinv m (EA m h) (h 0) = h := by
  rw [EAinv, EA, hm.antiAt_timeSolve, build_readAt hm hh]

end

class FeedbackAPI : Prop where
  /- Adapted coframe -/

  tail_inv {m : Mat 4 4} (hm : Adapt m) : tail (m⁻¹ 0) = 0

  ray_time {m : Mat 4 4} (hm : Adapt m) (t : ℝ) (n : V 3) :
    ray m t n 0 = -(m⁻¹ 0 0 * t)

  tail_freq_neg {m : Mat 4 4} (hm : Adapt m) (t : ℝ) (n : V 3) :
    tail (freq m (-t) (-n)) = tail (freq m t n)

  /- TT projectors -/

  tt_left (m : Mat 4 4) (t : ℝ) {n : V 3} (hn : dot n n = 1) (x : MaxA) :
    tt n (left m t n x) = left m t n x

  left_wave {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    left m t n (tail (waveA m t n v)) = tt n v

  left_other {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    left m t n (tail (waveA m (-t) (-n) v)) = 0

  left_long {m : Mat 4 4} (hm : Adapt m)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (b : LorAlg) :
    left m t n (long3 (tail (freq m t n)) b) = 0

  left_kin {m : Mat 4 4} (hm : Adapt m)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (a : Frm LorAlg) :
    left m t n (EA m (kin m (freq m t n) a)) = 0

  /- Feedback identities -/

  Tfb_long {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (s : ℝ) (b : LorAlg) :
    Tfb m t n s (long3 (tail (freq m t n)) b) = s • b

  Tfb_wave {m : Mat 4 4} (hm : Adapt m)
      (t : ℝ) {n : V 3} (hn : dot n n = 1) (s : ℝ) (v : Pol) :
    Tfb m t n s (tail (waveA m t n v)) = waveA m t n v 0

  KA_Cfb {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (p : HP) :
    KA m (tail (freq m t n)) (tail (Cfb m t n p)) = p

  left_Afb {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (s : ℝ) (p : HP) :
    left m t n (Afb m t n s p) = 0

  /-- Spectral splitting -/
  spatialGen_eq {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (s : ℝ) (x : MaxA) :
    spatialGen m t n s x =
      freq m t n 0 • proj m t n x + freq m (-t) (-n) 0 • proj m (-t) (-n) x +
      s • (x - proj m t n x - proj m (-t) (-n) x)

  /-- Subsidiary evolution on charges has damped scalar symbol -/
  subsidiary {m : Mat 4 4} (hm : Adapt m)
      {t : ℝ} (ht : t ≠ 0) {n : V 3} (hn : dot n n = 1) (s : ℝ) (p : HP) :
    -contract3 (tail (freq m t n)) (tail (EAinv m (Afb m t n s p) p)) = s • p

  /- Homogeneity and parameter dependence -/

  left_scale (m : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (n : V 3) (x : MaxA) :
    left m (c*t) n x = c⁻¹ • left m t n x

  Tfb_affine (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m t n s x = Tfb m t n 0 x + s • (Tfb m t n 1 x - Tfb m t n 0 x)

  Tfb_scale (m : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m (c*t) n (c*s) x = Tfb m t n s x

  Tfb_flip (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m (-t) (-n) s x = Tfb m t n s x

  Afb_affine (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m t n s p = Afb m t n 0 p + s • (Afb m t n 1 p - Afb m t n 0 p)

  Afb_scale (m : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m (c*t) n (c*s) p = Afb m t n s p

  Afb_flip (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m (-t) (-n) s p = Afb m t n s p

  /- Regularity -/

  linear_EA (m : Mat 4 4) : IsLinearMap ℝ (EA m)
  linear_EAinv (m : Mat 4 4) : IsLinearMap ℝ (fun x : MaxA × HP => EAinv m x.1 x.2)
  linear_KA (m : Mat 4 4) (η : V 3) : IsLinearMap ℝ (KA m η)
  linear_left (m : Mat 4 4) (t : ℝ) (n : V 3) : IsLinearMap ℝ (left m t n)
  linear_Tfb (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) : IsLinearMap ℝ (Tfb m t n s)
  linear_Afb (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) : IsLinearMap ℝ (Afb m t n s)
  linear_Cfb (m : Mat 4 4) (t : ℝ) (n : V 3) : IsLinearMap ℝ (Cfb m t n)

  cd_EA (j : ℕ∞ω) (x : Mat 4 4 × Tri HP) (hx : TimeFrame x.1) :
    ContDiffAt ℝ j (fun y => EA y.1 y.2) x

  cd_EAinv (j : ℕ∞ω) (x : Mat 4 4 × MaxA × HP) (hx : TimeFrame x.1) :
    ContDiffAt ℝ j (fun y => EAinv y.1 y.2.1 y.2.2) x

  cd_KA (j : ℕ∞ω) :
    ContDiff ℝ j (fun y : Mat 4 4 × V 3 × MaxA => KA y.1 y.2.1 y.2.2)

  cd_left (j : ℕ∞ω) (x : Mat 4 4 × ℝ × V 3 × MaxA)
      (hx : x.1.det ≠ 0) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ j (fun y => left y.1 y.2.1 y.2.2.1 y.2.2.2) x

  cd_Tfb (j : ℕ∞ω) (x : Mat 4 4 × ℝ × V 3 × ℝ × MaxA)
      (hx : x.1.det ≠ 0) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ j (fun y => Tfb y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) x

  cd_Afb (j : ℕ∞ω) (x : Mat 4 4 × ℝ × V 3 × ℝ × HP)
      (hx : TimeFrame x.1) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ j (fun y => Afb y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) x

  cd_Cfb (j : ℕ∞ω) (x : Mat 4 4 × ℝ × V 3 × HP)
      (hx : TimeFrame x.1) (ht : x.2.1 ≠ 0) :
    ContDiffAt ℝ j (fun y => Cfb y.1 y.2.1 y.2.2.1 y.2.2.2) x

/-! ## Transport and angular order -/

/-- Parameters for testing angular order: t,n,v,l -/
abbrev Angle := ℝ × V 3 × Pol × V 4

/-- TT-projected coframe interaction -/
def coframeTerm (m : Mat 4 4) (Ω t : ℝ) (n : V 3) (u v : Angle) :=
  let f := waveE m Ω u.1 u.2.1 u.2.2.1 u.2.2.2
  let k := freq m v.1 v.2.1
  let a := waveA m v.1 v.2.1 v.2.2.1
  left m t n (EA m (hWedge f (wedgeK k a)))

/-- TT-projected bracket interaction -/
def bracketTerm (m : Mat 4 4) (t : ℝ) (n : V 3) (u v : Angle) :=
  let a := waveA m u.1 u.2.1 u.2.2.1
  let b := waveA m v.1 v.2.1 v.2.2.1
  left m t n (EA m (hWedge (colegs m) (w11 LorAlg.br a b)))

class InteractionAPI : Prop where
  /-- Angular vanishing through first order. The test can vary as well. -/
  angular {m : Mat 4 4} (hm : Adapt m) (Ω : ℝ)
      {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {t : X → ℝ} {n : X → V 3} {u v : X → Angle} {z : X}
      (dt : DifferentiableAt ℝ t z) (dn : DifferentiableAt ℝ n z)
      (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z)
      (ht : t z ≠ 0)
      (hn : ∀ᶠ x in 𝓝 z, dot (n x) (n x) = 1)
      (hu : ∀ᶠ x in 𝓝 z, dot (u x).2.1 (u x).2.1 = 1)
      (hv : ∀ᶠ x in 𝓝 z, dot (v x).2.1 (v x).2.1 = 1)
      (hun : (u z).2.1 = n z)
      (hvn : (v z).2.1 = n z) :
    let f := fun x => coframeTerm m Ω (t x) (n x) (u x) (v x)
    let b := fun x => bracketTerm m (t x) (n x) (u x) (v x)
    (f z = 0 ∧ HasFDerivAt f (0 : X →L[ℝ] Pol) z) ∧
    (b z = 0 ∧ HasFDerivAt b (0 : X →L[ℝ] Pol) z)

  /-- Project a fixed v, TT at z, onto nearby TT polarizations
  to make a wave profile a. We test the kinetic derivative at z,
  projecting by left TT and pairing against v itself.

  With eikonal law to first order (nonzero null frequency nearby,
  closed at z), and coframe connection torsion-free at z, this
  tests to half covariant divergence of the ray vector divided by
  its time component, times squared size. -/
  transport {m : V 4 → Mat 4 4} {t : V 4 → ℝ} {n : V 4 → V 3} {z : V 4}
      (dm : DifferentiableAt ℝ m z) (dt : DifferentiableAt ℝ t z)
      (dn : DifferentiableAt ℝ n z)
      (hm : Adapt (m z)) (ht : t z ≠ 0)
      (hn : ∀ᶠ x in 𝓝 z, dot (n x) (n x) = 1)
      (hk : d₁ (parts (fun x => freq (m x) (t x) (n x)) z) = 0)
      {γ : Frm LorAlg}
      (htor : d₁ (parts (fun x => colegs (m x)) z) +
                  w11 LorAlg.act γ (colegs (m z)) = 0)
      {v : Pol} (hv : tt (n z) v = v) :
    let a := fun x => waveA (m x) (t x) (n x) v
    let h := hWedge (colegs (m z)) (d₁ (parts a z) + w11 LorAlg.br γ (a z))
    let flux := fun x => (m x).det • ray (m x) (t x) (n x)
    dotPol v (left (m z) (t z) (n z) (EA (m z) h)) =
      dotPol v v * (d₃ (parts flux z) / (2 * flux z 0))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave
