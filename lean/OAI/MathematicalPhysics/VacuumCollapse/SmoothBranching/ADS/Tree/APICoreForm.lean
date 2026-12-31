module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseModes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel.Bessel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreGeometry
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quartic and pair-operator interfaces

We work on the one- and two-particle Schwartz spaces. A pair operator sees
only the symmetric chiral projection in both slots, and satisfies two
invariances generating the isometry Ward identities.

For the actual quartic, invariance, continuity, and high-low calibration are
expressed separately. See ADS `qquartic`. The calibration test used here
also allows toggling either helicity in the output, and allows testing along
a filter finer than `atTop`.

Unless stated otherwise we put inputs first and outputs second, the former
linear and the latter antilinear.

Main interface definitions: `IsQuartic`, `IsCalibrated`, `IsPairOp`,
`Represents`. In addition, this file includes:

* Basic properties of `angle` and `angles`, model measures for averaging
  over one and two circles.
* `cis` and pair-torus characters.
* Phase geometry including `phase_orbit`, `tang_orbit`: momenta determine
  spinors up to the phase (and possibly a flip when only the tangential
  momentum is known).
* Horizontal coherence parameter `ξ`; `ProbeOK` is open dense in the
  horizontal parameter for any regular pair
  (`RegPair.openDense_probeOK`).
* Singularity of the classical kernel
  (`exists_no_probe_extension`), for identifying its coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Matrix Function Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix
open MeasureTheory
open scoped Real

abbrev Quartic := GravOsc → GravOsc → GravOsc → GravOsc → ℂ
abbrev PairFn := Pr → ℂ
abbrev PairOp := PairFn → PairFn

/-! ## Complex-linear operators and observables

Complex-linear refinements of `RapOp` and `RapObs`.
-/

section

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

structure CRapOp (T : (E → F) → G → H) : Prop extends RapOp T where
  csmul (c : ℂ) ⦃f⦄ : Rapid f → T (c • f) = c • T f

/-- A complex-linear operator with a fixed derivative loss. -/
structure TameOp (loss : ℕ) (T : (E → F) → G → H) : Prop extends CRapOp T where
  tame (n : ℕ) : ∃ A, 0 < A ∧ ∀ ⦃f⦄, Rapid f → spn n (T f) ≤ A * spn (n + loss) f

structure CRapObs (T : (E → F) → H) : Prop extends RapObs T where
  csmul (c : ℂ) ⦃f⦄ : Rapid f → T (c • f) = c • T f

end

/-! ## Projectors -/

def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

/-- Probability angle measure for integrating periodic functions.
We center it on zero. -/
def angle : Measure ℝ :=
  ENNReal.ofReal ((2 * π)⁻¹) • volume.restrict (Set.Ioc (-π) π)

/-- Pair of independent angles. -/
def angles : Measure (ℝ × ℝ) := angle.prod angle

abbrev Charges := ℤ × ℤ

def character (k : Charges) (t : ℝ × ℝ) : ℂ :=
  cis (k.1 * t.1 + k.2 * t.2)

def twist (k : Charges) (t : ℝ × ℝ) (f : PairFn) : PairFn :=
  fun C ↦ character k t * f (phases t C)

/-- Charge `-k`. -/
def Charged (k : Charges) (f : PairFn) : Prop := ∀ t, twist k t f = f

def projectAs (k : Charges) (f : PairFn) : PairFn :=
  fun C ↦ ∫ t, twist k t f C ∂angles

def exchange (f : PairFn) : PairFn := fun C ↦ f C.swap
def symmetrize (f : PairFn) : PairFn := (2⁻¹ : ℂ) • (f + exchange f)

def weights : Charges := (4, 4)
def projectCh : PairOp := projectAs weights
def project (f : PairFn) : PairFn := symmetrize (projectCh f)

/-! ## Symmetries -/

def chirp (x : V 3) (f : GravOsc) : GravOsc :=
  fun a ↦ cis (tang a ⬝ᵥ x) * f a

def pairChirp (x : V 3) (f : PairFn) : PairFn :=
  fun C ↦ cis (total C ⬝ᵥ x) * f C

/-- Momentum shear (for symmetric matrix argument). -/
def shear (m : Mat 2 2) (f : PairFn) : PairFn :=
  iSFT (pairChirp (-unsymM m) (SFT f))

/-- Unitary scaling, pullback along multiplication by `r`. -/
def dilate (r : ℝ) (f : PairFn) : PairFn := fun C ↦ (r^4 : ℝ) • f (r • C)

/-! ## Pair operators, forms and kernels -/

def tensor (f g : GravOsc) : PairFn := fun C ↦ f C.1 * g C.2

def form (K : PairOp) (f g : PairFn) : ℂ := ip2 g (K f)

def quartic (K : PairOp) : Quartic :=
  fun f g h k ↦ form K (tensor f g) (tensor h k)

def kernel (K : PairOp) (φ : Quad → ℂ) : ℂ :=
  ∫ D, K (fun C ↦ φ (C, D)) D

def tile (f g : PairFn) (X : Quad) : ℂ :=
  f X.1 * conj (g X.2)

/-- `K` represents `B`. -/
def Represents (K : PairOp) (B : Quartic) : Prop :=
  ∀ ⦃f g h k⦄, Rapid f → Rapid g → Rapid h → Rapid k →
    B f g h k = quartic K f g h k

structure IsPairOp (K : PairOp) : Prop extends CRapOp K where
  project_in ⦃f⦄ : Rapid f → K (project f) = K f
  project_out ⦃f⦄ : Rapid f → project (K f) = K f
  chirp (x : V 3) ⦃f⦄ : Rapid f → K (pairChirp x f) = pairChirp x (K f)
  sft ⦃f⦄ : Rapid f → K (SFT f) = SFT (K f)

def Hermitian (K : PairOp) : Prop :=
  ∀ ⦃f g⦄, Rapid f → Rapid g → form K f g = conj (form K g f)

/-- A continuous quartic with the requisite symmetries. By exchange and
Hermitian symmetry it suffices to state several conditions in slot one. -/
structure IsQuartic (B : Quartic) : Prop where
  add ⦃f f' g h k⦄ : Rapid f → Rapid f' → Rapid g → Rapid h → Rapid k →
    B (f + f') g h k = B f g h k + B f' g h k
  smul (c : ℂ) ⦃f g h k⦄ : Rapid f → Rapid g → Rapid h → Rapid k →
    B (c • f) g h k = c * B f g h k
  bound : ∃ n A, 0 < A ∧ ∀ ⦃f g h k⦄, Rapid f → Rapid g → Rapid h → Rapid k →
    ‖B f g h k‖ ≤ A * spn n f * spn n g * spn n h * spn n k
  proj ⦃f g h k⦄ : Rapid f → Rapid g → Rapid h → Rapid k →
    B (Grav.proj f) g h k = B f g h k
  swap ⦃f g h k⦄ : Rapid f → Rapid g → Rapid h → Rapid k →
    B f g h k = B g f h k
  herm ⦃f g h k⦄ : Rapid f → Rapid g → Rapid h → Rapid k →
    B f g h k = conj (B h k f g)
  chirp (x : V 3) ⦃f g h k⦄ : Rapid f → Rapid g → Rapid h → Rapid k →
    B (chirp x f) (chirp x g) (chirp x h) (chirp x k) = B f g h k
  sft ⦃f g h k⦄ : Rapid f → Rapid g → Rapid h → Rapid k →
    B (SFT f) (SFT g) (SFT h) (SFT k) = B f g h k

/-! ## Calibration

High input leg centered at position `m A` and frequency `m^p ξ`, low one
centered at position `m B` with zero frequency. The momentum `ξ` is
horizontal for the phase quotient. The output tester allows independent
flips on the two legs.
-/

def Horizontal (a ξ : V 4) : Prop := ∃ x, act (symM x) a = ξ

/-- Classical angular radius for the complex-linear rotation plane. -/
def rx (C : Pr) (ξ : V 4) : ℝ :=
  ‖star (Spin.asSpin ξ) ⬝ᵥ Spin.asSpin C.2‖ / 2

/-- Classical angular radius for the anti-linear plane. -/
def ry (C : Pr) (ξ : V 4) : ℝ :=
  ‖Spin.asSpin ξ ⬝ᵥ Spin.asSpin C.2‖ / 2

structure ProbeOK (C : Pr) (ξ : V 4) : Prop where
  reg : RegPair C
  hor : Horizontal C.1 ξ
  xpos : 0 < rx C ξ
  ypos : 0 < ry C ξ
  ne : rx C ξ ≠ ry C ξ

def probeScale (p m : ℕ) : ℝ := (m : ℝ)^(p+1)

/-- Individually normalized phase-projected coherent state. -/
def coherent (x ξ : V 4) : GravOsc :=
  let f := Grav.proj (Grav.coherent x ξ)
  (norm2 f)⁻¹ • f

def high (a ξ : V 4) (p m : ℕ) : GravOsc :=
  coherent ((m : ℝ) • a) ((m : ℝ)^p • ξ)

def low (b : V 4) (m : ℕ) : GravOsc :=
  coherent ((m : ℝ) • b) 0

def probe (C : Pr) (ξ : V 4) (p m : ℕ) : PairFn :=
  tensor (high C.1 ξ p m) (low C.2 m)

def probeEval (B : Quartic) (C : Pr) (ξ : V 4) (s : Signs) (p m : ℕ) : ℂ :=
  B (high C.1 ξ p m) (low C.2 m)
    (high (mirror s.1 C.1) (mirror s.1 ξ) p m)
    (low (mirror s.2 C.2) m)

/-- The factor 2 corresponds to normalization on symmetric pairs. -/
def ProbeLimit (B : Quartic) (q : ℝ) (C : Pr) (ξ : V 4) (s : Signs)
    (p : ℕ) (l : Filter ℕ) : Prop :=
  Tendsto (fun m ↦ 2 * probeEval B C ξ s p m / (probeScale p m : ℂ)^2) l
    (𝓝 (if s = noFlips then
      ((q * Pack.Bessel.f (rx C ξ) (ry C ξ) : ℝ) : ℂ)
    else 0))

def IsCalibrated (B : Quartic) (q : ℝ) : Prop :=
  ∀ C ξ, ProbeOK C ξ → ∀ s : Signs,
    ∃ p : ℕ, 2 ≤ p ∧ ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ProbeLimit B q C ξ s p l

/-- Stronger version used for the candidate kernel. -/
def IsCalibratedAll (B : Quartic) (q : ℝ) : Prop :=
  ∀ C ξ, ProbeOK C ξ → ∀ (s : Signs) (p : ℕ), 2 ≤ p → ProbeLimit B q C ξ s p atTop

/-- Logarithmic asymptotic used for an auxiliary kernel. -/
def HasLogGrowth (B : Quartic) : Prop :=
  ∀ C ξ, ProbeOK C ξ → ∀ (s : Signs) (p : ℕ), 2 ≤ p →
    Tendsto (fun m ↦
      2 * probeEval B C ξ s p m / (probeScale p m : ℂ)^2 / Real.log (probeScale p m)) atTop
      (𝓝 (if s = noFlips then ((2 * ((rx C ξ)^2 + (ry C ξ)^2) : ℝ) : ℂ) else 0))

/-! ## Angle measures -/

instance : IsProbabilityMeasure angle where
  measure_univ := by
    rw [angle, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_neg_eq_add, ← two_mul, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]

instance : IsProbabilityMeasure angles :=
  inferInstanceAs (IsProbabilityMeasure (angle.prod angle))

theorem ae_angle : ∀ᵐ t ∂angle, t ∈ Set.Icc (-π) π :=
  Measure.ae_smul_measure
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ Set.Ioc_subset_Icc_self h) _

theorem ae_angles : ∀ᵐ t ∂angles, t ∈ Set.Icc (-π) π ×ˢ Set.Icc (-π) π :=
  (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (ae_angle.mono fun _ hx ↦ ae_angle.mono fun _ hy ↦ ⟨hx, hy⟩)

section

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Full measure on a compact set. Useful for averaging operators. -/
def AECompact (μ : Measure X) : Prop :=
  ∃ s, IsCompact s ∧ ∀ᵐ x ∂μ, x ∈ s

theorem aeCompact_angle : AECompact angle :=
  ⟨_, isCompact_Icc, ae_angle⟩

theorem aeCompact_angles : AECompact angles :=
  ⟨_, isCompact_Icc.prod isCompact_Icc, ae_angles⟩

variable [OpensMeasurableSpace X] [T2Space X] [OpensMeasurableSpace Y] [T2Space Y]
  [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}

theorem AECompact.integrable [IsFiniteMeasureOnCompacts μ]
    (h : AECompact μ) {f : X → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨s, hs, hm⟩ := h
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact hf.continuousOn.integrableOn_compact hs

theorem AECompact.prod [SFinite ν] (h : AECompact μ) (k : AECompact ν) :
    AECompact (μ.prod ν) := by
  obtain ⟨s, hs, hm⟩ := h
  obtain ⟨t, ht, hn⟩ := k
  exact ⟨_, hs.prod ht,
    (Measure.ae_prod_mem_iff_ae_ae_mem (hs.measurableSet.prod ht.measurableSet)).mpr
      (hm.mono fun _ hx ↦ hn.mono fun _ hy ↦ ⟨hx, hy⟩)⟩

end

section

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_angle {f : ℝ → E} (hf : Continuous f) : Integrable f angle :=
  aeCompact_angle.integrable hf

theorem integrable_angles {f : ℝ × ℝ → E} (hf : Continuous f) :
    Integrable f angles :=
  aeCompact_angles.integrable hf

variable [NormedSpace ℝ E]

theorem integral_angle (f : ℝ → E) :
    ∫ t, f t ∂angle = (2 * π)⁻¹ • ∫ t in -π..π, f t := by
  rw [angle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by rarith [Real.pi_pos])]

theorem integral_angle_period {f : ℝ → E} (hf : Periodic f (2 * π)) (u : ℝ) :
    ∫ t, f t ∂angle = (2 * π)⁻¹ • ∫ t in u..u + 2 * π, f t := by
  rw [integral_angle, hf.intervalIntegral_add_eq u (-π), show -π + 2 * π = π by rarith]

theorem integral_angle_zero {f : ℝ → E} (hf : Periodic f (2 * π)) :
    ∫ t, f t ∂angle = (2 * π)⁻¹ • ∫ t in 0..2 * π, f t := by
  rw [integral_angle_period hf 0, zero_add]

theorem integral_angle_add {f : ℝ → E} (hf : Periodic f (2 * π)) (u : ℝ) :
    ∫ t, f (t + u) ∂angle = ∫ t, f t ∂angle := by
  rw [integral_angle, intervalIntegral.integral_comp_add_right,
    integral_angle_period hf (-π + u), show -π + u + 2 * π = π + u by rarith]

theorem integral_angle_neg (f : ℝ → E) :
    ∫ t, f (-t) ∂angle = ∫ t, f t ∂angle := by
  rw [integral_angle, integral_angle, intervalIntegral.integral_comp_neg, neg_neg]

theorem integral_angles {f : ℝ × ℝ → E} (hf : Continuous f) :
    ∫ t, f t ∂angles = ∫ x, ∫ y, f (x, y) ∂angle ∂angle :=
  integral_prod f (integrable_angles hf)

theorem integral_angles_swap (f : ℝ × ℝ → E) :
    ∫ t, f t.swap ∂angles = ∫ t, f t ∂angles :=
  integral_prod_swap _

end

section

variable {E F G : Type*} {f : ℝ × ℝ → E}

/-- Periodic in both angles separately. -/
structure BiPeriodic (f : ℝ × ℝ → E) : Prop where
  fst (x y : ℝ) : f (x + 2 * π, y) = f (x, y)
  snd (x y : ℝ) : f (x, y + 2 * π) = f (x, y)

theorem BiPeriodic.post (hf : BiPeriodic f) (m : E → F) :
    BiPeriodic (fun t ↦ m (f t)) :=
  ⟨fun _ _ ↦ congrArg m (hf.fst ..), fun _ _ ↦ congrArg m (hf.snd ..)⟩

theorem BiPeriodic.post₂ {g : ℝ × ℝ → F} (hf : BiPeriodic f) (hg : BiPeriodic g)
    (m : E → F → G) : BiPeriodic (fun t ↦ m (f t) (g t)) where
  fst _ _ := by rw [hf.fst, hg.fst]
  snd _ _ := by rw [hf.snd, hg.snd]

theorem BiPeriodic.swap (hf : BiPeriodic f) :
    BiPeriodic (fun t ↦ f t.swap) :=
  ⟨fun _ _ ↦ hf.snd .., fun _ _ ↦ hf.fst ..⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_angles_add (hf : Continuous f) (hp : BiPeriodic f) (u : ℝ × ℝ) :
    ∫ t, f (t + u) ∂angles = ∫ t, f t ∂angles := by
  rw [integral_angles (by exact hf.comp (continuous_id.add continuous_const)), integral_angles hf]
  change (∫ x, ∫ y, f (x + u.1, y + u.2) ∂angle ∂angle) = _
  have h (x : ℝ) :=
    integral_angle_add (f := fun y ↦ f (x, y)) (hp.snd x) u.2
  simp_rw [h]
  exact integral_angle_add (f := fun x ↦ ∫ y, f (x, y) ∂angle) (by
    intro x; simp_rw [hp.fst]) u.1

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If each variable's average is constant, the averages agree. -/
theorem eq_of_two_averages {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → Y → E) (hf : Integrable (uncurry f) (μ.prod ν))
    {a b : E} (ha : ∀ y, ∫ x, f x y ∂μ = a) (hb : ∀ x, ∫ y, f x y ∂ν = b) :
    a = b := by
  have h := (integral_integral_swap hf).symm
  simp_rw [ha, hb] at h
  simpa using h

/-- Invariance for torus reparametrizations (they may cover more than once). -/
theorem integral_angles_surj {f : ℝ × ℝ → E} (hf : Continuous f)
    (hp : BiPeriodic f) {L : ℝ × ℝ → ℝ × ℝ}
    (hL : Continuous L) (ha : ∀ x y, L (x + y) = L x + L y) (hs : Surjective L)
    (hLp : BiPeriodic (fun t ↦ f (L t))) :
    ∫ t, f (L t) ∂angles = ∫ t, f t ∂angles := by
  refine eq_of_two_averages (μ := angles) (ν := angles)
    (fun x y ↦ f (L x + y)) ?_ ?_ ?_
  · exact (aeCompact_angles.prod aeCompact_angles).integrable
      (hf.comp ((hL.comp continuous_fst).add continuous_snd))
  · intro y; obtain ⟨u, rfl⟩ := hs y
    simp_rw [← ha]
    exact integral_angles_add (hf.comp hL) hLp u
  · intro x
    simp_rw [add_comm (L x)]
    exact integral_angles_add hf hp _

end

/-! ## Characters -/

section

variable (x y : ℝ)

theorem cis_def : cis x = Complex.exp (x * Complex.I) := by rw [cis, mul_comm]

theorem cis_re : (cis x).re = Real.cos x := by rw [cis_def, Complex.exp_ofReal_mul_I_re]
theorem cis_im : (cis x).im = Real.sin x := by rw [cis_def, Complex.exp_ofReal_mul_I_im]

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

@[simp] theorem norm_cis : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

theorem cis_ne_zero : cis x ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem conj_cis : conj (cis x) = cis (-x) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem inv_cis : (cis x)⁻¹ = cis (-x) := by
  simp only [cis, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

theorem cis_add : cis (x + y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem cis_sub : cis (x - y) = cis x / cis y := by
  rw [sub_eq_add_neg, cis_add, div_eq_mul_inv, inv_cis]

theorem cis_int_mul (n : ℤ) : cis (n * x) = cis x ^ n := by
  rw [cis, cis, ← Complex.exp_int_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_left_comm]

theorem cis_nat_mul (n : ℕ) : cis (n * x) = cis x ^ n := by
  rw [cis, cis, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_left_comm]

@[simp] theorem cis_pi : cis π = -1 := by rw [cis_def, Complex.exp_pi_mul_I]

@[simp] theorem cis_pi_div_two : cis (π / 2) = Complex.I := by
  rw [cis_def, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

@[simp] theorem cis_two_pi : cis (2 * π) = 1 := by
  rw [two_mul, cis_add, cis_pi]; norm_num

theorem periodic_cis : Periodic cis (2 * π) := by
  intro x; rw [cis_add, cis_two_pi, mul_one]

theorem cis_arg {z : ℂ} (h : ‖z‖ = 1) : cis z.arg = z := by
  rw [cis_def]
  simpa only [h, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem contDiff_cis {n : ℕ∞ω} : ContDiff ℝ n cis :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem continuous_cis : Continuous cis :=
  (contDiff_cis (n := 1)).continuous

theorem hasDerivAt_cis : HasDerivAt cis (cis x * Complex.I) x := by
  unfold cis
  simpa only [id_eq, Complex.ofReal_one, mul_one] using
    (((hasDerivAt_id x).ofReal_comp).const_mul Complex.I).cexp

end

section

variable (k l : Charges) (t u : ℝ × ℝ)

theorem character_add :
    character k (t + u) = character k t * character k u := by
  rw [character, character, character, ← cis_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add]; rarith

theorem add_character :
    character (k + l) t = character k t * character l t := by
  rw [character, character, character, ← cis_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; rarith

@[simp] theorem character_zero : character k 0 = 1 := by simp [character]
@[simp] theorem zero_character : character 0 t = 1 := by simp [character]

theorem conj_character :
    conj (character k t) = character k (-t) := by
  simp only [character, conj_cis, Prod.fst_neg, Prod.snd_neg, mul_neg]
  congr 1; rarith

theorem inv_character : (character k t)⁻¹ = character k (-t) := by
  rw [← conj_character, character, inv_cis, conj_cis]

theorem neg_character : character (-k) t = character k (-t) := by
  simp [character]

@[simp] theorem norm_character : ‖character k t‖ = 1 := norm_cis _

theorem character_ne_zero : character k t ≠ 0 := cis_ne_zero _

theorem character_swap : character k t.swap = character k.swap t := by
  rw [character, add_comm]; rfl

theorem character_eq : character k t = cis t.1 ^ k.1 * cis t.2 ^ k.2 := by
  rw [character, cis_add, cis_int_mul, cis_int_mul]

theorem character_weights : character weights t = cis t.1 ^ 4 * cis t.2 ^ 4 := by
  rw [character_eq]; rfl

theorem contDiff_character {n : ℕ∞ω} : ContDiff ℝ n (character k) :=
  contDiff_cis.comp ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))

theorem continuous_character : Continuous (character k) :=
  (contDiff_character (n := 1) k).continuous

theorem biPeriodic_character : BiPeriodic (character k) where
  fst x y := by rw [character_eq, character_eq, periodic_cis x]
  snd x y := by rw [character_eq, character_eq, periodic_cis y]

end

/-! ## Phase and flip geometry for the projectors -/

open Spin

theorem lin_asSpin : Lin asSpin := ⟨asSpin_add, asSpin_smul⟩

theorem lin_asReal : Lin asReal := lin_asSpin.of_inverse asReal_asSpin asSpin_asReal

theorem lin_phase (t : ℝ) : Lin (phase t) := ⟨phase_add_vec t, phase_smul t⟩

theorem lin_phases (t : ℝ × ℝ) : Lin (phases t) :=
  ((lin_phase t.1).comp Lin.fst).prod ((lin_phase t.2).comp Lin.snd)

theorem contDiff_phase {n : ℕ∞ω} : ContDiff ℝ n (uncurry phase) :=
  contDiff_asReal.comp <|
    (contDiff_cis.comp contDiff_fst).smul (contDiff_asSpin.comp contDiff_snd)

theorem contDiff_phases {n : ℕ∞ω} : ContDiff ℝ n (uncurry phases) :=
  (contDiff_phase.comp (contDiff_fst.fst.prodMk contDiff_snd.fst)).prodMk
    (contDiff_phase.comp (contDiff_fst.snd.prodMk contDiff_snd.snd))

theorem continuous_phase : Continuous (uncurry phase) := (contDiff_phase (n := 1)).continuous

theorem continuous_phases : Continuous (uncurry phases) :=
  (contDiff_phases (n := 1)).continuous

section

variable (a b : V 4) (t : ℝ)

theorem asSpin_phase_cis : asSpin (phase t a) = cis t • asSpin a :=
  asSpin_phase ..

theorem asSpin_re (i : Fin 2) : (asSpin a i).re = reCol a i := by
  fin_cases i <;> rfl

theorem asSpin_im (i : Fin 2) : (asSpin a i).im = imCol a i := by
  fin_cases i <;> rfl

theorem reCol_phase :
    reCol (phase t a) = Real.cos t • reCol a - Real.sin t • imCol a := by
  funext i
  rw [← asSpin_re, asSpin_phase_cis, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, cis_re, cis_im, asSpin_re, asSpin_im]
  rfl

theorem imCol_phase :
    imCol (phase t a) = Real.cos t • imCol a + Real.sin t • reCol a := by
  funext i
  rw [← asSpin_im, asSpin_phase_cis, Pi.smul_apply, smul_eq_mul,
    Complex.mul_im, cis_re, cis_im, asSpin_re, asSpin_im]
  rfl

theorem act_phase (m : Mat 2 2) : act m (phase t a) = phase t (act m a) := by
  apply ofCols_ext
  · simp only [reCol_phase, reCol_act, imCol_act, mulVec_sub, mulVec_smul]
  · simp only [imCol_phase, imCol_act, reCol_act, mulVec_add, mulVec_smul]

theorem periodic_phase : Periodic (fun t ↦ phase t a) (2 * π) := by
  intro u
  dsimp only
  rw [phase_add, phase_two_pi]

theorem ext_four {E : Type*} {a b : Fin 4 → E}
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (h₂ : a 2 = b 2) (h₃ : a 3 = b 3) : a = b := by
  funext i; fin_cases i <;> assumption

theorem nullVec_asSpin :
    nullVec (asSpin a) = arr4 (-tang a 0) (tang a 1) (tang a 2) (rad a) := by
  apply ext_four
  all_goals
    simp only [nullVec, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, asSpin_re, asSpin_im, tang, polar, Pi.add_apply,
      arr3_0, arr3_1, arr3_2, arr4_0, arr4_1, arr4_2, arr4_3, rad, wedge]
    rarith

theorem nullVec_eq_iff :
    nullVec (asSpin a) = nullVec (asSpin b) ↔ tang a = tang b ∧ rad a = rad b := by
  rw [nullVec_asSpin, nullVec_asSpin]
  constructor
  · intro he
    exact ⟨ext3 (neg_injective (congrFun he 0)) (congrFun he 1) (congrFun he 2),
      congrFun he 3⟩
  · rintro ⟨h, h'⟩
    rw [h, h']

@[simp] theorem tang_phase : tang (phase t a) = tang a :=
  ((nullVec_eq_iff ..).mp (nullVec_phase ..)).1

@[simp] theorem rad_phase : rad (phase t a) = rad a :=
  ((nullVec_eq_iff ..).mp (nullVec_phase ..)).2

@[simp] theorem gram_phase : gram (phase t a) = gram a :=
  (tang_eq_iff ..).mp (tang_phase ..)

theorem liftTang_phase (p : V 3) :
    liftTang p (phase t a) = phase t (liftTang p a) := by
  rw [liftTang, liftTang, gram_phase, act_phase, phase_smul]

end

private theorem phase_of_outer {ι : Type*} (z w : ι → ℂ)
    (h : vecMulVec z (star z) = vecMulVec w (star w)) :
    ∃ t, w = cis t • z := by
  have he (i j : ι) : z i * conj (z j) = w i * conj (w j) :=
    congrArg (fun (M : Matrix ι ι ℂ) ↦ M i j) h
  have hn (i : ι) : ‖z i‖ = ‖w i‖ := by
    have h₁ := congrArg norm (he i i)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
      ← sq, ← sq] at h₁
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁
  by_cases hw : ∀ i, w i = 0
  · refine ⟨0, ?_⟩
    rw [cis_zero, one_smul]
    funext i
    rw [hw]
    exact (norm_eq_zero.mp (by rw [hn, hw, norm_zero])).symm
  push Not at hw
  obtain ⟨i, hi⟩ := hw
  have hunit : ‖conj (z i) / conj (w i)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_conj, hn, div_self]
    exact norm_ne_zero_iff.mpr hi
  refine ⟨(conj (z i) / conj (w i)).arg, ?_⟩
  rw [cis_arg hunit]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc, he,
    mul_div_cancel_right₀]
  simpa using hi

theorem phase_orbit (a b : V 4) :
    (∃ t, b = phase t a) ↔ tang b = tang a ∧ rad b = rad a := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨tang_phase .., rad_phase ..⟩
  · intro he
    have h := congrArg slash ((nullVec_eq_iff ..).mpr he)
    rw [slash_nullVec, slash_nullVec] at h
    obtain ⟨t, ht⟩ := phase_of_outer _ _ h.symm
    exact ⟨t, asSpin_injective (ht.trans (asSpin_phase_cis ..).symm)⟩

theorem tang_orbit (a b : V 4) :
    (∃ t s, b = phase t (mirror s a)) ↔ tang b = tang a := by
  constructor
  · rintro ⟨t, s, rfl⟩; rw [tang_phase, tang_mirror]
  · intro he
    rcases abs_eq_abs.mp (abs_rad_eq he) with hp|hp
    · obtain ⟨t, ht⟩ := (phase_orbit a b).mpr ⟨he, hp⟩
      exact ⟨t, false, ht⟩
    · obtain ⟨t, ht⟩ := (phase_orbit (mirror true a) b).mpr (by
        rw [tang_mirror, rad_mirror_true]; exact ⟨he, hp⟩)
      exact ⟨t, true, ht⟩

section

variable (t u : ℝ × ℝ) (C D : Pr) (s : Signs)

theorem phases_add : phases (t + u) C = phases t (phases u C) :=
  Prod.ext (phase_add ..) (phase_add ..)

@[simp] theorem phases_zero : phases 0 C = C := Prod.ext (phase_zero _) (phase_zero _)

@[simp] theorem phases_neg_phases : phases (-t) (phases t C) = C := by
  rw [← phases_add, neg_add_cancel, phases_zero]

@[simp] theorem phases_phases_neg : phases t (phases (-t) C) = C := by
  rw [← phases_add, add_neg_cancel, phases_zero]

theorem phases_pi : phases (π, π) C = -C :=
  Prod.ext (phase_pi _) (phase_pi _)

theorem phases_swap : phases t C.swap = (phases t.swap C).swap := rfl

theorem biPeriodic_phases : BiPeriodic (fun t ↦ phases t C) where
  fst _ _ := Prod.ext (periodic_phase ..) rfl
  snd _ _ := Prod.ext rfl (periodic_phase ..)

theorem pairing_phases :
    pairing (phases t C) (phases t D) = pairing C D := by
  simp only [phases, pairing_prod, pairing_pi, dot_phase]

theorem pairing_flips :
    pairing (flips s C) (flips s D) = pairing C D := by
  simp only [flips, pairing_prod, pairing_pi, dot_mirror]

theorem pairing_quadFlips (s : Branch) (X Y : Quad) :
    pairing (quadFlips s X) (quadFlips s Y) = pairing X Y := by
  rw [pairing_prod, pairing_prod X]
  simp only [quadFlips, pairing_flips]

@[simp] theorem total_phases : total (phases t C) = total C := by
  simp only [total, phases, tang_phase]

@[simp] theorem depth_phases : depth (phases t C) = depth C := by
  simp only [depth, phases, rad_phase]

theorem isForward_phases : IsForward C (phases t C) :=
  .inl ⟨(tang_phase ..).symm, (tang_phase ..).symm⟩

theorem RegPair.phases {C : Pr} (h : RegPair C) : RegPair (phases t C) :=
  h.of_forward (isForward_phases ..)

theorem pair_tang_orbit :
    (∃ t s, D = phases t (flips s C)) ↔
      tang C.1 = tang D.1 ∧ tang C.2 = tang D.2 := by
  constructor
  · rintro ⟨t, s, rfl⟩
    simp only [phases, flips, tang_phase, tang_mirror, and_self]
  · rintro ⟨h₁, h₂⟩
    obtain ⟨t, s, ha⟩ := (tang_orbit ..).mpr h₁.symm
    obtain ⟨u, r, hb⟩ := (tang_orbit ..).mpr h₂.symm
    exact ⟨(t, u), (s, r), Prod.ext ha hb⟩

end

section

variable {E : Type*} [Neg E]

def signAct (s : Bool) (x : E) := if s then -x else x

def signsAct (s : Signs) (t : E × E) := (signAct s.1 t.1, signAct s.2 t.2)

@[simp] theorem signAct_true (x : E) : signAct true x = -x := rfl
@[simp] theorem signAct_false (x : E) : signAct false x = x := rfl

end

@[simp] theorem signAct_signAct {E : Type*} [InvolutiveNeg E] (s : Bool) (x : E) :
    signAct s (signAct s x) = x := by cases s <;> simp

@[simp] theorem signsAct_signsAct {E : Type*} [InvolutiveNeg E] (s : Signs) (t : E × E) :
    signsAct s (signsAct s t) = t :=
  Prod.ext (signAct_signAct ..) (signAct_signAct ..)

theorem mirror_phase (s : Bool) (t : ℝ) (a : V 4) :
    mirror s (phase t a) = phase (signAct s t) (mirror s a) := by
  cases s
  · rfl
  · exact flip_phase t a

theorem rad_mirror (s : Bool) (a : V 4) :
    rad (mirror s a) = signAct s (rad a) := by cases s <;> simp

theorem integral_angle_signAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Bool) (f : ℝ → E) :
    ∫ t, f (signAct s t) ∂angle = ∫ t, f t ∂angle := by
  cases s
  · rfl
  · exact integral_angle_neg f

section

variable (s : Signs) (t : ℝ × ℝ) (C : Pr) (k : Charges)

theorem flips_phases :
    flips s (phases t C) = phases (signsAct s t) (flips s C) :=
  Prod.ext (mirror_phase ..) (mirror_phase ..)

theorem phases_flips :
    phases t (flips s C) = flips s (phases (signsAct s t) C) := by
  rw [flips_phases, signsAct_signsAct]

theorem character_signsAct :
    character k (signsAct s t) = character (signsAct s k) t := by
  have h (b : Bool) (x : ℝ) (n : ℤ) :
      (n : ℝ) * signAct b x = (signAct b n : ℤ) * x := by cases b <;> simp
  simp only [character, signsAct, h]

theorem continuous_signAct (b : Bool) : Continuous (signAct (E := ℝ) b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

theorem continuous_signsAct : Continuous (signsAct (E := ℝ) s) :=
  ((continuous_signAct s.1).comp continuous_fst).prodMk
    ((continuous_signAct s.2).comp continuous_snd)

theorem integral_angles_signsAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    ∫ t, f (signsAct s t) ∂angles = ∫ t, f t ∂angles := by
  rw [integral_angles (by exact hf.comp (continuous_signsAct s)), integral_angles hf]
  have h (x : ℝ) := integral_angle_signAct s.2 (fun y ↦ f (x, y))
  simp_rw [signsAct, h]
  exact integral_angle_signAct s.1 (fun x ↦ ∫ y, f (x, y) ∂angle)

end

theorem integral_angles_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    ∫ t, f (-t) ∂angles = ∫ t, f t ∂angles :=
  integral_angles_signsAct (true, true) hf

/-! ## Geometry of the probes -/

section

variable (a ξ : V 4)

theorem horizontal_iff :
    Horizontal a ξ ↔ ∃ m : Mat 2 2, m.IsSymm ∧ act m a = ξ := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨symM x, symM_isSymm x, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨unsymM m, by rw [symM_unsymM hm]⟩

variable {a ξ}

theorem Horizontal.phase (h : Horizontal a ξ) (t : ℝ) :
    Horizontal (phase t a) (phase t ξ) := by
  obtain ⟨x, rfl⟩ := h; exact ⟨x, act_phase ..⟩

theorem Horizontal.mirror (h : Horizontal a ξ) (s : Bool) :
    Horizontal (mirror s a) (mirror s ξ) := by
  obtain ⟨x, rfl⟩ := h; exact ⟨x, act_mirror ..⟩

theorem Horizontal.dot_phase (h : Horizontal a ξ) (t : ℝ) :
    ξ ⬝ᵥ Spin.phase t a = Real.cos t * (ξ ⬝ᵥ a) := by
  have he : reCol ξ ⬝ᵥ imCol a = imCol ξ ⬝ᵥ reCol a := by
    obtain ⟨x, rfl⟩ := h
    rw [reCol_act, imCol_act, dotProduct_comm _ (imCol _),
      dotProduct_mulVec, ← mulVec_transpose, symM_transpose]
  rw [dot_cols, dot_cols ξ a, reCol_phase, imCol_phase,
    dotProduct_sub, dotProduct_add]
  simp only [dotProduct_smul, smul_eq_mul, he]
  rarith

end

theorem Horizontal.dot_spin {a ξ : V 4} (h : Horizontal a ξ) :
    star (asSpin ξ) ⬝ᵥ asSpin a = ((ξ ⬝ᵥ a : ℝ) : ℂ) := by
  apply Complex.ext
  · exact re_dot_asSpin ..
  · have hd := h.dot_phase (π / 2)
    rw [← re_dot_asSpin, asSpin_phase_cis, cis_pi_div_two, dotProduct_smul, smul_eq_mul,
      Complex.I_mul_re, Real.cos_pi_div_two, zero_mul, neg_eq_zero] at hd
    exact hd

section

variable (C : Pr) (ξ : V 4)

/-- The difference of the two squared angular radii. -/
theorem radii_sub :
    rx C ξ ^ 2 - ry C ξ ^ 2 = rad ξ * rad C.2 := by
  simp only [rx, ry, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    dotProduct, Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
    asSpin_re, asSpin_im, rad, wedge]
  rarith

theorem rx_nonneg : 0 ≤ rx C ξ := by unfold rx; positivity
theorem ry_nonneg : 0 ≤ ry C ξ := by unfold ry; positivity

theorem ry_mirror : ry C (mirror true ξ) = rx C ξ := by
  rw [ry, mirror_true, asSpin_flip, rx]

theorem rx_mirror : rx C (mirror true ξ) = ry C ξ := by
  rw [← ry_mirror, mirror_mirror]

theorem radii_ne_iff :
    rx C ξ ≠ ry C ξ ↔ rad ξ ≠ 0 ∧ rad C.2 ≠ 0 := by
  rw [Ne, ← sq_eq_sq₀ (rx_nonneg C ξ) (ry_nonneg C ξ),
    ← sub_eq_zero, radii_sub, mul_eq_zero, not_or]

theorem continuous_ry : Continuous (ry C) :=
  ((bil_dot.left _).comp lin_asSpin).continuous.norm.div_const _

theorem continuous_rx : Continuous (rx C) := by
  rw [show rx C = ry C ∘ mirror true from funext fun ξ ↦ (ry_mirror C ξ).symm]
  exact (continuous_ry C).comp (lin_mirror true).continuous

private theorem openDense_ry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V 4} (hf : ContDiff ℝ ω f) (h : ∃ x, 0 < ry C (f x)) :
    OpenDense (fun x ↦ 0 < ry C (f x)) := by
  let g (x : E) : ℂ := asSpin (f x) ⬝ᵥ asSpin C.2
  have hg : ContDiff ℝ ω g := ((bil_dot.left _).comp lin_asSpin).contDiff.comp hf
  have he (x) : g x ≠ 0 ↔ 0 < ry C (f x) := by
    rw [ry, div_pos_iff_of_pos_right (by norm_num), norm_pos_iff]
  obtain ⟨x, hx⟩ := h
  exact (openDense_ne hg contDiff_const ⟨x, (he x).mpr hx⟩).iff he

theorem lin_act_symM (a : V 4) : Lin (fun x ↦ act (symM x) a) :=
  (bil_act.left a).comp lin_symM

end

theorem ProbeOK.rad_ne {C : Pr} {ξ : V 4} (h : ProbeOK C ξ) : rad ξ ≠ 0 :=
  ((radii_ne_iff ..).mp h.ne).1

theorem ProbeOK.det_ne {C : Pr} {m : Mat 2 2} (h : ProbeOK C (act m C.1)) :
    m.det ≠ 0 :=
  left_ne_zero_of_mul (by simpa only [rad_act] using h.rad_ne)

theorem RegPair.openDense_probeOK {C : Pr} (hC : RegPair C) :
    OpenDense (fun x ↦ ProbeOK C (act (symM x) C.1)) := by
  let f := fun x ↦ act (symM x) C.1
  have hf : Lin f := lin_act_symM C.1
  let d := fun x ↦ rad (f x) * rad C.2
  let a := arr3 (1:ℝ) 0 0
  let b := arr3 (0:ℝ) 1 0
  have ha : d a = rad C.1 * rad C.2 := by
    have h : (symM a).det = 1 := by rw [symM_det, minkSq, mink_def]; norm_num [a]
    dsimp only [d, f]; rw [rad_act, h, one_mul]
  have hb : d b = -(rad C.1 * rad C.2) := by
    have h : (symM b).det = -1 := by rw [symM_det, minkSq, mink_def]; norm_num [b]
    dsimp only [d, f]; rw [rad_act, h, neg_one_mul, neg_mul]
  obtain ⟨p, q, hp, hq⟩ : ∃ p q, 0 < d p ∧ d q < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hC.fst hC.snd) with hn|hn
    · exact ⟨b, a, by rw [hb]; exact neg_pos.mpr hn, ha ▸ hn⟩
    · exact ⟨a, b, ha ▸ hn, by rw [hb]; exact neg_neg_of_pos hn⟩
  have hdp : 0 < rx C (f p) := by
    rw [show d p = _ from (radii_sub ..).symm] at hp
    exact (ry_nonneg C (f p)).trans_lt
      ((sq_lt_sq₀ (ry_nonneg ..) (rx_nonneg ..)).mp (sub_pos.mp hp))
  have hdq : 0 < ry C (f q) := by
    rw [show d q = _ from (radii_sub ..).symm] at hq
    exact (rx_nonneg C (f q)).trans_lt
      ((sq_lt_sq₀ (rx_nonneg ..) (ry_nonneg ..)).mp (sub_neg.mp hq))
  have hz : OpenDense (fun x ↦ rad (f x) ≠ 0) :=
    openDense_ne (qua_rad.pre hf).contDiff contDiff_const
      ⟨p, left_ne_zero_of_mul hp.ne'⟩
  have hy := openDense_ry C hf.contDiff ⟨q, hdq⟩
  have hx : OpenDense (fun x ↦ 0 < rx C (f x)) :=
    (openDense_ry C ((lin_mirror true).comp hf).contDiff
      ⟨p, by rw [ry_mirror]; exact hdp⟩).iff (fun x ↦ by rw [ry_mirror])
  apply (hz.and (hx.and hy)).iff
  intro x
  exact ⟨fun ⟨hr, hs, ht⟩ ↦ ⟨hC, ⟨x, rfl⟩, hs, ht,
    (radii_ne_iff ..).mpr ⟨hr, hC.snd⟩⟩, fun h ↦ ⟨h.rad_ne, h.xpos, h.ypos⟩⟩

private theorem f_bound {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r ≤ Real.exp ((Pack.Bessel.f r s + |r^2 - s^2|) / (r^2 + s^2)) * s := by
  rw [Pack.Bessel.f, sub_add_cancel, mul_div_cancel_left₀ _ (by positivity)]
  have h := Real.exp_le_exp.mpr (le_abs_self (Real.log r - Real.log s))
  rw [Real.exp_sub, Real.exp_log hr, Real.exp_log hs] at h
  exact (div_le_iff₀ hs).mp h

private theorem no_extension {E : Type*} [TopologicalSpace E]
    {r s : E → ℝ} (hr : Continuous r) (hs : Continuous s) {a : E}
    (hp : 0 < r a) (hz : s a = 0) (g : E → ℝ) (hg : Continuous g)
    {u : Set E} (hu : Dense u)
    (h : ∀ x ∈ u, 0 < r x ∧ 0 < s x ∧ g x = Pack.Bessel.f (r x) (s x)) : False := by
  let H x := Real.exp ((g x + |r x ^ 2 - s x ^ 2|) / (r x ^ 2 + s x ^ 2)) * s x
  have hc : ContinuousAt H a := by
    refine ((hg.add ((hr.pow 2).sub (hs.pow 2)).abs).continuousAt.div
      ((hr.pow 2).add (hs.pow 2)).continuousAt ?_).rexp.mul hs.continuousAt
    change r a ^ 2 + s a ^ 2 ≠ 0
    positivity
  have ha : H a < r a := by simpa [H, hz] using hp
  obtain ⟨x, hx, hxu⟩ := mem_closure_iff_nhds.mp (hu a) _
    (hc.eventually_lt hr.continuousAt ha)
  obtain ⟨hrx, hsx, he⟩ := h x hxu
  apply not_le.mpr (show H x < r x from hx)
  unfold H
  rw [he]
  exact f_bound hrx hsx

/-- For at least one regular pair the classical kernel on horizontal probes
doesn't have a continuous extension through exceptional directions. This is
how calibration distinguishes its coefficient from a local symbol. -/
theorem exists_no_probe_extension :
    ∃ C, RegPair C ∧
      ¬∃ g : V 3 → ℝ, Continuous g ∧ ∀ x, ProbeOK C (act (symM x) C.1) →
        g x = Pack.Bessel.f (rx C (act (symM x) C.1)) (ry C (act (symM x) C.1)) := by
  let C : Pr := (arr4 1 0 0 1, arr4 2 0 0 2)
  have h1 : rad C.1 = 1 := by norm_num [C, rad, wedge, reCol, imCol]
  have h2 : rad C.2 = 4 := by norm_num [C, rad, wedge, reCol, imCol]
  have hC : RegPair C := by
    refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, ?_⟩
    intro he
    have h := abs_rad_eq he
    rw [h1, h2] at h
    norm_num at h
  have hy : ry C C.1 = 0 := by
    have hs : asSpin C.1 ⬝ᵥ asSpin C.2 = 0 := by
      apply Complex.ext <;>
        norm_num [dotProduct, Fin.sum_univ_two, C, asSpin]
    rw [ry, hs, norm_zero, zero_div]
  have hx : 0 < rx C C.1 := by
    have hn := (radii_ne_iff C C.1).mpr ⟨hC.fst, hC.snd⟩
    rw [hy] at hn
    exact lt_of_le_of_ne (rx_nonneg C _) (Ne.symm hn)
  refine ⟨C, hC, ?_⟩
  rintro ⟨g, hg, h⟩
  have hf := (lin_act_symM C.1).continuous
  have hid : act (symM (unsymM 1)) C.1 = C.1 := by
    rw [symM_unsymM isSymm_one, one_act]
  refine no_extension (a := unsymM 1) ((continuous_rx C).comp hf)
    ((continuous_ry C).comp hf) ?_ ?_ g hg hC.openDense_probeOK.dense ?_
  · simpa only [Function.comp_apply, hid] using hx
  · simpa only [Function.comp_apply, hid] using hy
  · intro x ho
    exact ⟨ProbeOK.xpos ho, ProbeOK.ypos ho, h x ho⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
