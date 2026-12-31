module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.HeatKernel.Definition
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.VectorCalculus.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open _root_.MeasureTheory
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Cycle
open Set
open scoped FastNormed FastVector

/-- All-order Gevrey-2 cost. -/
def Cost {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : ℝ) (f : E → F) : Prop :=
  ∀ k x, JetBoundAt k 2 B⁻¹ f x B

/-! ## Coarse design and effective operator -/

/-- Periodic displacement, and three factors of a kick potential. -/
structure Design where
  pitch : ℝ
  d : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ

namespace Design
variable (d : Design)

def map (r x : ℝ) : ℝ := x + r * d.d x

def slope (r x : ℝ) : ℝ := 1 + r * deriv d.d x

def path (r : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun i => d.map r (x i)

def kick (x : R3) : ℝ := d.a (x 0) * d.b (x 1) * d.c (x 2)

/-- Period of the kick factor on axis `i`. -/
def stride (i : Fin 3) : ℝ :=
  if i = 0 then d.pitch else 4 * d.pitch

def Lattice (p : R3) : Prop :=
  ∀ i, ∃ k : ℤ, p i = k * d.stride i

end Design

/-- Shape assumptions for a design. -/
structure DesignOK (N : ℝ) (d : Design) : Prop where
  pitch_pos : 1 ≤ d.pitch
  pitch_le : d.pitch ≤ N ^ 3
  slope : ∀ x, N ^ (-1000000 : ℝ) ≤ d.slope 1 x
  d_per : Function.Periodic d.d d.pitch
  a_per : Function.Periodic d.a d.pitch
  b_per : Function.Periodic d.b (4 * d.pitch)
  c_per : Function.Periodic d.c (4 * d.pitch)
  d_cost : Cost (N ^ (1000000 : ℝ)) d.d
  a_cost : Cost (N ^ (1000000 : ℝ)) d.a
  b_cost : Cost (N ^ (1000000 : ℝ)) d.b
  c_cost : Cost (N ^ (1000000 : ℝ)) d.c

def radius (N : ℝ) : ℝ := N ^ (0.04 : ℝ)

/-- Truncated Gaussian of length 1. -/
def K (N : ℝ) (x : R3) : ℝ :=
  gaussianKernel (1 : ℝ) x * cutBall 0 (radius N / 2) (radius N) x

/-- Truncated Gaussian dipole. -/
def J (N : ℝ) : R3 → R3 :=
  curl (fun x => K N x • unitVec 0)

/-- Transport weights. -/
def obs (N : ℝ) (d : Design) (r : ℝ) (y : R3) (i : Fin 3) (x : R3) : ℝ :=
  d.slope r (x i) * K N (y - d.path r x)

/-- Kick weights. -/
def sense (N : ℝ) (d : Design) (r s : ℝ) (y : R3) (i : Fin 3) (x : R3) : ℝ :=
  d.slope r (x 1) * d.slope r (x 2) * (s * d.kick x) *
    J N (y - d.path r x) i

/-- Effective target. `r` controls displacement taper
and `s` kick taper; s = 0 unless r = 1. -/
def target (N : ℝ) (d : Design) (r s : ℝ) (W : VF) (y : R3) : C3 :=
  WithLp.toLp 2 fun i =>
    (∫ x, obs N d r y i x • W x i) + (∫ x, sense N d r s y i x • W x 1)

/-- Local error estimate from input of arbitrary smoothness cost. Input
only on a *preimage* of a small neighborhood is charged appreciably. -/
def ApproxAt (N : ℝ) (d : Design) (r s : ℝ) (W W' : VF) (y : R3) : Prop :=
  ∀ {L M : ℝ}, 0 ≤ L → SupLe W M →
    (∀ x, ‖y - d.path r x‖ ≤ N ^ (0.05 : ℝ) → ‖W x‖ ≤ L) →
    ‖W' y - target N d r s W y‖ ≤
      N ^ (-1000000 : ℝ) * L + Real.exp (-(N ^ (0.03 : ℝ))) * M

/-- Structural properties that compose well. -/
structure Nice (d : Design) (C : VF → VF) : Prop where
  sol : ∀ {W}, Sol W → Sol (C W)
  add : ∀ {W Z}, Sol W → Sol Z → C (W + Z) = C W + C Z
  smul : ∀ {W}, Sol W → ∀ b : ℂ, C (b • W) = b • C W
  conj : ∀ {W}, Sol W →
    C (fun x => conjVec (W x)) = fun x => conjVec (C W x)
  translate : ∀ {W}, Sol W → ∀ {p}, d.Lattice p →
    C (fun x => W (x + p)) = fun x => C W (x + p)

/-- For global polynomial bounds. The value is for convenience,
not optimization. -/
abbrev price (N : ℝ) := N ^ (1e118 : ℝ)

/-- Reference operation, for calibration on the full plateau of the taper. -/
structure CalGood (N : ℝ) (d : Design) (C : VF → VF) : Prop extends Nice d C where
  approx : ∀ {W}, Sol W → ∀ y, ApproxAt N d 1 1 W (C W) y
  sharp : ∀ {W}, Sol W →
    ∀ {M}, SupLe W M → ∀ k x, JetBoundAt k 2 1 (C W) x (price N * M)

/-! ## Aperture tapered cycle -/

/-- Coarse aperture control in rescaled coordinates. -/
structure GearOK (N : ℝ) (g : R3 → ℝ) : Prop where
  center : 2 ≤ g 0
  supp (o) : 2 ≤ ‖o‖ → g o ≤ 0
  cost : Cost (N ^ (100 : ℝ)) g

/-- Aperture taper data (frozen with respect to the cell variable). -/
structure Taper where
  shift : R3 → ℝ
  gain : R3 → ℝ
  full : Set R3

structure Taper.Valid (p : Taper) : Prop where
  shift : ∀ x, p.shift x ∈ Icc 0 1
  gain : ∀ x, p.gain x ∈ Icc 0 1
  either : ∀ x, p.shift x = 1 ∨ p.gain x = 0
  plateau : ∀ x ∈ p.full, p.shift x = 1 ∧ p.gain x = 1

structure Taper.Follows (p : Taper) (R : ℝ) (g : R3 → ℝ) : Prop extends p.Valid where
  full : ∀ x, 2 ≤ g (R⁻¹ • x) → x ∈ p.full
  shift_on : ∀ x, 1 ≤ g (R⁻¹ • x) → p.shift x = 1
  shift_off : ∀ x, g (R⁻¹ • x) ≤ 0 → p.shift x = 0
  gain_off : ∀ x, g (R⁻¹ • x) ≤ 1 → p.gain x = 0

/-- Actual cycle specification for the wash estimates.
`S` an outer radius, `D` the period, in cells.
The ball of radius 0.9D covers a full fundamental domain. -/
structure Works (N E D S : ℝ) (d : Design) (C : VF → VF)
    (p : Taper) (W W' : VF) : Prop where
  inside : ∀ x, ‖x‖ ≤ S → ∀ y, ‖y - x‖ ≤ N ^ 10 →
    ApproxAt N d (p.shift x) (p.gain x) W W' y
  outside : ∀ {M}, SupLe W M →
    ∀ y, S ≤ ‖y‖ → ‖y‖ ≤ 0.9 * D →
      ‖W' y‖ ≤ (1 + N ^ (-10 : ℝ)) * M
  compare : ∀ {M}, SupLe W M →
    ∀ y, ‖y‖ ≤ S → y ∈ p.full →
      ‖W' y - C W y‖ ≤ E ^ (-2.97 : ℝ) * M

/-!
## Primitives

Interface between the stroke estimates (geometry and passive evolution in
a chamber) and cycle homogenization. We use two types of primitives:
cell heat and elementary shears, the latter restricted to
a plane sine modulated by one periodic and one slow factor.
-/

/-- Elementary shear data. The axes must be distinct. -/
structure Sine where
  move : Fin 3
  key : Fin 3
  aux : Fin 3
  freq : ℝ
  phase : ℝ
  period : ℝ
  g : ℝ → ℝ
  mask : R3 → ℝ

namespace Sine
variable (s : Sine)

/-- Scalar displacement in direction `move`. Freeze with p=x₀/R. -/
def disp (p x : R3) : ℝ :=
  s.mask p * Real.sin (s.freq * x s.key + s.phase) * s.g (x s.aux)

def map (p x : R3) : R3 :=
  x + s.disp p x • unitVec s.move

/-- Preimage of the frozen map. -/
def pre (p x : R3) : R3 :=
  x - s.disp p x • unitVec s.move

/-- Pushforward under the frozen map. -/
def push (p : R3) (W : VF) (x : R3) : C3 :=
  let y := s.pre p x
  W y + (∑ i, partialDeriv i (s.disp p) y • W y i) • unitVec s.move

/-- Admissible mask. -/
structure Mask (B : ℝ) (m : R3 → ℝ) : Prop where
  mask : ∀ p, m p ∈ Icc 0 1
  support : ∀ p, 2 ≤ ‖p‖ → m p = 0
  mask_cost : Cost B m

/-- Eligibility as a primitive, including cost controls for the
one-dimensional wave factors. -/
structure Good (B : ℝ) (s : Sine) : Prop extends Mask B s.mask where
  move_key : s.move ≠ s.key
  move_aux : s.move ≠ s.aux
  key_aux : s.key ≠ s.aux
  freq : s.freq ∈ Icc B⁻¹ B
  period : s.period ∈ Icc B⁻¹ B
  commensurate : ∃ k : ℤ, s.freq * s.period = k * (2 * Real.pi)
  per : Function.Periodic s.g s.period
  cost : Cost B s.g

end Sine

/-- Convolution with the truncated Gaussian of length r. -/
def filterK {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N r : ℝ) (W : R3 → Z) (y : R3) : Z :=
  ∫ x : R3, K N x • W (y - r • x)

/-- One stroke request: heat of specified cell length or one sine shear. -/
inductive Op
  | heat (r : ℝ)
  | sine (s : Sine)

def Op.Good (B : ℝ) : Op → Prop
  | .heat r => r ∈ Icc B⁻¹ 1
  | .sine s => s.Good B

def negligible (N : ℝ) : ℝ := Real.exp (-(N ^ (0.035 : ℝ)))

/-- Law for one implementation of the primitive acting on W.

* `B`: budget of the request
* `D`: period of chamber
* `R`: taper radius
* `S`: outer radius for interior estimates
* `cost`: unconditional global gain
* `outside`: exterior little gain, with locality
* `heat`: compare to convolution, local cost according to kernel support
* `sine`: compare to pushforward of a slow field `Z` when we control the
  input near the preimage. The comparison shear is frozen at the chosen
  aperture parameter, with `x₀` allowed as much as `E` cells away.

No assumption of periodicity at this interface.
-/
structure Primitive (N E B D R S : ℝ) (o : Op) (W W' : VF) : Prop where
  cost : ∀ {M}, SupLe W M → SupLe W' (B ^ 10 * M)
  outside : ∀ {M L}, SupLe W M →
    ∀ y, ‖y‖ ∈ Icc (0.9 * S) (0.95 * D) →
      (∀ x, ‖x - y‖ ≤ E⁻¹ * S → ‖W x‖ ≤ L) →
      ‖W' y‖ ≤ (1 + E ^ (-0.001 : ℝ)) * L + negligible N * M
  heat : ∀ {r}, o = .heat r →
    ∀ {M L}, SupLe W M →
      ∀ y, ‖y‖ ≤ 1.1 * S →
        (∀ x, ‖x - y‖ ≤ radius N * r → ‖W x‖ ≤ L) →
        ‖W' y - filterK N r W y‖ ≤
          E ^ (-2.99 : ℝ) * L + negligible N * M
  sine : ∀ {s}, o = .sine s →
    ∀ {M L δ}, SupLe W M →
      ∀ y, ‖y‖ ≤ 1.1 * S →
        ∀ x₀, ‖x₀ - y‖ ≤ E →
          ∀ {Z}, ContDiff ℝ ∞ Z →
            (∀ x, ‖x - s.pre (R⁻¹ • x₀) y‖ ≤ E ^ (-0.001 : ℝ) →
              JetBoundAt 2 1 1 Z x L ∧ ‖W x - Z x‖ ≤ δ) →
            ‖W' y - s.push (R⁻¹ • x₀) Z y‖ ≤
              B ^ 10 * δ + E ^ (-2.99 : ℝ) * L + negligible N * M

/-! ## Pure specification -/

/-- Train of primitives, with readout of taper information. -/
structure Train where
  length : ℕ
  pulse : ℕ → Op
  budget : ℝ
  taper : ℝ → Taper

structure StateOK (D : ℝ) (W : VF) : Prop extends Sol W where
  /-- Values can be sampled on a fundamental ball. -/
  sample : ∀ x, ∃ y, ‖y‖ ≤ 0.9 * D ∧ W y = W x

/-- Execution over any subinterval of the train. -/
structure Run (N E D R S : ℝ) (p : Train)
    (l u : ℕ) (W : ℕ → VF) : Prop where
  le : l ≤ u
  bound : u ≤ p.length
  good : ∀ i ∈ Icc l u, StateOK D (W i)
  step : ∀ i ∈ Ico l u,
    Primitive N E p.budget D R S (p.pulse i) (W i) (W (i + 1))

/-- Admissible range of physical scales in cell coordinates.
The upper bound on log E prevents the global error floor
from swamping the calibration error. -/
structure Roomy (N E D R S : ℝ) : Prop where
  left : price N ≤ E
  right : Real.log E ≤ N ^ (0.001 : ℝ)
  aperture : E ^ 2 ≤ R
  outer : R ≤ S
  margin : 4 * S ≤ D

/-- Polynomial control of the train, and stability and cycle
specification for all its possible realizations. -/
structure TrainGood (N : ℝ) (d : Design) (g : R3 → ℝ)
    (C : VF → VF) (p : Train) : Prop where
  length_pos : 0 < p.length
  length_le : p.length ≤ price N
  budget_lb : N ≤ p.budget
  budget_le : p.budget ≤ price N
  pulse : ∀ i, i < p.length → Op.Good p.budget (p.pulse i)
  taper : ∀ R, (p.taper R).Follows R g
  stable : ∀ {E D R S l u W}, Roomy N E D R S → Run N E D R S p l u W →
    ∀ {M}, SupLe (W l) M → SupLe (W u) (price N * M)
  works : ∀ {E D R S W}, Roomy N E D R S → Run N E D R S p 0 p.length W →
    Works N E D S d C (p.taper R) (W 0) (W p.length)

/-! ## A few shared lemmas -/

namespace Nice
variable {d : Design} {W Z : VF} {T U : VF → VF}

theorem id : Nice d id where
  sol := fun h => h
  add _ _ := rfl
  smul _ _ := rfl
  conj _ := rfl
  translate _ _ _ := rfl

theorem comp (ht : Nice d T) (hu : Nice d U) : Nice d (fun W => T (U W)) where
  sol hw := ht.sol (hu.sol hw)
  add hw hz := by rw [hu.add hw hz, ht.add (hu.sol hw) (hu.sol hz)]
  smul hw b := by rw [hu.smul hw, ht.smul (hu.sol hw)]
  conj hw := by rw [hu.conj hw, ht.conj (hu.sol hw)]
  translate hw _ hq := by rw [hu.translate hw hq, ht.translate (hu.sol hw) hq]

theorem sub (ht : Nice d T) (hw : Sol W) (hz : Sol Z) :
    T (W - Z) = T W - T Z := by
  rw [eq_sub_iff_add_eq, ← ht.add (W := W - Z) (hw.sub hz) hz, sub_add_cancel]

end Nice

section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {A B : ℝ} {f : E → F}

theorem Cost.sm (h : Cost B f) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun k =>
    contDiff_iff_contDiffAt.mpr fun x => (h k x).smooth

theorem Cost.mono (hf : Cost A f) (hA : 0 < A) (hab : A ≤ B) : Cost B f :=
  fun k x => ((hf k x).shrink (inv_anti₀ hA hab)).weaken hab

theorem jet_axis {r : ℝ} (i : Fin 3) {g : ℝ → E} {x : R3}
    (hg : JetBoundAt k 2 r g (x i) A) :
    JetBoundAt k 2 r (fun y : R3 => g (y i)) x A := by
  let P : R3 →L[ℝ] ℝ := divgCoeff i
  have hp : ‖P‖ = 1 := le_antisymm (coordDivergence_op.le i) (by
    simpa [P] using P.le_opNorm (unitVec i))
  exact hg.precomp (z := x) P (by rw [hp, one_mul])

end

theorem jet_sin_phase {w r : ℝ} (h : ‖w‖ * r ≤ 1) (φ : ℝ) (k x) :
    JetBoundAt k 2 r (fun y : ℝ => Real.sin (w * y + φ)) x 3 := by
  simp_rw [add_comm _ φ]
  let L := w • ContinuousLinearMap.id ℝ ℝ
  have hsin z : JetBoundAt k 1 1 Real.sin z 3 := by
    refine ⟨Real.contDiff_sin.contDiffAt, ?_⟩
    refine le_trans ?_ ((Real.sum_le_exp_of_nonneg zero_le_one (k + 1)).trans
      Real.exp_one_lt_three.le)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa [jetWeight] using mul_le_of_le_one_right
      (jetWeight_nonneg (σ := 1) (r := 1) (k := i)) (Real.abs_iteratedDeriv_sin_le_one i z)
  exact ((hsin (φ + L x)).mono le_rfl one_le_two le_rfl).pull
    (a := φ) L (by simpa [L, norm_smul] using h)

theorem Sine.Good.disp_jet {B} {s : Sine} (h : s.Good B) (hB : 0 < B)
    (k : ℕ) (p x : R3) :
    JetBoundAt k 2 B⁻¹ (s.disp p) x (3 * B) := by
  have hf : ‖s.freq‖ * B⁻¹ ≤ 1 := by pay [hB, h.freq.1, h.freq.2]
  exact (((jet_axis s.key (jet_sin_phase hf _ _ _)).const_smul (s.mask p)).mul
    (jet_axis s.aux (h.cost k _))).weaken (by pay [hB, (h.mask p).1, (h.mask p).2])

end VorticityPreparation.LocalizedVorticity.Cycle

end

end OAI.MathematicalPhysics.NavierStokes
