module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding

-- internal

/-!
# DAC machine prescription

This file isolates the fixed (even Epoch-independent) grating design as well as
scales entering the DAC hardware. The grating implements a localized saturation
polynomial — see DAC.2. Its specification (`Grating.Good`) is realized separately.
We use a holomorphic polynomial with strong saturation on small disks near zero and one.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

@[expose] public section

/-- Fixed, finite Fourier-polynomial recipe for feedback saturation. -/
structure Grating where
  n : ℕ
  n_pos : 0 < n
  power : Fin n → ℕ
  coeff : Fin n → ℂ
  freq : Fin n → X 3
  odd (i) : Odd (power i)
  power_ge (i) : 3 ≤ power i
  coeff_ne (i) : coeff i ≠ 0

instance : Nonempty Grating :=
  ⟨⟨1, Nat.zero_lt_succ _, fun _ => 3, fun _ => 1, fun _ => 0, fun _ => ⟨1, rfl⟩,
    fun _ => le_rfl, fun _ => one_ne_zero⟩⟩

namespace Grating

def phase (g : Grating) (i : Fin g.n) (u : X 3) : ℂ :=
  Complex.exp ((g.freq i ⬝ᵥ u : ℝ) * Complex.I)

def eval (g : Grating) (u : X 3) (z : ℂ) : ℂ :=
  ∑ i, g.phase i u * g.coeff i * z ^ g.power i

def tent (t : ℝ) : ℝ :=
  100 * max (1 - 100 * |t|) 0

/-- Trial bump: mass one and translates form a partition up to normalization. -/
def bump (u : X 3) : ℝ :=
  ∏ j, tent (u j)

/-- Saturation regions for the pre-smoothed signal about an isolated firing
site, in relative coordinates (length normalized by dot width). -/
def Region (u : X 3) : Set ℂ :=
  if ‖u‖ ≤ 0.01 then Metric.closedBall 1 0.01
  else if ‖u‖ ≤ 3 then Metric.closedBall 0 2
  else Metric.closedBall 0 0.01

/-- The designed pointwise feedback fires on an isolated peak, contracting there
and elsewhere. -/
structure Good (g : Grating) : Prop where
  lattice (i) (p : Fin 3 → ℤ) : g.phase i (fun j => 4 * p j) = 1
  peak (u : X 3) (hu : ‖u‖ ≤ 0.01) : ‖g.eval u 1 - bump u‖ ≤ 10 ^ (-8 : ℤ)
  gain (u : X 3) (z z' : ℂ) (hz : z ∈ Region u) (hz' : z' ∈ Region u) :
    ‖g.eval u z - g.eval u z'‖ ≤ 10 ^ (-7 : ℤ) * ‖z - z'‖

end Grating

end

/-- The design; `Grating.good` (in `Kernel`) proves its correctness. -/
public def grating : Grating :=
  Classical.epsilon Grating.Good

@[expose] public section
open scoped Price

variable [Epoch]

/-- Blur cap. -/
@[price_unfold]
def M : ℝ := Ep.m - 3 * Ep.ε

/-- Price factor for decoding at output. -/
def decode : ℋ ℝ := Ep.K.val ^ (4 * Ep.ε)

/-- Dot width. -/
def σ : ℋ ℝ := Ep.K.val ^ (-Ep.m)

/-- Discretization factor. -/
def J : ℋ ℕ := ⌈Ep.K.val ^ (Ep.ε / 8)⌉₊

/-- Site spacing. -/
def H : ℋ ℝ := J * 4 * σ

/-- Tilt frequency. -/
def τ : ℋ ℝ := Real.pi / (2 * J * H)

/-- Mask in physical coordinates of the profile labels. -/
def grate [Cur] (i : Fin grating.n) (x : X 3) : ℂ :=
  grating.phase i (σ⁻¹ • x)

/-- Phase imposed before the blur on the output path. -/
def tilt [Cur] (x : X 3) : ℂ :=
  Complex.exp ((τ * x 0 : ℝ) * Complex.I)

theorem σ_pos [Cur] : 0 < σ :=
  Real.rpow_pos_of_pos Ep.K.pos _

theorem σ_mag : Ep.K.Mag (-Ep.m) σ := Ep.K.pow_mag _

theorem J_pos [Cur] : 0 < J :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos Ep.K.pos _)

theorem H_pos [Cur] : 0 < H :=
  mul_pos (mul_pos (Nat.cast_pos.mpr J_pos) (by norm_num)) σ_pos

theorem J_mag : Ep.K.Mag (Ep.ε / 8) (Nat.cast (R := ℝ) J) := /-impl-/
  Ep.K.ceil_pow_mag (div_nonneg (Epoch.tiny_pos _).le (by norm_num))

theorem H_mag : Ep.K.Mag (Ep.ε / 8 - Ep.m) H := by
  rw [show Ep.ε / 8 - Ep.m = Ep.ε / 8 + 0 + -Ep.m by ring]
  exact (J_mag.mul (Ep.K.const_mag (by norm_num : (4 : ℝ) ≠ 0))).mul σ_mag

theorem τ_mag : Ep.K.Mag (Ep.m - Ep.ε / 4) τ := by
  rw [show Ep.m - Ep.ε / 4 = 0 - (0 + Ep.ε / 8 + (Ep.ε / 8 - Ep.m)) by ring]
  exact (Ep.K.const_mag Real.pi_pos.ne').div
    (((Ep.K.const_mag (by norm_num : (2 : ℝ) ≠ 0)).mul J_mag).mul H_mag)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
