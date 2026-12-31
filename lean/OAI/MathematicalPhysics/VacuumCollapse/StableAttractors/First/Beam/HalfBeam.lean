module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovBasic

/-!
# Half-wave beam conventions and quantization

The beam is built on a torus with spacetime coordinates `z`, spatial
semiclassical frequency `η`. We write ε for inverse frequency scale.
`Polar` indexes a Parseval frame of physical polarizations, avoiding any
bundle trivialization issue. `Slot M` indexes spatial frequencies and
polarizations. Amplitudes are left symbols on spacetime × spatial frequency
(`Phase`). The generator `gen` is skew-Hermitian so as to get exactly
unitary evolution on Euclidean space with labels `Slot M`.

Products involving a slot matrix can be written directly as sums over
the finite labels. The first matrix index is the *input*.

also for departures from [V] D1.2–4.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

open Torus
open scoped ComplexConjugate

/-- Frequency box. -/
def box (M : ℕ) : Finset (Z 3) := Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))

/-- Half-wave state label. -/
abbrev Slot (M : ℕ) := (box M) × Polar

abbrev Phase := X 4 × X 3

/-- Type of time-dependent matrices (indices: input, output). -/
abbrev Gen (M : ℕ) := ℝ → Slot M → Slot M → ℂ

variable {M : ℕ} {E : Type}

def k (i : Slot M) : Z 3 := i.1

def η (ε : ℝ) (i : Slot M) : X 3 := ε • lat (k i)

def phase (i : Slot M) (z : X 4) : ℂ := wave (lat (k i)) z.tail

section
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- A left symbol as a synthesis row. -/
def row (ε : ℝ) (b : Phase → Polar → E) (i : Slot M) (z : X 4) : E :=
  phase i z • b (z, η ε i) i.2

/-- Formal normalized derivative acting on a synthesis row,
assuming the half-wave state evolves by `g`. Cylinder coordinates.
Compare `stamp` for the jets we need in punctured coordinates (`Cylinder`). -/
def step (ε : ℝ) (g : Gen M) (a : Fin 4) (b : Slot M → X 4 → E)
    (i : Slot M) (z : X 4) : E :=
  ε • (pd a (b i) z +
    if a = 0 then ∑ j, g (z 0) i j • b j z else 0)

def jet (ε : ℝ) (g : Gen M) : List (Fin 4) → (Slot M → X 4 → E) → (Slot M → X 4 → E)
  | [], b => b
  | a :: w, b => step ε g a (jet ε g w b)

end

/-- Spatial Fourier analysis of an operator row at time `t`. -/
def spatial (b : Slot M → X 4 → Polar → ℂ) : Gen M :=
  fun t i j => fc (fun x => b i (X.cons t x) j.2) (k j)

def skew (g : Gen M) : Gen M :=
  fun t i j => (g t i j - conj (g t j i)) / 2

/-- Symbol used to define the generator. -/
def raw (ε : ℝ) (h : Phase → ℝ) (r : Phase → Polar → Polar → ℝ)
    (v : Phase) (i j : Polar) : ℂ :=
  (if i = j then -Complex.I / ε * h v else 0) + r v i j

/-- Finite skew-adjoint generator, by antisymmetrization of a left PDO. -/
def gen (ε : ℝ) (h : Phase → ℝ) (r : Phase → Polar → Polar → ℝ) : Gen M :=
  skew (spatial (row ε (raw ε h r)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
