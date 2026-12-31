module

public import OAI.MathematicalPhysics.NewtonianGravity.Core

/-!
# Mass-orthonormal Jacobi coordinates

Shared definitions, especially for Paper I §2, exclusion arguments; Paper II §2.1;
cluster and slit estimates throughout.

* `Mode ι`: an ordered pair of disjoint nonempty clusters of body labels.
* `a.disp m`: displacement, right center minus left center, in physical units.
* `a.read m`: Jacobi vector = displacement times square-root of reduced mass `a.red m`.
  Applies to positions **and** velocities; those velocities are canonical momenta.
* `Jacobi ι κ`: full frame (mergers indexed by κ). For coordinates use
  `j.read m`, `j.write m` on centered phase space, or `j.encode m`, `j.decode m`
  on laboratory phase space, adding the conjugate center pair.
  `Jacobi.coords` (elsewhere) bundles the latter maps into a linear equiv when masses > 0.
* `Modes κ d`: phase space in Jacobi coordinates, one conjugate pair per κ.
  Center pair not included.

Definitions requiring masses are total even off the physical locus; lemmas assume
`m.Pos` as appropriate.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- Ordered merge of two clusters (orientation: right minus left). -/
@[ext]
structure Mode (ι : Type) where
  left : Finset ι
  right : Finset ι
  left_nonempty : left.Nonempty
  right_nonempty : right.Nonempty
  disjoint : Disjoint left right

variable {ι κ : Type} {d : ℕ}

open ContinuousLinearMap

namespace Mode

/-- Mode for an ordered pair of labels. -/
def pair (i j : ι) (h : i ≠ j) : Mode ι where
  left := {i}
  right := {j}
  left_nonempty := Finset.singleton_nonempty i
  right_nonempty := Finset.singleton_nonempty j
  disjoint := Finset.disjoint_singleton_left.mpr (mt Finset.mem_singleton.mp h)

variable (a b : Mode ι)

/-- Reverse orientation. -/
def flip : Mode ι :=
  ⟨a.right, a.left, a.right_nonempty, a.left_nonempty, a.disjoint.symm⟩

/-- Merged cluster. -/
def support [DecidableEq ι] : Finset ι := a.left ∪ a.right

section
variable [DecidableEq ι]

/-- Strict descendant condition. -/
def Below : Prop := a.support ⊆ b.left ∨ a.support ⊆ b.right

/-- Compatibility for distinct nodes of a merge tree. -/
def Compat : Prop :=
  a.Below b ∨ b.Below a ∨ Disjoint a.support b.support

instance : Decidable (a.Below b) := inferInstanceAs (Decidable (_ ∨ _))
instance : Decidable (a.Compat b) := inferInstanceAs (Decidable (_ ∨ _))
end

variable [Fintype ι]

/-- Reduced mass. -/
def red (m : Mass ι) : ℝ :=
  m.weight a.left * m.weight a.right / (m.weight a.left + m.weight a.right)

/-- Vector between cluster centers (right minus left), physical units. -/
def disp (m : Mass ι) : Config ι d →L[ℝ] V d :=
  m.center a.right - m.center a.left

/-- Read the mass-orthonormal mode. -/
def read (m : Mass ι) : Config ι d →L[ℝ] V d :=
  Real.sqrt (a.red m) • a.disp m

/-- Particle displacement coefficient per unit of mode vector.
The displacement is constant on each cluster and has total weighted sum zero. -/
def coeff (m : Mass ι) (i : ι) : ℝ := by
  classical
  exact Real.sqrt (a.red m) *
    ((if i ∈ a.right then (m.weight a.right)⁻¹ else 0) -
      (if i ∈ a.left then (m.weight a.left)⁻¹ else 0))

/-- Inject one mass-orthonormal mode. -/
def write (m : Mass ι) : V d →L[ℝ] Config ι d :=
  pi fun i => a.coeff m i • ContinuousLinearMap.id ℝ _

/-- Read position and velocity. -/
def readPair (m : Mass ι) : Phase ι d →L[ℝ] (V d × V d) :=
  prodMap (a.read m) (a.read m)

/-- Inject position and velocity. -/
def writePair (m : Mass ι) : (V d × V d) →L[ℝ] Phase ι d :=
  prodMap (a.write m) (a.write m)

end Mode

/-- An array of mode pairs. -/
abbrev Modes (κ : Type) (d : ℕ) := κ → V d × V d

/-- A full Jacobi system, specified by the modes and a simple pairwise test.
Informally a binary merge tree, with κ indexing internal nodes. -/
@[ext]
structure Jacobi (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  mode : κ → Mode ι
  pairwise : Pairwise fun k l => (mode k).Compat (mode l)
  card : Fintype.card κ + 1 = Fintype.card ι

namespace Jacobi

variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (j : Jacobi ι κ)

/-- Relative modes. -/
def read (m : Mass ι) : Phase ι d →L[ℝ] Modes κ d :=
  pi fun k => (j.mode k).readPair m

/-- Centered state from modes. -/
def write (m : Mass ι) : Modes κ d →L[ℝ] Phase ι d :=
  ∑ k, ((j.mode k).writePair m).comp (proj k)

end Jacobi
end OAI.MathematicalPhysics.NewtonianGravity
