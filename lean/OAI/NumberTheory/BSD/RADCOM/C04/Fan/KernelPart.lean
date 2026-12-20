module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# Direct decompositions by kernels

In particular the grid decomposition: each axis gives a
direct decomposition; in a compatible family this also holds
for joint cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {L ι G : Type*} [Lattice L] [Finite G]

/-- Meet of kernels for selected labels. -/
def kerSet (hi : L) (x : G → L) (s : Set G) : L :=
  fmeet hi (Set.toFinite s).toFinset x

/-- Partition: kernels are exactly independent, jointly faithful.
In a modular lattice this is equivalently (membership plus) the map `kerSet` is a lattice
anti-homomorphism preserving endpoints. -/
structure KernelPart (lo hi : L) (x : G → L) : Prop where
  le : lo ≤ hi
  mem (g) : x g ∈ Set.Icc lo hi
  univ : kerSet hi x Set.univ = lo
  sup (g) : x g ⊔ kerSet hi x {g}ᶜ = hi

/-- Stability under the direct decomposition. -/
structure KerStable (lo hi : L) (x : G → L) (u : L) : Prop where
  mem : u ∈ Set.Icc lo hi
  splits (g) : SplitsAt (x g) (kerSet hi x {g}ᶜ) u

/-- Compatible family. -/
structure KernelPartFam (lo hi : L) (s : Set ι) (x : ι → G → L) : Prop where
  le : lo ≤ hi
  part {i} : i ∈ s → KernelPart lo hi (x i)
  stable {i j} : i ∈ s → j ∈ s → i ≠ j → ∀ g, KerStable lo hi (x i) (x j g)

/-- Kernel for a cell: join across axes. -/
def cellKer (lo : L) (x : ι → G → L) (s : Finset ι) (g : s → G) : L :=
  fjoin lo s.attach (fun i => x i (g i))

end OAI.NumberTheory.BSD.RADCOM
