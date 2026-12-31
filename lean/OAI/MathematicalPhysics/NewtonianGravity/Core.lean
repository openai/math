module

public import OAI.MathematicalPhysics.NewtonianGravity.Space

/-!
# N-body space

We use bona fide positions and velocities as coordinates even in the centered problem (then
the phase point belongs to a linear subspace). The type `ι` indexing bodies need not be a
specific finite type.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- Positions or velocities in Cartesian coordinates. -/
abbrev Config (ι : Type) (d : ℕ) := ι → V d

/-- Positions then velocities, in that order. -/
abbrev Phase (ι : Type) (d : ℕ) := Config ι d × Config ι d

/-- Unrestricted for analytic dependence; typically componentwise positive (`Mass.Pos`). -/
abbrev Mass (ι : Type) := ι → ℝ

namespace Mass

variable {ι : Type} (m : Mass ι) {d : ℕ}

def Pos : Prop := ∀ i, 0 < m i

/-- Mass of a set of particles. -/
def weight (s : Finset ι) : ℝ := ∑ i ∈ s, m i

/-- Center of mass of a set of particles (zero if weight zero). -/
def center (s : Finset ι) : Config ι d →L[ℝ] V d :=
  (m.weight s)⁻¹ • ∑ i ∈ s, m i • ContinuousLinearMap.proj i

lemma center_apply (s : Finset ι) (q : Config ι d) :
    m.center s q = (m.weight s)⁻¹ • ∑ i ∈ s, m i • q i := by
  simp [center]

variable [Fintype ι]

/-- Total mass. -/
abbrev total : ℝ := m.weight Finset.univ

/-- Center of mass. -/
abbrev cm : Config ι d →L[ℝ] V d := m.center Finset.univ

end Mass

end OAI.MathematicalPhysics.NewtonianGravity
