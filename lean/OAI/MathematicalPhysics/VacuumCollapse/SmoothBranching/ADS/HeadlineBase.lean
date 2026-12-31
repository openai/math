module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase

/-!
# Marked evolutions: notation

Package a marked reflecting spacetime and a parametrized initial slice.
An evolution will be represented by a `Universe` satisfying `Universe.MG`.
We also use these records to package extensions, etc.

For quantitative comparison to a reference spacetime over long early-time
intervals we use regular slab gauges respecting the marking. In particular
on the spatial ball the defining function is always `defZ`. This allows us
to specify agreement in smooth initial norms and the time, energy, and
length scales of interest. See paper, "The marked problem and the last cut".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

/-- Ambient coordinates, fields, region and initial slice. -/
structure Universe where
  M : Mfd 4
  W : Wall M
  U : Set M
  σ : V 3 → M

namespace Universe
variable (X : Universe)

/-- Compactified metric. -/
abbrev h := X.W.h

/-- Defining function. -/
abbrev Ω := X.W.Ω

/-- Physical metric. -/
abbrev g := X.W.g

abbrev phys := interior X.U

/-- Physical spacetime as a region. -/
def physical : Region := ⟨_, X.g, X.phys⟩

/-- Conformal boundary ("wall"), in ambient coordinates. -/
abbrev face := X.W.face X.U

abbrev mark := X.W.mark

/-- Wall, in marked cylinder coordinates. -/
abbrev dom := X.W.dom X.U

/-- Cauchy slice, including the boundary sphere. -/
abbrev initial := X.σ '' disk

abbrev data := X.W.data X.σ

/-- Smooth reflecting Cauchy development with marking. -/
abbrev Dev := X.W.Dev X.U X.σ

/-- Greatest reflecting Cauchy development. -/
abbrev MG := X.W.MG X.U X.σ

/-- Initial future including the slice and the wall. -/
abbrev future := X.h.future X.U X.initial

/-- Events (including wall events) with causal access to the wall. -/
abbrev visible := X.h.past X.U X.face

end Universe

/-- Closed slab of the early-time comparison (coordinates of `Rep`). -/
def earlySlab (T₀ : ℝ) : Set (V 4) := {p ∈ tube | p 0 ∈ Icc 0 T₀}

/-- Timelike threading with dynamical time coordinate temporal. -/
structure Rep.Thread (a : Rep) (D : Set (V 4)) : Prop where
  spacelike : ∀ (t : ℝ) (x : V 3), tx t x ∈ D →
    (a.wall.h.first (flat 3) (tx t) x).PosDef
  time : ∀ p ∈ D, a.wall.h.time p (tx 1 0)

/-- Regular slab gauge. We ask for coordinates through all
edges with respect to time (margin). -/
structure Universe.Match (X : Universe) (T₀ : ℝ) (a : Rep) : Prop where
  slab : ∃ D, earlySlab T₀ ⊆ D ∧ a.Thread D ∧ a.wall.Good ∞ D ∧
    ∃ f, a.wall.Emb X.W ∞ D X.U f ∧ EqOn (f ∘ tx 0) X.σ disk

/-- A common reference spacetime, gauge, time and length scales.
The energy is defined separately in terms of charges of the reference. -/
structure Scale where
  ref : Universe
  a : Rep
  T : ℝ
  T₀ : ℝ
  m : ℝ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
