module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoTrail
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Basic clamps

A position cutoff for use around marks, and an oriented frequency-direction
mask for use in the normal packet frame. These play the roles of the
cutoffs and clamps of Ck2. Here sharp boundaries in phase space are
appropriate: we apply the masks in a redundant frame already localizing
in position.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code Ultra

def Face.slope (f : Face) (x : V 4) : V 4 :=
  fun i => pd i f.phase x

def Face.stamp (f : Face) : Beam :=
  ⟨f.center, f.slope f.center⟩

def dirErr (k q : V 4) : ℝ :=
  ‖‖k‖⁻¹ • k - ‖q‖⁻¹ • q‖

/-- Plateau through radius `h^p`; supported through twice that. -/
def chi (h p : ℝ) (o x : V 4) : ℝ :=
  ∏ i, Real.smoothTransition (4 - ((x i - o i) / h ^ p)^2)

/-- Positive clamp for a gate face, at aperture `q` (smaller for wider).
Frequencies below a threshold are rejected. -/
def catchFace (h σ : ℝ) (f : Face) (q : ℝ) (b : Beam) : Prop :=
  ‖b.x - f.center‖ ≤ h ^ (0.90 * q * σ) ∧
  dirErr b.k (f.slope f.center) ≤ h ^ (0.20 * q * σ) ∧
  h ^ (-(0.994 + 0.002 * q)) ≤ ‖b.k‖

def inFace [Ribbons] : Hy (Gate → ℤ → Fin 4 → Face) :=
  fun g i j => Ribbons.cut (.arm (.into ⟨g, j⟩)) i

def outFace [Ribbons] : Hy (Gate → ℤ → Face) :=
  fun g i => Ribbons.cut (.arm (.away g)) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
