module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK

-- internal

/-!
# Extension operator for harbors

Translation-covariant exact CK extension.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d : ℕ}

namespace Harbor

/-- Admissible directions, used to enforce causality in CK extension. -/
@[expose] def dirs (H : Harbor d) : Set (X d) :=
  {v | ∀ i ∈ H.past, v i ≤ 0}

/-- Exact extension (domain local, translation-covariant). See `Extend`. -/
def extend {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (H : Harbor d) (f : X d → F) : X d → F := /-impl-/
  ckExtend H.D H.dirs (H.δ/4) (H.δ/4) f

/-- Choose an aperture no larger than .01. -/
def pastAperture (s : Set (X (d+1))) : ℝ :=
  min 0.01 (sSup {δ | Harbor.Valid ⟨s, δ, some 0⟩} / 2)

/-- Harbor for causal extension, with near-maximal aperture up to .01. -/
@[expose] def bestPast (s : Set (X (d+1))) : Harbor (d+1) :=
  ⟨s, pastAperture s, some 0⟩

@[expose] def shrink (H : Harbor d) (δ : ℝ) : Harbor d :=
  { H with δ := δ }

end Harbor

/-- Alias in the current-sequence setting, as for `K.blur`. -/
abbrev Scale.extend {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (_K : Scale) [Cur] (H : Harbor d) (f : X d → F) : X d → F :=
  H.extend f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
