module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Graviton in zoom calculus

Same Weyl, oscillator and wall conventions as in `TT.Mode`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra ZoomCalc Matrix

variable [Zoom]

local notation "Osc" => (Fin 4 → K) → KC
local notation "Ten" => Matrix (Fin 3) (Fin 3) KC

/-- Graviton field of an oscillator function in zoom calculus.
Specified by transfer on representatives which are rapid with
moderate seminorms. -/
def kGraviton (a : Osc) : KESU → Ten :=
  Classical.epsilon fun f =>
    ∀ x : Hy GravOsc, Ev (Rapid x) → (∀ n, Moderate (spn n x)) →
      ModelsOn a x Set.univ → ModelsOn f (graviton x) Set.univ

namespace TT

def kMirrorPoint (q : KS3) (A : Ten) : Ten :=
  let R := (-KS3.rotate q⁻¹).map KC.ofK
  Rᵀ * A * R

def kFlip (f : KESU → Ten) (x : KESU) : Ten :=
  kMirrorPoint x.2 (f (KESU.mirror x))

def kTrace (f : KESU → Ten) (w : KCyl) : Ten :=
  (2/3 : KC) • atf w.2.val (f (w.1, KS3.equator w.2))

end TT

namespace Grav

def kPolar (a b : Osc) (x : KESU) : Ten :=
  kGraviton a x + (TT.kFlip (kGraviton b) x).map (starRingEnd KC)

def kWall (a : Osc) : KCyl → Ten :=
  TT.kTrace (kGraviton a)

def kWallReal (a : Osc) (x : KCyl) : Matrix (Fin 3) (Fin 3) K :=
  (2 : K) • (kWall a x).map KC.re

end Grav

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
