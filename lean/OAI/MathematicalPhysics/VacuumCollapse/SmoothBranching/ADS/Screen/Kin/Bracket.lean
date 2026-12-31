module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields

/-!
# Bulk and surface residual

In the lab conventions of `Detune.Fields`, but also testing in inner units
on the cabin. This is before adding controls. Bulk residuals are contravariant
densities acting on the compact metric; screen residuals use inner units and
the `pair` pairing. Loads arising this way have to satisfy both divergence
(including in the compact formulation) and surface compatibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

def clean (p : Pilot) (ν : Phase) (m : K) (Q : KMat 3 3)
    (g : LabTen) (a : Dials) : Burden :=
  (res ν g, fun T => msg p (inner m Q g) (a T) T)

def dClean (p : Pilot) (ν : Phase) (m : K) (Q : KMat 3 3)
    (g : LabTen) (a : Dials) (h : LabTen) (b : Dials) : Burden :=
  (linRes ν g h, fun T => dmsg p (inner m Q g) (inner m Q h) (a T) (b T) T)

abbrev fieldShell (m : K) : Set (KV 4) := shell (3 / 2 * m) 1
abbrev cabinShell (m : K) : Set (KV 4) := shell (3 / 2 * m) (2*m)

/-- Agreement as loads or fields. -/
def SameB (m : K) (F F' : Burden) : Prop :=
  (∀ θ x, x ∈ fieldShell m → F.1 θ x = F'.1 θ x) ∧ F.2 = F'.2

/-- Domain and symmetry requirements. -/
structure NeatB (m : K) (F : Burden) : Prop where
  smooth : SmoothT F.1 (fieldShell m)
  symm (θ x) (hx : x ∈ fieldShell m) : (F.1 θ x).IsSymm
  deck : DeckT F.1 (fieldShell m)
  invt : InvtT F.1 (fieldShell m)
  neutral (θ x) (hx : x ∈ cabinShell m) : F.1 θ x = F.1 0 x
  screen : NeatK (K.pi/m) F.2
  evenK : EvenK F.2

/-- Compatibility of a load. This includes two pointwise charges at
the screen. -/
structure Aligned (ν : Phase) (m : K) (Q : KMat 3 3) (g : LabTen) (a : Dials)
    (F : Burden) : Prop where
  div (θ x) (hx : x ∈ fieldShell m) : divB ν g F.1 θ x = 0
  compat : Compat (dome m Q g a) (innerB m Q F)

/-- Pointwise variation of a field or load. -/
def varB (f : K → Burden) : Burden :=
  ((fun θ x => difZ (fun z => (f z).1 θ x) 0 1), varK (fun z => (f z).2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
