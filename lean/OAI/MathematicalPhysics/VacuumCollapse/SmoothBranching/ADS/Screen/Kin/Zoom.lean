module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Cabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic

/-!
# Two presentations of the inner equations

From Lab to Cabin and back. Layout: Lab compact cylinder coordinates,
inner units `m` with constant oblique rotation `Q`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-- A load in lab units on the bulk (contravariant density dual to
the compact metric); screen component and time argument still in
inner units. -/
abbrev Burden := LabTen × (K → Knob)

def cabinMat (Q : KMat 3 3) : KMat 4 4 :=
  Matrix.of <| Fin.cons AxK.dt fun i => ktx 0 ((2 : K)⁻¹ • Q i)

def toLab (m : K) (Q : KMat 3 3) (y : KV 4) : KV 4 :=
  m • (cabinMat Q *ᵥ y)

def toCabin (m : K) (Q : KMat 3 3) (x : KV 4) : KV 4 :=
  m⁻¹ • ((cabinMat Q)⁻¹ *ᵥ x)

/-- Inner metric by pullback in a neutral region. -/
def inner (m : K) (Q : KMat 3 3) (g : LabTen) : Inn := fun y =>
  let x := toLab m Q y
  let C := cabinMat Q
  (kZ x ^ 2)⁻¹ • (Cᵀ * g 0 x * C)

def dome (m : K) (Q : KMat 3 3) (g : LabTen) (a : K → Knob) : Pair :=
  (inner m Q g, a)

/-- Inner conversion for a load. Takes account of both the compact-to-physical
and lab-to-inner transformations, with action scaling m² taken out. -/
def innerF (m : K) (Q : KMat 3 3) (f : LabTen) : Inn := fun y =>
  let x := toLab m Q y
  let C := cabinMat Q
  ((m ^ 2 / 8) * kZ x ^ 2) • (C⁻¹ * f 0 x * C⁻¹ᵀ)

/-- Inverse in the neutral annulus, then cut sharply at outer radius
(input should already vanish before this cutoff). -/
def outerF (m : K) (Q : KMat 3 3) (f : Inn) : LabTen := fun _ x =>
  if AxK.srad x ≤ 2 * m then
    let C := cabinMat Q
    ((m ^ 2 / 8) * kZ x ^ 2)⁻¹ • (C * f (toCabin m Q x) * Cᵀ)
  else 0

def innerB (m : K) (Q : KMat 3 3) (F : Burden) : Pair :=
  (innerF m Q F.1, F.2)

def outerB (m : K) (Q : KMat 3 3) (F : Pair) : Burden :=
  (outerF m Q F.1, F.2)

/-- Pair a residual or load with a variation.

Inner *screen* units contribute a factor m²; the extra 2 is for
integrating over half the time period there. -/
def weigh (m : K) (F h : Burden) : K :=
  bulk (3 / 2 * m) 1 (fun θ x => Ext.EE.pair (F.1 θ x) (h.1 θ x)) +
    2 * m ^ 2 * ∫ᶻ T in 0..(K.pi / m), pair (F.2 T) (h.2 T)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
