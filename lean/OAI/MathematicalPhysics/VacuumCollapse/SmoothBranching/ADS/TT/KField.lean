module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTKMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Dirac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs

/-!
# Free Weyl waves in zoom calculus

As in `TT.Field`, here over the zoom field K. Global and half-cylinder
chiral fields, with right frame (the cylinder uses bare scalar
component derivatives, as in `Weyl.Dirac`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

def kJet {A : Type} [Sub A] [SMul K A] [Prices A] (f : KESU → A)
    (x : KESU) (i : Fin 4) : A :=
  kEderiv i f x

def kD (χ : KC) (f : KESU → WCart.M3 KC) (x : KESU) : WCart.RHS KC :=
  WCart.dirac χ (f x) (kJet f x)

def kQ (χ : KC) (b : KESU → WCart.RHS KC) (x : KESU) : WCart.V3 KC :=
  WCart.compat χ (b x) (kJet b x)

def kFlipO (p : KS3) : WCart.M3 KC :=
  (-KS3.rotate p⁻¹).map KC.ofK

def kFlipB (b : KESU → WCart.RHS KC) (x : KESU) : WCart.RHS KC :=
  WCart.pullB (kFlipO x.2) (b (KESU.mirror x))

def kPack (f : KESU → WCart.M3 KC) (x : KESU) : WCart.R4 KC :=
  WCart.both KC.I (f x) (kFlip f x)

structure KFree (f : KESU → WCart.M3 KC) : Prop where
  smooth : SmoothZ f Set.univ
  stf : ∀ x, IsSTF (f x)
  dirac : kD KC.I f = 0

/-- Matching across the mirror is imposed only at order zero. -/
structure KHalfFree (p m : KESU → WCart.M3 KC) : Prop where
  smooth_plus : SmoothZ p KESU.half
  smooth_minus : SmoothZ m KESU.half
  stf_plus : ∀ x ∈ KESU.half, IsSTF (p x)
  stf_minus : ∀ x ∈ KESU.half, IsSTF (m x)
  plus : ∀ x ∈ KESU.half, kD KC.I p x = 0
  minus : ∀ x ∈ KESU.half, kD (-KC.I) m x = 0
  matching : ∀ x, KESU.z x = 0 → p x = kFlip m x

/-- Weyl tensor format, half-cylinder free wave. -/
structure KWeakFree (w : KESU → WCart.R4 KC) : Prop where
  smooth : SmoothZ w KESU.half
  isW : ∀ x ∈ KESU.half, WCart.IsW (w x)
  plus : ∀ x ∈ KESU.half, kD KC.I (WCart.chiral KC.I ∘ w) x = 0
  minus : ∀ x ∈ KESU.half, kD (-KC.I) (WCart.chiral (-KC.I) ∘ w) x = 0
  matching : ∀ x, KESU.z x = 0 →
    WCart.chiral KC.I (w x) = kFlip (WCart.chiral (-KC.I) ∘ w) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
