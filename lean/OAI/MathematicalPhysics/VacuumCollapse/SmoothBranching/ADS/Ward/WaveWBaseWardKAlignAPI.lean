module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFreeArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge

/-!
# Alignment with canonical representatives

We align the first two metric perturbations of a regular detuned family
with canonical representatives coming from `SecMetric`. The discrepancy
is gauge, here expressed using pullback by a polynomial family of maps
starting at the identity, supported away from the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Pack Wave Wave.Lab Ultra
open scoped Matrix

section
variable [Zoom]

def slide (X Y : KV 4 → KV 4) (a : K) (y : KV 4) : KV 4 :=
  y + a • X y + a^2 • Y y

/-- Conformal ratio convention for maps equal to identity near the wall. -/
def slideRatio (φ : KV 4 → KV 4) (y : KV 4) : K :=
  if kZ y = 0 then 1 else kZ y / kZ (φ y)

def pullK (φ : KV 4 → KV 4) (g : FG.Disk K K) : FG.Disk K K :=
  fun y => slideRatio φ y ^ 2 • ((Cal.Jac φ y)ᵀ * g (φ y) * Cal.Jac φ y)

def alignedK (X Y : KV 4 → KV 4) (h j : FG.Disk K K) (a : K) : FG.Disk K K :=
  pullK (slide X Y a) (kBg + a • h + (a^2 / 2) • j)

structure MedPairK [SecMetric] (p : ℝ) (x : WallOsc) (h j : FG.Disk K K) : Prop where
  reg1 : RegularZ p h Set.univ
  reg2 : RegularZ p j Set.univ
  price1 : Price (-p) h
  price2 : Price (-p) j
  models1 {a : Hy GravOsc} : RapLift x a → Ev (Grav.State a) →
    ModelsOn h (fun y => (med1 (a, star a) y).map Complex.re) Set.univ
  models2 {a : Hy GravOsc} : RapLift x a → Ev (Grav.State a) →
    ModelsOn j (fun y => (med2 (a, star a) (a, star a) y).map Complex.re) Set.univ

end

structure Warp [Request] [Design] [Block] [Loom] (p : ℝ) (X : TField (KV 4)) : Prop where
  regular : RegularZ p (Function.uncurry X) Set.univ
  price : Price (-p) X
  per : PerT X Set.univ
  compact (θ y) : kZ y ≤ mon p → X θ y = 0
  invert (θ y) : X θ (mirDisk *ᵥ y) = mirDisk *ᵥ X θ y

class AlignTheory [OptNorm] [SecMetric] [Request] [Design] [Block] [Loom] : Prop where
  align {p σ x g} : FreeArc p σ x g →
    ∃ X Y, Warp (10^60*p) X ∧ Warp (10^60*p) Y ∧
      ∀ θ, ∃ h j, MedPairK (10^60*p) (x θ) h j ∧
        ∀ y ∈ kTube,
          first g θ y = Cal.coeffM 1 (fun a => alignedK (X θ) (Y θ) h j a y) 0 ∧
          second σ g θ y = Cal.coeffM 2 (fun a => alignedK (X θ) (Y θ) h j a y) 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
