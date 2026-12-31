module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIFill

/-!
# Implantation in a ball

Contract for the constraint solves in `FillAPI`: the localized
patch, and the implantation step in the fill of a seed. For the latter
we take as input a family of annular data with particular leading tails.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix CEFE Ultra Overlay
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Furnace

/-- First variation of annular data. -/
def tail (p : V 4) : Data := fun y =>
  let r := rad y
  let n := dir y
  let Y := sp p ⨯₃ y
  let N := vecMulVec n n
  let S := vecMulVec n Y + vecMulVec Y n
  ((p 0 / r) • N - (1 / r ^ 3) • S,
    (p 0 / r ^ 2) • ((1 : Mat 3 3) - (2 : ℝ) • N) + (1.5 / r ^ 4) • S)

def ring (a c : ℝ) : Set (V 3) := {y | rad y ∈ Icc a c}

def disk (c : ℝ) : Set (V 3) := {y | rad y ≤ c}

structure Sound (d : Data) (y : V 3) : Prop where
  cd : ContDiffAt ℝ ∞ d y
  vac : d.VacAtΛ 0 y
  even : d (-y) = d y

/-- Family on annulus a through c; desired matching on b through c. -/
structure Input (a b c : ℝ) (σ : Hy ℝ) (f : Hy (Tap → Data)) : Prop where
  inner : 1.5 < a
  ab : a < b
  bc : b < c
  outer : c < 2
  pos : Ev (0 < σ)
  tiny : σ ≺ 1
  runs : Ev (Runs f (ring a c))
  sound : Ev (∀ᶠ y in 𝓝ˢ (ring a c), ∀ p, Sound (f p) y)
  close (p : Hy Tap) (y : Hy (V 3)) : Ev (y ∈ ring a c) →
    AllJetAt .base σ (f p - Data.euclidean) y
  lead {p₀ : V 4} {y₀ : V 3} {p : Hy Tap} {y : Hy (V 3)} :
    Ev (y ∈ ring a c) → Near (𝓝 p₀) p.val → Near (𝓝 y₀) y →
      Near (𝓝 (tail p₀ y₀)) (σ⁻¹ • (f p y - Data.euclidean y))

def Pins (d : Data) : Prop :=
  ∃ s : Set (V 3), IsOpen s ∧ s.Nonempty ∧ s ⊆ disk 1 ∧
    ∀ z, Constraint.AdjKernel 0 d z s → EqOn z 0 s

structure Output (b c : ℝ) (σ : Hy ℝ) (f d : Hy Data) : Prop where
  sound : Ev (∀ᶠ y in 𝓝ˢ (disk c), Sound d y)
  pins : Ev (Pins d)
  agrees : Ev (EqOn d f (ring b c))
  close (y : Hy (V 3)) : Ev (y ∈ disk c) →
    JetAt .base 3200 σ (d - Data.euclidean) y
  bounded (y : Hy (V 3)) : Ev (y ∈ disk c) →
    AllJetAt .base 1 d y

end Furnace

class FurnaceAPI : Prop where
  patch {w : V 4 → Raw}
      {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
      [Nonempty P]
      {D : Deck} {B : Hy Basin} {σ T κ : Hy ℝ} {z : Hy (P → V 4 → Raw)} {r : ℝ}
      (hw : Bolt w) (hz : Ink D B σ T κ z)
      (hp : Patchable D B σ κ z r w) :
    PatchStep D B σ T κ z r
  implant {a b c σ f} (h : Furnace.Input a b c σ f) :
    ∃ (p : Hy Tap) (d : Hy Data), Furnace.Output b c σ (f p) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
