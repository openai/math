module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIFGScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDistBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.TreeAPI

/-!
# Diamond fields for the quartic calculation

Results for relating the bulk Ward expression to the flat-chart
tree (ADS qquartic). We take specially constructed external fields,
odd for the projective symmetry, and a compactifiable particular
solution for each internal channel (even), not necessarily with zero
wall trace. The correction to a channel is computed by a wall integral.
See `FGAPI.exchange` for the reciprocity formula that puts this wall
term in Fourier space. Here the free argument can in particular be a
difference between a normalizable solution and a particular solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Filter Set MeasureTheory Matrix
open Plane Ward RSec
open scoped Matrix.Norms.Elementwise ContDiff Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Lens

/-!
We assemble the two sheets Ω > 0 and Ω < 0, using positive scale
and the radial-first flat coordinate convention of `Tree.Plane`.
`frame` below takes disk coordinate components to compact flat-frame
components (positive scale times derivative of `coord`).
The formula in `Linked` is required even outside the physical domain.
-/

def cm {n : ℕ} (J : Mat n n) : CM n :=
  J.map Complex.ofReal

def tilt {n : ℕ} (J : Mat n n) (A : CM n) : CM n :=
  (cm J)ᵀ * A * cm J

def scale (x : V 4) := |Dia.dscale x|
def lap (x : V 4) : Bool := Dia.dscale x < 0

def rotor : Mat 4 4 :=
  (1 : Mat 4 4).submatrix (finRotate 4).symm id

def turn (b : Bool) :=
  if b then rotor * Dia.mirror else rotor

def coord (x : V 4) :=
  turn (lap x) *ᵥ Dia.dcoord x

def frame (x : V 4) :=
  negate (lap x) (turn (lap x) * Dia.dlor x)

def sign (odd : Bool) (x : V 4) : ℂ :=
  negate (odd && lap x) 1

end Lens

open Lens

/-- A disk field and its flat realization; `true` for odd fields. -/
structure Linked (odd : Bool) (h : Field4) (H : TDisk) : Prop where
  smooth : ContDiff ℝ ∞ h
  symm (X) : (h X).IsSymm
  smooth_disk : ContDiff ℝ ∞ H
  chart (x) (hx : Dia.dscale x ≠ 0) :
    H x = sign odd x • tilt (frame x) (h (coord x))

/-- Fourier convention for a flat wall value (unscaled, positive phase). -/
def fWall (a : V 3 → CM 3) (Y : V 3) : CM 3 :=
  ∫ p, cis (p ⬝ᵥ Y) • a p

def wallOf (H : TDisk) (a : V 3 → CM 3) : Prop :=
  ∀ p, 0 < Dia.wallScale p →
    wall H p = tilt (Dia.wallLor p) (fWall a (Dia.wallMap p))

def upper : Set (V 4) := {X | 0 < r X}

def flatO (h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ : Field4) (X : V 4) : ℂ :=
  ((r X : ℂ) ^ 4)⁻¹ * cubicDensity h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ X

/-- Compactification and exchange lemmas. -/
class FGAPI : Prop where
  incoming {a} (ha : Test {x | rad x ≠ 0} a) :
    ∃ H, Matches a H ∧ Linked true (packet false a) H
  outgoing {a} (ha : Test {x | rad x ≠ 0} a) :
    ∃ H, OutMatch a H ∧ Linked true (packet true a) H

  fast {h : Field4} {a}
      (hh : Rapid h) (hs : ∀ X, (h X).IsSymm) (ht : ∀ X i, h X 0 i = 0)
      (he : ∀ u Y, h (pt (-u) Y) = h (pt u Y))
      (hf : ∀ Y, h (pt 0 Y) = embed (fWall a Y)) :
    ∃ H, Gentle H ∧ PEven H ∧ corner H = 0 ∧ Linked false h H ∧ wallOf H a

  solve {h k p H K P}
      (hh : Linked true h H) (hk : Linked true k K) (hp : Linked false p P)
      (hs : ∀ X ∈ upper, WAction.dS r 1 Plane.bg p X + WAction.d2S r 1 Plane.bg h k X = 0) :
    PairEq H K P

  volume {h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ H₁ H₂ H₃ H₄ P₁₂ P₁₃ P₂₃}
      (l₁ : Linked true h₁ H₁) (l₂ : Linked true h₂ H₂)
      (l₃ : Linked true h₃ H₃) (l₄ : Linked true h₄ H₄)
      (l₁₂ : Linked false p₁₂ P₁₂) (l₁₃ : Linked false p₁₃ P₁₃) (l₂₃ : Linked false p₂₃ P₂₃)
      (hi : IntegrableOn (vote H₄ (obstruction H₁ H₂ H₃ P₁₂ P₁₃ P₂₃)) Dia.slab) :
    IntegrableOn (flatO h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃) upper ∧
    tally H₁ H₂ H₃ H₄ P₁₂ P₁₃ P₂₃ =
      2 * ∫ X in upper, flatO h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ X

  wallOf_gap {U P a} (hw : wallOf U a) (hP : Normal P) :
    wallOf (P - U) (-a)

  integrable_response {a b : V 3 → CM 3} (ha : Test {p | p ≠ 0} a) (hb : Continuous b) :
    Integrable (fun p => dot (b p) (response p (a (-p))))

  exchange {a b : V 3 → CM 3} {H T}
      (ha : Test {p | p ≠ 0} a) (hb : Test {p | p ≠ 0} b)
      (hs : ∀ p, (a p).IsSymm)
      (hH : Gentle H) (eH : PEven H) (hF : Free H) (wH : wallOf H b)
      (hT : Gentle T) (eT : PEven T) (wT : wallOf T a) :
    (∫ x, charge (corner H) (wall T) x ∂Dia.wallVol) =
      (2 * (2 * (π : ℂ)) ^ 3 / 3) * ∫ p, dot (b p) (response p (a (-p)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
