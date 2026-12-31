module


public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Fortifying the far tile
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

open SmoothBranching.Far Set Filter
open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open SmoothBranching.Middle

@[expose] public section
open SmoothBranching

namespace Fort

def point (a : ℝ) (j : ℝ) (x : V 4) : V 4 :=
  tx (a + j * (x 0 - a)) (sp x)

def reflect (a : ℝ) (h : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  (6 : ℝ) • h (point a (-1) x) -
  (8 : ℝ) • h (point a (-2) x) +
  (3 : ℝ) • h (point a (-3) x)

def extend (G : ℝ) (h : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  if x 0 < 0 then reflect 0 h x
  else if G < x 0 then reflect G h x
  else h x

def project (x : V 4) (m : Mat 4 4) : Mat 4 4 :=
  m + (bil m⁻¹ (dy x) (dy x) / bil m⁻¹ (dt x) (dy x) ^ 2) • Matrix.vecMulVec (dt x) (dt x)

end Fort
open Fort

/-- A two-sided, more regular DN extension with a common convergence collar.
Only its values on the closed far tile are geometrically significant. -/
def fort (G : ℝ) (h : V 4 → Mat 4 4) : Lor (flat 4) where
  cone x := Far.cone (project x (extend G (hExt h) x)) x

/-- Face labels in log optical time. -/
def facePos (h : V 4 → Mat 4 4) (p : ℝ × sph 2) : V 3 :=
  sp (skyCart h (1 - Real.exp (-p.1), p.2))

/-- The Box for any seed set, given a strip on a base. -/
def fortified (B : Middle.Base) (h : V 4 → Mat 4 4) (seeds : Set (V 3)) : Box where
  G := B.G
  last := B.last
  g := fort B.G h
  label := facePos h
  seeds := seeds

structure FortGood (B : Middle.Base) (h : V 4 → Mat 4 4) : Prop where
  regular (seeds) : (fortified B h seeds).Regular
  agree : EqOn (fort B.G h).cone (farLor h).cone (Far.core B.G B.last)

section
variable [Deck]

class FortRef : Prop where
  good : FortGood Deck.ref Deck.ref.h
  face {p : ℝ × sph 2} : p.1 ≤ Deck.ref.last →
    facePos Deck.ref.h p = Real.exp (-p.1) • sph.incl p.2
end

section
variable [Deck] [Fars]
local notation "B" => Deck.ref
local notation "F" => Fars.h

class FortRun : Prop where
  good : ∀ᶠ n in atTop, FortGood B (F n)
  tends : TendsCOn 0 atTop (fun n => (fort (B).G (F n)).mat) (fort (B).G (B).h).mat
    (Far.core (B).G (B).last)
  phys : TendsCOn 2 atTop (fun n => (fort (B).G (F n)).mat) (fort (B).G (B).h).mat
    {x ∈ Far.core (B).G (B).last | 0 < x 0}
  domain {x} : x ∈ Far.core (B).G (B).last → ∀ᶠ p : ℕ × V 4 in atTop ×ˢ 𝓝 x,
    ∀ seeds, p.2 ∈ (fortified B (F p.1) seeds).domain
  face {q : ℝ × sph 2} : q.1 ≤ (B).last →
    Tendsto (fun p : ℕ × (ℝ × sph 2) => facePos (F p.1) p.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (facePos (B).h q))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut
