module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation
public import Mathlib.Analysis.Complex.Basic

/-!
# Common base metric and chart reset types near emission

Coordinates: centered aligned patch, outgoing slice time 0.
A `Base` also models first variations (componentwise).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open ER

/-- Low geometry on the emission patch. The factor `s` relates the packed
rescaled metric `g` to the physical metric by `phys = s * g`. -/
structure Base where
  g : TenF
  a : AuxF
  s : ScalF
  lam : ScalF := 0
  f : TenF := 0

instance : Zero Base := ⟨⟨0, 0, 0, 0, 0⟩⟩

abbrev Bundle := (Ten ℝ × Aux ℝ) × ℝ × ℝ × Ten ℝ
def Base.pack (b : Base) (x : X 4) : Bundle :=
  ((b.g x, b.a x), b.s x, b.lam x, b.f x)

def Base.ofPack (p : X 4 → Bundle) : Base where
  g x := (p x).1.1
  a x := (p x).1.2
  s x := (p x).2.1
  lam x := (p x).2.2.1
  f x := (p x).2.2.2

def Base.phys (b : Base) (x : X 4) : Mat 4 := b.s x • tensor b.g x
def Base.dPhys (b δ : Base) (x : X 4) : Mat 4 :=
  b.s x • tensor δ.g x + δ.s x • tensor b.g x

def Base.frozen (b : Base) : Frozen where
  a := b.a
  lam := b.lam
  f := b.f

/-- Infinitesimal pullback and constant scaling on physical metrics:
`δG ↦ δG + lie_v G + d • G`. -/
structure GFix where
  v : VecF
  d : ℝ

instance : Zero GFix := ⟨⟨0, 0⟩⟩

/-- Extra term added to the variation of any real metric field when
using this pullback/scale and freezing the rescaling factor. -/
def GFix.act (c : GFix) (b δ : Base) (h : TenF) (x : X 4) : Ten ℝ :=
  b.frozen.J h c.v x + (c.d + δ.s x / b.s x) • h x

/-- Complex extension via real/imaginary fields. -/
def GFix.actC (c : GFix) (b δ : Base) (h : X 4 → Ten ℂ)
    (x : X 4) (i : IdS) : ℂ :=
  ⟨c.act b δ (fun y j => (h y j).re) x i,
    c.act b δ (fun y j => (h y j).im) x i⟩

/-- Transformed low variation, rescaled metric component. -/
def GFix.metric (c : GFix) (b δ : Base) : TenF :=
  δ.g + c.act b δ b.g

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
