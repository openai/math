module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentTone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrushKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ForceDefs

/-!
# Pull to centered coordinates

In addition to single-field estimates and equations, pulls the burst
equation in a squarefree algebra. Used in verifying `OnShell` for all
print pixels.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

variable [Epoch]

/-- Burst for the shell property, even before imposing pixel optics etc.
Matches the pixel `inkBurst` definitionally (with internal bodies).
-/
def siteBurst [Cur] (c : Tint) (n : ℤ) (s : Spot) (sign : Bool) (v : Low) : Burst where
  b := printBase c.sender n v.lf
  wave r := centerCT c.sender n (brushWave v s n sign r)
  force := tone c.sender n v s sign

class Recenter : Prop where
  pull_P (a : ℋ Bool) (n : ℋ ℤ) {x : ℋ (X 4)} (hx : World x)
      {l : ℋ LF} (hl : LFGood z 1.008 l)
      {u : ℋ CT} (hu : Ev (CAt 2 u (fromPrint a n x))) :
    Ev (centerCT a n (ShortWave.P ((frozen l).eWave (metric l)) u) x =
      ShortWave.P (printBase a n l).p (centerCT a n u) x)
  linC (a : ℋ Bool) (n : ℋ ℤ) {x : ℋ (X 4)} (hx : World x)
      {l : ℋ LF} (hl : LFGood z 1.008 l)
      {u : ℋ CT} (hu : Ev (CAt 2 u (fromPrint a n x)))
      {d : ℝ} (cost : K.Bd d ((frozen l).linCℂ (metric l) u (fromPrint a n x))) :
    K.Bd d ((printBase a n l).frozen.linCℂ (printBase a n l).g (centerCT a n u) x)
  shell {c : Tint} {s : ℋ Spot} (hs : Spot.Ready c s)
      {A : ℋ (Bool → FlashAtom)} (ha : Ev (∀ b, s.atoms b = {A b}))
      {v : ℋ Low} (hv : Low.Good v) (n : ℋ ℤ) (sign : ℋ Bool)
      (law : BrushLaw c s A v n sign)
      {x : ℋ (X 4)} (hx : World x) :
    Burst.OnShell (siteBurst c n s sign v) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
