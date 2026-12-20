module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh)

/-- Loss for an integral map of bundles: degree cost to saturate its image. -/
def loss (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

/-- Loss between rational cuts (X in source, Y in target).
Loss of the map from X to quotient by Y. -/
def cutLoss (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y)
    + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y

/-- Generically invertible integral map of bundles. -/
structure Isogeny (A B : W.C.Ob) (f : W.C.Arr) : Prop where
  source : W.Bundle A
  target : W.Bundle B
  on : f :ₒ A ⟶ B
  generic : (W.η.arr f).Iso

namespace Place
variable {W} (v : W.Place)

/-- Rank defect in reduction at nonnegative duration h. Includes place weight. -/
def defect (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f) - W.charge (v.redArr h f).im

/-- Rank defect in reduction between cuts (where specialization is meaningful). -/
def cutDefect (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
