module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

/-!
# Place reduction on a pencil module

Shifting and reduction on values. `twist` here means the place's
`shift`, since `shift` of a pencil module refers to widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {W : Coh} (F : Pen T W.C) (v : W.Place)

/-- Shift at a place. -/
def twist (t : ℝ) : Pen T W.C where
  supp := F.supp
  dom := F.dom
  obj u := v.shift t (F.obj u)
  map u w s := v.shiftArr t (F.map u w s)
  map_on u w s := by simp [Coh.Place.shift, Coh.Place.shiftArr, Tensor.src_mul, Tensor.tgt_mul]

/-- Reduction. -/
def red (h : ℝ) : Pen T W.C where
  supp := F.supp
  dom := F.dom
  obj u := v.red h (F.obj u)
  map u w s := v.redArr h (F.map u w s)
  map_on u w s := by simp [Coh.Place.red, Coh.Place.redArr, Tensor.src_mul, Tensor.tgt_mul]

/-- Specialization of a generic cut, to a cut on the reduction. -/
def spec (h : ℝ) (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : W.C.Cut :=
  v.spec h (F.obj u) (X u)

/-- Window. -/
def win (l r : ℝ) : Pen T W.C := (F.red v (r-l)).twist v r

/-- Window specialization. -/
def winSpec (l r : ℝ) (X : HMat ℕ → W.G.Cut) (u : HMat ℕ) : W.C.Cut :=
  v.winSpec l r (F.obj u) (X u)

end OAI.NumberTheory.BSD.RADCOM.Pen
