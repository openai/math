module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frame

/-!
# Support and tensor predicates for the external-factor lemma
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4

open Log Lambda

variable {R : P2.Realization} {X Y Z : Raw R.A}
  {ι κ υ : Type} [Fintype ι] [Fintype κ] [Fintype υ]

namespace Lambda.Frame

variable [R.World]

/-- The raw projective and all local frames supported on live names s. -/
structure Support (f : Frame X ι) (s : Set ℝ) : Prop where
  obj : X.over (R.palette.live s)
  acol (i) : (f.arch.col i).over (R.paletteReal.live s)
  arow (i) : (f.arch.row i).over (R.paletteReal.live s)
  fcol (p i) : ((f.fin p).col i).over ((R.paletteFPlus p).live s)
  frow (p i) : ((f.fin p).row i).over ((R.paletteFPlus p).live s)

theorem Support.mono {f : Frame X ι} {s t : Set ℝ}
    (h : f.Support s) (hst : s ⊆ t) : f.Support t where
  obj j k := R.palette.live.mono hst (h.obj j k)
  acol i j k := R.paletteReal.live.mono hst (h.acol i j k)
  arow i j k := R.paletteReal.live.mono hst (h.arow i j k)
  fcol p i j k := (R.paletteFPlus p).live.mono hst (h.fcol p i j k)
  frow p i j k := (R.paletteFPlus p).live.mono hst (h.frow p i j k)

end Lambda.Frame

namespace EchoChamber

variable [Unique ι] [Unique κ] [Unique υ]

/-- Compatibility as a rank-one tensor, via shape identification e.
Use order X then Y throughout (left to right **as written** in products). -/
structure Tensor (a : Frame X ι) (b : Frame Y κ) (c : Frame Z υ)
    (e : X.shape × Y.shape ≃ Z.shape) : Prop where
  obj (i j k l) : Z.proj (e (i,j)) (e (k,l)) = X.proj i k * Y.proj j l
  arch (i j) : (c.arch.col default).matrix (e (i,j)) () =
    (a.arch.col default).matrix i () * (b.arch.col default).matrix j ()
  fin (p i j) : ((c.fin p).col default).matrix (e (i,j)) () =
    ((a.fin p).col default).matrix i () * ((b.fin p).col default).matrix j ()

end EchoChamber
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
