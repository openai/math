module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Matched.Tagging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Coins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Raise
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Film
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Play
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Tune
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Laboratory

/-!
# Testing vicinal actions from joint support and mesh ranks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


theorem vicinal (P : B.Firing) (ma : B.Matched) (lin : B.Linear)
    (eff : Effective P) (hr : Raises P) (bd : Boundaries P) :
    B.g.Vicinal where
  pair ne nn compact := (B.rhythm ⟨_,_,ne⟩ ⟨nn,compact⟩).toPairGood
  fit ne he hb := by
    let a : Angle := ⟨_,_,ne⟩
    refine ⟨B.tuned a ma hr bd he hb,fun I J i al => ?_⟩
    exact Venue.Rhythm.tested (B.linked a ma he) (B.vertical.warp_flat p)
      (shuttle a (filmed ma lin eff) hr he hb al)

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
