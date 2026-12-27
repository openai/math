module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ceramic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StarPilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Splitter.Opus

/-! # Backing decisions -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

open _root_.CategoryTheory CategoryTheory Splitter

variable {C : Context} (D : Backdrop C) (Y : Primary)

theorem morning (s : Scene) (hs : Here C s.face) (I : Slab) :
    D.stepZ Y s I = ((D.ribbon_valid hs).calm Y).step I.bottom I.hi := by
  exact (opus D Y).morning s hs I

theorem evening (A : Plate) (ha : Here C A.face) :
    D.cellZ Y A = ceramic D Y A ha := by
  exact (opus D Y).evening A ha

theorem morning_see (s : Scene) (hs : Here C s.face) (I : Slab) (c : ℝ)
    {a} (ha : (D.wide Y s c).High a) :
    D.see Y s I c ha ≫ (eqToIso (congrArg (payQ C).obj (D.morning Y s hs I))).hom =
      (((D.ribbon_valid hs).pilot Y).read I.bottom_hi).atE c ha := by
  exact (opus D Y).rule s hs I c ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
