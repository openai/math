module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pulse

/-! # Pinned column implementation accessor -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers

variable {C : P4.Context} {b : Cabin C} {D : Sheet C} {a : Spokes}

lemma col_eq_pipe (h : b.Covers D a) (A c p n) :
    h.col A c p n = h.pipeJet p n A c := by
  rfl

lemma colL_eq_pipe (h : b.Covers D a) (A c p n v) :
    h.colL A c p n v = h.pipeL p n A c v := by
  rewrite [colL, col_eq_pipe]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers
