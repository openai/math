module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.LeafService
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Code
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Grow

namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Weaver

variable [C08.CoreTheory] [C08.StarTheory.{0}]

private theorem Hut.actual {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
    (h : Hut W G a) : h.room.Actual where
  toQueryLaw := h.queryLaw
  toTrialLaw := h.trialLaw
  toRounded := h.rounded
  stable := h.stable
  diag _ _ _ _ _ _ _ := rfl

public theorem Room.leafService : Room.LeafService where
  actual {W} _ _ {G} _ {a} R _ _ L _ S _ link :=
    let h : Hut W G a := { R, L, S, link, short := Cloth.shortening link }
    ⟨h.room, rfl, rfl, h.actual⟩

end OAI.NumberTheory.BSD.RADCOM.C10
