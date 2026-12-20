module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Retract
public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Split

/-! # Restricting to a summand -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
open Sheet Arr Ob

variable {X : AG.Space KB} {W : Coh}
  (F : W.LineAction X)

/-- Restrict along the inclusion and projection (when the
projector acts). -/
def retract (i p : W.G.Arr) : W.LineAction X where
  obj L := W.retract (F.obj L) i p
  map L M s :=
    W.lift (F.obj M) (W.retract (F.obj M) i p) p ⊚
      F.map L M s ⊚ W.lift (W.retract (F.obj L) i p) (F.obj L) i
  map_on _ _ _ := by wt

variable [W.Strict] {i p : W.G.Arr} {A B : W.G.Ob}

-- No `Over` assumption: it already follows from `Acts`.
theorem retract_spec (R : Sheet.Retract A B i p) (h : F.Acts (i ⊚ p)) :
    (F.retract i p).Retract F i p := by
  have obj (L) : W.IRetract ((F.retract i p).obj L) (F.obj L) i p := by
    have e : B = W.η.ob (F.obj L) := R.left.tgt.symm.trans (h.integral L).on.tgt
    exact W.retract_spec (e ▸ R) (h.integral L)
  exact ⟨obj, fun L M _ hs => (obj L).sq_slice (obj M) (F.map_on ..) (h.comm L M hs)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
