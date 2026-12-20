module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Read
public import OAI.NumberTheory.EllipticRank.XTR.Music.Stack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

open Music

variable {G : Scale} [Big G] {k : HX.Sig G}

/-- Stackable solution test. -/
def transcript (C : HX G k) (p : Concert) : Flux.Template C where
  N := Note p
  emit := emit
  penalty u := fine (decode u)
  legal_emit := legal_emit
  legal_penalty := by legal
  stack := by
    intro _ _ _ h _ lu _ e
    exact ⟨emit_put h e lu, fine_put h e lu⟩
  lift := printed_lift p

theorem reads (C : HX G k) (p : Concert) : Reads p (transcript C p) := by
  intro V u lu d cost _ _ _ y ly unit h
  exact Music.read lu (zero_lt_one.trans_le d) cost ly unit h

omit [Big G] in
/-- The stackable-test theorem. -/
theorem sheet_music : SheetMusic := by
  intro S m _ C p
  have : Big S := ⟨m⟩
  exact ⟨_,reads C p⟩
