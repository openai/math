module

public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.AR.Maps
public import OAI.NumberTheory.Langlands.Win.WinDimmer
public import OAI.NumberTheory.Langlands.Prism.PrismLinks

import OAI.NumberTheory.Langlands.AFBasic

/-!
# Restriction along a strict arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} {R : AR n} {X Y : R.C}

lemma Stationary.respectsMove (S : R.Stationary) (v) (f : Mor X Y) :
    Win.RespectsMove (S.clock v X) (S.clock v Y) ((R.win v).map f) := by
  intro t a b U
  rw [S.move_eq, S.move_eq]
  rw [(S.shift_exact v t).sub_push, ← Mor.seq_push, ← Mor.seq_push]
  exact congrArg (fun g => (Mor.seg g a b).push ((S.shift v t).sub U))
    ((S.iso v t).natural f)

variable {S : R.Stationary} {v : I} {f : Mor X Y}
  (h : R.Strict f) (m : (R.gen.map f).Monic)
  (P : R.Room S v X) (Q : R.Room S v Y)

def Strict.dimmer : BT.Dimmer (0 : Q) (0 : P) :=
  Win.dimmer P Q ((R.win v).map f) (h.monic m v) (S.respectsMove v f)

lemma Strict.dims : Q.prism.Dims P.prism (R.gen.map f).push (h.dimmer m P Q) := by
  intro w U
  rw [Room.prism_rect, Room.prism_rect, Strict.dimmer, Win.dimmer_emb,
    h.sp_push (by rw [m.ker]; exact bot_le)]
  rfl

lemma Strict.restrict_lift {a b} (u : Sb (R.win v Y a b)) :
    (h.dimmer m P Q).restrict (Q.lift u) =
      P.lift (((R.winAt v a b).map f).pull u) :=
  Win.dimmer_restrict_lift P Q _ _ u

end OAI.NumberTheory.Langlands.AR
