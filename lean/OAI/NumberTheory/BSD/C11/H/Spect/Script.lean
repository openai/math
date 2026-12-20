module

public import OAI.NumberTheory.BSD.C11.H.Spect.Defs
public import OAI.NumberTheory.BSD.C11.Script.Warps
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

/-!
# Spectator property on scripts
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

namespace OAI.NumberTheory.BSD.Rect

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

def QGrid (R : Rect L M P) (D : QDegree ι L) (E : QDegree κ M)
    (F : QDegree (ι ⊕ κ) P) : Prop :=
  ∀ x y, R.Grid (D.probe x) (E.probe y) (F.probe (Matrix.fromRows x y))

namespace QGrid

variable {R : Rect L M P} {D : QDegree ι L} {E : QDegree κ M}
  {F : QDegree (ι ⊕ κ) P} {a : L} {b : M}
  (h : R.QGrid D E F)
include h

lemma reg_box (ha : D.reg a) (hb : E.reg b) : F.reg (R.box a b) :=
  (h 0 0).reg_box ha hb

lemma d_box (ha : D.reg a) (hb : E.reg b) :
    F.d (R.box a b) = QHerm.block (len b • D.d a) 0 (len a • E.d b) := by
  apply QHerm.ext_eval
  intro z
  rw [← Matrix.fromRows_toRows z, QHerm.eval_block_zero, QHerm.eval_smul,
      QHerm.eval_smul, mul_comm (len b)]
  simpa using (h (Matrix.toRows₁ z) (Matrix.toRows₂ z)).d_box ha hb

end QGrid
end OAI.NumberTheory.BSD.Rect

namespace OAI.NumberTheory.BSD.C11.Script

variable {G : Stage} [G.Full] [G.Tensor] [G.TensorFlat] [G.TensorVol]
  {X : G.Obj} {ι κ : Type}

/-- Regularity for rectangles/boxes alone, without the full tensor rule. -/
def Prewarp (S : Script X ι) : Prop :=
  ∀ (w v : Word X ι) (s : Sheet w.obj) (t : Sheet v.obj) a b,
    ((S.col w).d s).reg a → ((S.col v).d t).reg b →
    ((S.col (w.add v)).d (s.tens t (.refl _))).reg (a.tens b)

/-- Interval calls on left cylinders scale exactly when the right probe is zero. -/
def Spect (S : Script X ι) : Prop :=
  ∀ (w v : Word X ι) (s : Sheet w.obj) (t : Sheet v.obj) (x : QCol w.axis),
    (s.obj.rect t.obj).Spect (((S.col w).d s).probe x)
      (((S.col (w.add v)).d (s.tens t (.refl _))).probe (Matrix.fromRows x 0))

lemma Warps.qgrid {S : Script X ι} (h : S.Warps)
    (w v : Word X ι) (s : Sheet w.obj) (t : Sheet v.obj) :
    (s.obj.rect t.obj).QGrid ((S.col w).d s) ((S.col v).d t)
      ((S.col (w.add v)).d (s.tens t (.refl _))) :=
  fun x y => h.warp w v x y s t

lemma Warps.prewarp {S : Script X ι} (h : S.Warps) : S.Prewarp :=
  fun w v s t _ _ => (h.qgrid w v s t).reg_box

namespace Spect

variable {S : Script X ι} (hs : S.Spect) (hc : S.Covariant) [Word.Coherence]
include hs hc

lemma group (w : Word X ι) : (S.group w).Spect := by
  intro u v s t x
  rw [hc.group_add]
  exact hs (w.bind u) (w.bind v) s t x

lemma rebase [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix ι κ ℍ) :
    (S.rebase M).Spect := by
  intro u v s t x
  rw [← QColumn.d_probe, ← QColumn.d_probe, hc.rebase_add,
      Matrix.mul_zero, rebase_col, QColumn.probe_rebase]
  exact hs (u.rebase ι) (v.rebase ι) s t (u.up M * x)

end Spect
end OAI.NumberTheory.BSD.C11.Script
