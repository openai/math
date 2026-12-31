module

public import OAI.NumberTheory.Langlands.Resizes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScaleBudget

/-! # Rescaling collective registers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith PhysSG
open scoped SG

variable {R : Arith} (c : PosReal) (F : Regs PhysSG R)
local notation "σ" => resize (c*c)

@[implicit_reducible]
def rescaled : Regs PhysSG (R.scale c) where
  toSGFun := ((σ).seq F.toSGFun).seq (R.scaleRow c).asSGFun
  neutral L := (F.neutral (σ L)).scale c
  dim L := F.dim (σ L)

variable {c} {S : LMS R.B} {T : LMS (R.scale c).B}
    (f : LMS.Resize (0 : S.Section) c.val (T.pull (R.scaleRow c)))

lemma scaled_act {X Y} (e : GA X Y) (x) :
    T.act ((rescaled c F).iso e) (f x) = f (S.act (F.iso ((σ).map e)) x) :=
  (f.map_act _ _).symm

lemma scaled_mul (X Y) (x y) :
    T.act ((rescaled c F).mulIso X Y) (T.mul (f x) (f y)) =
      f (S.act (F.mulIso (σ X) (σ Y)) (S.mul x y)) := by
  rw [f.map_act, f.map_mul]
  let A := F.row (σ X)
  let B := F.row (σ Y)
  change T.act (((R.scaleRow c).mulIso A B).trans ((R.scaleRow c).rowIso
    ((F.mulIso (σ X) (σ Y)).trans (F.iso (.id _))))) _ = _
  erw [F.iso_id, Row.Iso.trans_refl, LMS.act_trans]
  rfl

variable (w : PosReal)

lemma scaled_push {X Y} (e : GA X Y) (x : S ((F.pull (slot (prior c w))).row X)) :
    T.act (((rescaled c F).pull (slot w)).iso e) (f x) =
      f (S.act ((F.pull (slot (prior c w))).iso e) x) :=
  scaled_act F f ((slot w).map e) x

lemma scaled_tens (X Y) (x : S ((F.pull (slot (prior c w))).row X))
    (y : S ((F.pull (slot (prior c w))).row Y)) :
    T.act (((rescaled c F).pull (slot w)).mulIso X Y) (T.mul (f x) (f y)) =
      f (S.act ((F.pull (slot (prior c w))).mulIso X Y) (S.mul x y)) := by
  rw [Regs.mulIso_pull,Regs.mulIso_pull,LMS.act_trans,LMS.act_trans]
  erw [scaled_mul]
  exact scaled_act F f _ _

lemma scaled_pair {a b w : PosReal} (h : a + b = w) (L) (x y) :
    T.act (pair (rescaled c F) h L) (T.mul (f x) (f y)) =
      f (S.act (pair F (RateAtlas.addRebase h (c*c)) L) (S.mul x y)) := by
  rw [pair,pair,LMS.act_trans,LMS.act_trans]
  rw [scaled_mul]
  exact scaled_act F f _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
