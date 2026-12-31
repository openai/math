module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Relabel
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments

/-! # Controlled gates over common center -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Relabel

variable {I : Type} {c : Clock I} {C X Y : PureWire c}

namespace Control

/-- Left-controlled permutation when a second leaf is present. -/
def first (g : Control C X) (Y : PureWire c) :
    Relabel (C.tensor (X.tensor Y)) (C.tensor (X.tensor Y)) :=
  (assoc _ _ _).symm.trans ((g.relabel.ten (refl Y)).trans (assoc _ _ _))

/-- Right-controlled permutation. -/
def second (g : Control C Y) (X : PureWire c) :
    Relabel (C.tensor (X.tensor Y)) (C.tensor (X.tensor Y)) :=
  ((refl C).ten (swap X Y)).trans
    ((g.first X).trans ((refl C).ten (swap Y X)))

theorem both_one (g : Control C X) (k : Control C Y) :
    (g.both k).relabel = (k.second X).trans (g.first Y) :=
  Relabel.ext fun _ _ => rfl

theorem both_two (g : Control C X) (k : Control C Y) :
    (g.both k).relabel = (g.first Y).trans (k.second X) :=
  Relabel.ext fun _ _ => rfl

end Control

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K]
  [TensorMeasured K] {F : Frame c K} (h : F.Valid)

namespace Frame.Valid

def wingL (Y : PureWire c) (f : F.Flag (C.tensor X)) : F.Flag (C.tensor (X.tensor Y)) :=
  (assoc _ _ _).act h (F.pack _ _ f 0)

def wingR (X : PureWire c) (f : F.Flag (C.tensor Y)) : F.Flag (C.tensor (X.tensor Y)) :=
  ((refl C).ten (swap Y X)).act h (h.wingL X f)

theorem wingL_pack (Y : PureWire c) (a : F.Flag C) (u : F.Flag X) :
    h.wingL Y (F.pack _ _ a u) = F.pack _ _ a (F.pack _ _ u 0) :=
  assoc_pack ..

theorem wingR_pack (X : PureWire c) (a : F.Flag C) (v : F.Flag Y) :
    h.wingR X (F.pack _ _ a v) = F.pack _ _ a (F.pack _ _ 0 v) := by
  simp [wingR, h.wingL_pack]

theorem pair_wingL (Y : PureWire c) (f f' : F.Flag (C.tensor X)) :
    (h.wingL Y f).pair (h.wingL Y f') = Y.mass * f.pair f' := by
  rw [wingL, wingL, pair_act, h.pair_pack]
  simp

theorem pair_wingR (X : PureWire c) (f f' : F.Flag (C.tensor Y)) :
    (h.wingR X f).pair (h.wingR X f') = X.mass * f.pair f' := by
  rw [wingR, wingR, pair_act, h.pair_wingL]

end Frame.Valid

namespace Control

variable (g : Control C X) (k : Control C Y)

theorem first_pack (a : F.Flag C) (u : F.Flag X) (v : F.Flag Y) :
    (g.first Y).act h (F.pack _ _ a (F.pack _ _ u v)) =
      (assoc _ _ _).act h (F.pack _ _ (g.relabel.act h (F.pack _ _ a u)) v) := by
  simp [first, trans_act]

theorem first_pack_zero (v : F.Flag Y) :
    (g.first Y).act h (F.pack _ _ 0 (F.pack _ _ 0 v)) =
      F.pack _ _ 0 (F.pack _ _ 0 v) := by
  rw [first_pack, Frame.pack_zero_zero, act_zero]
  exact (Frame.pack_zero_zero F C X) ▸ assoc_pack h (0 : F.Flag C) (0 : F.Flag X) v

theorem second_pack_zero (u : F.Flag X) :
    (k.second X).act h (F.pack _ _ 0 (F.pack _ _ u 0)) =
      F.pack _ _ 0 (F.pack _ _ u 0) := by
  simp [second, trans_act, first_pack_zero]

theorem both_left (u : F.Flag X) :
    (g.both k).relabel.act h (F.pack _ _ 0 (F.pack _ _ u 0)) =
      h.wingL Y (g.relabel.act h (F.pack _ _ 0 u)) := by
  rw [both_one, trans_act, second_pack_zero, first_pack]
  rfl

theorem both_right (v : F.Flag Y) :
    (g.both k).relabel.act h (F.pack _ _ 0 (F.pack _ _ 0 v)) =
      h.wingR X (k.relabel.act h (F.pack _ _ 0 v)) := by
  rw [both_two, trans_act, first_pack_zero, second, trans_act, ten_pack, refl_act,
    swap_pack, trans_act, first_pack]
  rfl

omit [TensorMeasured K] in
private theorem zero_zero (X : PureWire c) : (0 : F.Flag X) + 0 = 0 :=
  Score2.toScore_injective (zero_add _)

theorem both_pack (u : F.Flag X) (v : F.Flag Y) :
    (g.both k).relabel.act h (F.pack _ _ 0 (F.pack _ _ u v)) =
      h.wingL Y (g.relabel.act h (F.pack _ _ 0 u)) +
      h.wingR X (k.relabel.act h (F.pack _ _ 0 v)) := by
  rw [← both_left h g k, ← both_right h g k, ← act_add, ← Frame.pack_add,
    zero_zero, Frame.pack_zero, Frame.zero_pack (X := X), ← Frame.pack_split]

end Control
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
