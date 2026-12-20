module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-! # Scaling lengths into a charge -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open OAI.NumberTheory.HeckeWeil.AR

/-- Charge proportional to length. -/
def Length.multiple (C : Sheet) [C.Length] (c : ℝ) : C.Charge where
  eval x := len x * c
  zero := by rw [Cut.len_bot, zero_mul]
  val x y := by rw [← add_mul, ← add_mul, len_val]
  map f x h := by
    have h' := (Length.charge C).map f h
    exact (add_mul _ _ _).symm.trans (congrArg (· * c) h')

namespace Map
variable {C D : Sheet} [C.Length]

/-- A scale law for length on objects and cuts. -/
def Measured (F : C.Map D) [F.PP] (q : D.Charge) (c : ℝ) : Prop :=
  F.Preserves (Length.multiple C c) q

namespace Measured
variable {F : C.Map D} [F.PP] {q : D.Charge} {c : ℝ} (h : F.Measured q c)

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ X, F.Dom X → q.obj (F.ob X) = X.rk * c) :
    F.Measured q c := Preserves.of_obj h

include h

theorem obj {X} (d : F.Dom X) : q.obj (F.ob X) = X.rk * c :=
  Preserves.obj h d

theorem arr {f : C.Arr} (d : F.Dom f.src) (e : F.Dom f.tgt) :
    q.arr (F.arr f) = len f * c :=
  Preserves.arr h d e

theorem cut {X U} (d : F.Dom X) (u : U ≤ X.full) :
    q (F.cut U) = len U * c := h d u

theorem gap {X U V} (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    q.gap (F.cut U) (F.cut V) = OAI.NumberTheory.HeckeWeil.AR.gap U V * c :=
  (Preserves.gap h d u v).trans (sub_mul _ _ _).symm

theorem d1 {X U V} (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    q.d1 (F.cut U) (F.cut V) = dist U V * c := by
  rw [Charge.d1, h.gap d u v, h.gap d v u, ← add_mul, Cut.dist_eq, d1_eq]

theorem reflects [C.Ranked] (hc : c ≠ 0) : F.Reflects where
  le_of d U V u v e := by
    have : OAI.NumberTheory.HeckeWeil.AR.gap U V * c = 0 := by
      rw [← h.gap d u v, Charge.gap, inf_of_le_left e, sub_self]
    exact le_of_gap ((mul_eq_zero.mp this).resolve_right hc).le

omit h

theorem lp [D.Length] (h : F.Measured (Length.charge D) 1) : F.LengthPreserving where
  len_cut d u := (h.cut d u).trans (mul_one _)

end Measured
end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
