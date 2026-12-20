module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TransportFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Measured

/-!
# Flag transport along links in length scaling maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness


variable {C D : Sheet} [C.Length] [D.Length] {X : C.Ob} {Y : D.Ob}
variable {M : C.Map D} [M.PP] {c : ℝ}

/-- A PP map scaling lengths by a nonnegative multiplier. -/
structure ScaleLen (M : C.Map D) [M.PP] (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  len_cut {X U} : M.Dom X → U ≤ X.full → len (M.cut U) = c * len U

theorem scaleLen_one (M : C.Map D) [M.PP] [M.LengthPreserving] : M.ScaleLen 1 where
  nonneg := zero_le_one
  len_cut d u := (M.len_cut d u).trans (one_mul _).symm

theorem Measured.scaleLen (h : M.Measured (Length.charge D) c) (hc : 0 ≤ c) :
    M.ScaleLen c :=
  ⟨hc, fun d u => (h.cut d u).trans (mul_comm ..)⟩

namespace ScaleLen
variable (h : M.ScaleLen c)
include h

theorem measured : M.Measured (Length.charge D) c :=
  fun _ _ d u => (h.len_cut d u).trans (mul_comm ..)

theorem rk_ob (d : M.Dom X) : (M.ob X).rk = c * X.rk :=
  (h.measured.obj d).trans (mul_comm ..)

theorem len_arr {f : C.Arr} (d : M.Dom f.src) (e : M.Dom f.tgt) :
    len (M.arr f) = c * len f :=
  (h.measured.arr d e).trans (mul_comm ..)


theorem gap_cut {U V} (d : M.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (M.cut U) (M.cut V) = c * gap U V :=
  (h.measured.gap d u v).trans (mul_comm ..)

theorem len_link (l : M.Link) {U} (u : U ≤ l.src.full) :
    len (l.cut U) = c * len U :=
  (Preserves.link h.measured l u).trans (mul_comm ..)

theorem rk_tgt (l : M.Link) : l.tgt.rk = c * l.src.rk :=
  (Preserves.link_obj h.measured l).trans (mul_comm ..)

theorem len_link_arr (l m : M.Link) {f : C.Arr} (hf : f :ₒ l.src ⟶ m.src) :
    len (l.arr m f) = c * len f :=
  (Preserves.link_arr h.measured l m hf).trans (mul_comm ..)

theorem gap_link (l : M.Link) {U} (u : U ≤ l.src.full) (V) :
    gap (l.cut U) (l.cut V) = c * gap U V := by
  rw [gap_eq, gap_eq, ← l.cut_inf, h.len_link l u,
    h.len_link l (inf_le_left.trans u), mul_sub]

end ScaleLen

variable [C.Complete] [D.Complete]

/-- Transport, flexible object endpoints. -/
def Link.flagTo (l : M.Link) (Y : D.Ob) (x : X.Flag) : Y.Flag :=
  Y.ofCuts fun t => l.cut (x.atCut t)


namespace ScaleLen
variable (h : M.ScaleLen c)
include h

theorem via_flag (d : M.Dom X) : ViaEmbed c M.cut (M.flag X) where
  nonneg := h.nonneg
  bot := M.cut_bot
  top := M.cut_full d
  gap_f a b := (h.gap_cut d a b).le
  eq _ := rfl
  len_f := h.len_cut d
  inf_f := M.cut_inf d

theorem via_link (l : M.Link) : ViaEmbed c l.cut l.flag where
  nonneg := h.nonneg
  bot := l.cut_bot
  top := l.cut_full
  gap_f a _ := (h.gap_link l a _).le
  eq _ := rfl
  len_f := h.len_link l
  inf_f _ _ := l.cut_inf ..

theorem via_flagTo {l : M.Link} (s : l.src = X) (t : l.tgt = Y) :
    ViaEmbed c l.cut (l.flagTo Y : X.Flag → Y.Flag) := by
  subst X Y
  exact h.via_link l

end ScaleLen

variable [M.LengthPreserving]

theorem via_flag (d : M.Dom X) : ViaEmbed 1 M.cut (M.flag X) := M.scaleLen_one.via_flag d

theorem Link.via_flag (l : M.Link) : ViaEmbed 1 l.cut l.flag := M.scaleLen_one.via_link l


end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
