module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-! # Preserving length and charge -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E} [F.PP] [G.PP]
  {X : C.Ob} {U V : C.Cut} {f : C.Arr}

namespace Preserves
variable {q : C.Charge} {r : D.Charge} {s : E.Charge}
  (p : F.Preserves q r)
include p

theorem obj (d : F.Dom X) : r.obj (F.ob X) = q.obj X := by
  rw [← r.full, ← F.cut_full d]
  exact p d le_rfl

theorem arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    r.arr (F.arr f) = q.arr f := by
  rw [← r.im, ← F.cut_im d e]
  exact p e f.im_le_full

theorem gap (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    r.gap (F.cut U) (F.cut V) = q.gap U V := by
  rw [Charge.gap, ← F.cut_inf d u v, p d u, p d (inf_le_left.trans u), Charge.gap]

theorem link (l : F.Link) (u : U ≤ l.src.full) : r (l.cut U) = q U := by
  rw [l.cut_eq u, r.map_mono_arr l.isIso.mono, p l.dom u]
  rw [l.iso_on.src]; exact F.cut_le_full l.dom u

theorem link_obj (l : F.Link) : r.obj l.tgt = q.obj l.src := by
  rw [← r.full, ← l.cut_full]
  exact p.link l le_rfl

theorem link_arr (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    r.arr (l.arr m f) = q.arr f := by
  rw [← r.im, ← l.cut_im m h]
  exact p.link m (h.tgt ▸ f.im_le_full)

theorem link_gap (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    r.gap (l.cut U) (l.cut V) = q.gap U V := by
  rw [Charge.gap, ← l.cut_inf, p.link l u, p.link l (inf_le_left.trans u), Charge.gap]

omit p

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → r.obj (F.ob Y) = q.obj Y) :
    F.Preserves q r := by
  intro X U d u
  have e : F.Dom (X.incl U).tgt := by simpa
  have b : F.Dom (X.incl U).src := ClosedSub.sub_closed (X.mono_incl U) e
  rw [← Ob.im_incl u, F.cut_im b e, r.im,
    r.arr_mono (F.mono_arr (X.mono_incl U) b e), src_arr, h _ b,
    q.im, q.arr_mono (X.mono_incl U)]

theorem comp (g : G.Preserves r s) (h : F.Preserves q r) :
    (G.comp F).Preserves q s := fun _ _ d u =>
  (g d.2 (F.cut_le_full d.1 u)).trans (h d.1 u)

end Preserves

variable [C.Length] [D.Length]

instance (P : C.Ob → Prop) [AdditiveDomain P] :
    (inclusion P).LengthPreserving := ⟨fun _ _ => rfl⟩

theorem lengthPreserving_iff : F.LengthPreserving ↔
    F.Preserves (Length.charge C) (Length.charge D) :=
  ⟨fun h _ _ => h.len_cut, fun h => ⟨fun d u => h d u⟩⟩

theorem LengthPreserving.of_rk [C.Reg] [F.ClosedSub]
    (h : ∀ Y, F.Dom Y → (F.ob Y).rk = Y.rk) : F.LengthPreserving :=
  lengthPreserving_iff.mpr (.of_obj h)

variable (F) [F.LengthPreserving]

theorem preserves_length : F.Preserves (Length.charge C) (Length.charge D) :=
  lengthPreserving_iff.mp inferInstance

theorem len_cut (d : F.Dom X) (u : U ≤ X.full) : len (F.cut U) = len U :=
  F.preserves_length d u

theorem rk_ob (d : F.Dom X) : (F.ob X).rk = X.rk :=
  F.preserves_length.obj d

theorem len_arr (d : F.Dom f.src) (e : F.Dom f.tgt) :
    len (F.arr f) = len f :=
  F.preserves_length.arr d e

theorem gap_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (F.cut U) (F.cut V) = gap U V :=
  F.preserves_length.gap d u v

theorem dist_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    dist (F.cut U) (F.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, F.gap_cut d u v, F.gap_cut d v u, Cut.dist_eq, d1_eq]

theorem lipschitzOn_cut (d : F.Dom X) :
    LipschitzOnWith 1 F.cut (Set.Iic X.full) :=
  .of_dist_le_mul fun _ u _ v => by rw [F.dist_cut d u v]; simp

theorem reflects_of_length [C.Ranked] : F.Reflects where
  le_of d _ _ u v h := le_of_gap (by rw [← F.gap_cut d u v, gap_of_le h])

instance [E.Length] [G.LengthPreserving] : (G.comp F).LengthPreserving :=
  lengthPreserving_iff.mpr (G.preserves_length.comp F.preserves_length)

namespace Link
variable {F}

theorem len_cut (l : F.Link) (u : U ≤ l.src.full) : len (l.cut U) = len U :=
  F.preserves_length.link l u

theorem rk_tgt (l : F.Link) : l.tgt.rk = l.src.rk :=
  F.preserves_length.link_obj l

theorem len_arr (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    len (l.arr m f) = len f :=
  F.preserves_length.link_arr l m h

theorem gap_cut (l : F.Link) (u : U ≤ l.src.full) (V : C.Cut) :
    gap (l.cut U) (l.cut V) = gap U V :=
  F.preserves_length.link_gap l u V

theorem dist_cut (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    dist (l.cut U) (l.cut V) = dist U V := by
  rw [Cut.dist_eq, d1_eq, l.gap_cut u V, l.gap_cut v U, Cut.dist_eq, d1_eq]

theorem gap_cut_le (l : F.Link) (U V : C.Cut) : gap (l.cut U) (l.cut V) ≤ gap U V := by
  rw [← l.cut_inf_src U, ← l.cut_inf_src V, l.gap_cut inf_le_right]
  exact gap_inf_right_le ..

theorem lipschitz_cut (l : F.Link) : LipschitzWith 1 l.cut :=
  .of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (l.gap_cut_le u v) (l.gap_cut_le v u)

end Link
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
