module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Adds
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Iso
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Free
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.InstallDet

/-!
# Context geometry

Desk positivity, covariance and determinant under installing pins.
This is pure matrix algebra, not using the calculus of terms or ranks.

* `Desk.Adds`: add R pins on anchors f. The determinant ratio
  is the determinant of the residual at the covariance seen from f.
  Covariance updates by `R.after`, and the overall floor by the same
  command using `R.map f`.
* For installation pairs this relates `Ctx.Weighs` on the two sides.
  The hidden-pin independence condition is unchanged.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I : Type} [Finite I] {P R Q : Pins I} {X Y : HMat I}

namespace Desk
variable {d d' : Desk}

theorem seen_pos (h : d.P.base.PosDef) (f : I ↪ d.I) :
    (d.seen f).PosDef :=
  h.inv.select f.injective

theorem seen_trans {J : Type} [Finite J] (d : Desk) (f : I ↪ J) (g : J ↪ d.I) :
    d.seen (f.trans g) = (d.seen g).select f := by
  rw [seen, seen, HMat.select_select]
  rfl

theorem seen_le (e : PinEmb d.P d'.P) (h : d'.P.base.PosDef) (f : I ↪ d.I) :
    d.seen f ≤ d'.seen (f.trans e.anc) := by
  rw [seen_trans]
  exact HMat.select_mono _ (e.floor_le h)

namespace Iso
variable (e : d.Iso d')

include e in
theorem pos_iff : d.P.base.PosDef ↔ d'.P.base.PosDef :=
  ⟨e.symm.base_pos, e.base_pos⟩

theorem seen_eq (h : d.P.base.PosDef) (f : I ↪ d.I) :
    d'.seen (f.trans e.anc) = d.seen f := by
  apply le_antisymm _ (seen_le e.toPinEmb (e.pos_iff.mp h) f)
  refine (seen_le e.symm.toPinEmb h _).trans ?_
  change d.seen (f.trans (e.toPinEmb.trans e.symm.toPinEmb).anc) ≤ _
  rw [e.trans_symm_toPinEmb]
  exact le_rfl

end Iso

namespace Adds

variable {f : I ↪ d.I} {α : R.J ↪ ℕ} (k : d.Adds d' f R α)

/-- The corresponding partition over d' anchors. -/
@[expose] noncomputable def pinSplit :
    PinSplit (d.P.map k.anc) ((R.map f).map k.anc) d'.P where
  left := ⟨.refl _, k.pin, by
    erw [k.compat, select_emb_refl, QMat.adj_one, QMat.one_mul]
    rfl⟩
  right := ⟨.refl _, k.new.pin, by
    erw [k.new.compat, k.new_anc, select_emb_refl, QMat.adj_one, QMat.one_mul]
    change (QMat.select (k.anc ∘ f)).adj * R.mat = _
    rw [← QMat.select_mul, QMat.adj_mul, QMat.mul_assoc]
    rfl⟩
  left_anc := rfl
  right_anc := rfl
  pin := k.split

theorem res_eq (h : d.P.base.PosDef) :
    ((R.map f).map k.anc).res (d.P.map k.anc).floor = R.res (d.seen f) := by
  rw [Pins.res_map, d.P.floor_map_select _ h, Pins.res_map]
  rfl

include k
theorem pos_iff :
    d'.P.base.PosDef ↔ d.P.base.PosDef ∧ (R.res (d.seen f)).PosDef := by
  constructor
  · intro h'
    have h := k.base_pos h'
    have hp := (k.pinSplit.base_pos_iff.mp h').2
    rw [k.res_eq h] at hp
    exact ⟨h,hp⟩
  · rintro ⟨h,hp⟩
    rw [k.pinSplit.base_pos_iff, k.res_eq h]
    exact ⟨d.P.base_map_pos _ h,hp⟩

theorem res_pos (h' : d'.P.base.PosDef) : (R.res (d.seen f)).PosDef :=
  (k.pos_iff.mp h').2

theorem det_base (h : d.P.base.PosDef) :
    d'.P.base.det = d.P.base.det * (R.res (d.seen f)).det := by
  have t : ((d.P.map k.anc).base.select k.anc).det = (d.P.map k.anc).base.det :=
    HMat.det_select _ (Equiv.ofBijective _ ⟨k.anc.injective, k.anc_surj⟩)
  rw [k.pinSplit.det_base (d.P.base_map_pos _ h), k.res_eq h, ← t, Pins.base_map_select]

theorem seen_full (h' : d'.P.base.PosDef) :
    d'.seen k.anc = (R.map f).after d.P.floor := by
  have h := k.base_pos h'
  have hm := d.P.base_map_pos k.anc h
  have hx : (d.P.map k.anc).floor.PosDef := hm.inv
  rw [seen, k.pinSplit.floor_after hm, Pins.after_map _ _ hx, d.P.floor_map_select _ h]
  rw [d.P.floor_map_select _ h, Pins.res_map]
  exact k.res_pos h'

theorem seen_after (h' : d'.P.base.PosDef) :
    d'.seen (f.trans k.anc) = R.after (d.seen f) := by
  rw [seen_trans, k.seen_full h']
  exact Pins.after_map _ _ (k.base_pos h').inv (k.res_pos h')

theorem seen_before (h' : d'.P.base.PosDef) :
    d.seen f = R.before (d'.seen (f.trans k.anc)) := by
  rw [k.seen_after h', R.before_after (d.seen_pos (k.base_pos h') f) (k.res_pos h')]

end Adds
end Desk

namespace Ctx
variable {c c' : Ctx P}

/-- Displayed covariance of a weighing context. -/
theorem Weighs.seen (w : c.Weighs X) : c.seen c.incl.anc = X := by
  obtain ⟨A,ha,rfl⟩ := w.covariance
  have e : c.P.floor = A := HMat.ext (QMat.inv_eq_of_mul_eq_one ha)
  rw [Desk.seen, e]

theorem Weighs.posDef (w : c.Weighs X) : X.PosDef := by
  rw [← w.seen]
  exact Desk.seen_pos w.pos _

theorem Weighs.floor_le (w : c.Weighs X) : P.floor ≤ X := by
  rw [← w.seen]
  exact c.incl.floor_le w.pos

theorem Weighs.unique (w : c.Weighs X) (v : c.Weighs Y) : X = Y :=
  w.seen.symm.trans v.seen

theorem weighs_iff :
    c.Weighs X ↔ c.P.base.PosDef ∧ c.incl.Free ∧ c.seen c.incl.anc = X :=
  ⟨fun w => ⟨w.pos,w.free,w.seen⟩,
   fun ⟨h,hf,hx⟩ => ⟨h,hf,c.P.floor,h.mul_inv,hx.symm⟩⟩

theorem Iso.seen (e : c.Iso c') (h : c.P.base.PosDef) :
    c'.seen c'.incl.anc = c.seen c.incl.anc := by
  rw [← e.comm]
  exact e.seen_eq h _

theorem Weighs.iso (w : c.Weighs X) (e : c.Iso c') : c'.Weighs X := by
  rw [weighs_iff, e.seen w.pos]
  refine ⟨e.pos_iff.mp w.pos, ?_, w.seen⟩
  rw [← e.comm]
  exact w.free.trans e.free

theorem Iso.weighs_iff (e : c.Iso c') : c.Weighs X ↔ c'.Weighs X :=
  ⟨fun w => w.iso e, fun w => w.iso e.symm⟩

end Ctx

namespace PinSplit.Pair
variable {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}
    (j : t.Pair α c d)
include j

theorem pos_iff (w : c.Weighs X) : d.P.base.PosDef ↔ (R.res X).PosDef := by
  rw [j.adds.pos_iff, w.seen, and_iff_right w.pos]

theorem det_base (w : c.Weighs X) :
    d.P.base.det = c.P.base.det * (R.res X).det := by
  rw [j.adds.det_base w.pos, w.seen]

theorem seen_after (h : d.P.base.PosDef) :
    d.seen d.incl.anc = R.after (c.seen c.incl.anc) := by
  rw [← j.incl_anc]
  exact j.adds.seen_after h

theorem seen_before (h : d.P.base.PosDef) :
    c.seen c.incl.anc = R.before (d.seen d.incl.anc) := by
  rw [← j.incl_anc]
  exact j.adds.seen_before h

/-- Install at a weighing context with positive residual. -/
theorem weighs_after (w : c.Weighs X) (hp : (R.res X).PosDef) :
    d.Weighs (R.after X) := by
  have h := (j.pos_iff w).mpr hp
  rw [Ctx.weighs_iff, j.seen_after h, w.seen]
  exact ⟨h, j.free_iff.mp w.free, rfl⟩

/-- Uninstall from a weighing context. -/
theorem weighs_before (w : d.Weighs Y) : c.Weighs (R.before Y) := by
  rw [Ctx.weighs_iff, j.seen_before w.pos, w.seen]
  exact ⟨j.base_pos w.pos, j.free_iff.mpr w.free, rfl⟩

end PinSplit.Pair
end OAI.NumberTheory.BSD.RADCOM.C10
