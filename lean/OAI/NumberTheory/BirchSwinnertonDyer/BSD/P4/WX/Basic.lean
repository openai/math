module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dab

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Slots in a realization

For an integral window W choose a Paint p to a coefficient category P.
These are realized slots over P (the quotient is taken *after* changing coefficients).
`p.pa` is the realized sheaf, `p.slot` the slot.
In particular the wires can be run directly on these slots.
`p.txn` compares slots to their integral models.
`p.push` pushes a saturated wire between slots.
`p.da` gives access to the chart-level comparison isomorphisms (`Dab`).
-/

public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2

variable {C : Context} (W : WX C)

/-- A choice of coefficients for the model on a window. -/
structure Paint (P : Type*) [Category.{0} P] [Preadditive P] where
  f : W.vp ⥤ P
  [add : Functor.Additive (C := no_index W.vp) f]

attribute [instance] Paint.add

namespace Paint
variable {W}
variable {P : Type*} [Category.{0} P] [Preadditive P]
variable (p : W.Paint P)
variable (w : W.α → Wrd W.I) (ps : List (Cut W.T))

abbrev obs : Obj W.vp ⥤ Obj P :=
  Obj.change p.f

/-- The word sheaf realized in these coefficients. -/
def pa : Sh W.I W.T (Obj P) :=
  (Sh.push p.obs).obj (W.XG (.clear _) w)

lemma pa_def : p.pa w = (Sh.push p.obs).obj (W.XG (.clear _) w) := by rfl

@[expose] section

abbrev slot := QSlot (p.pa w) ps

abbrev dab : Dab p.obs (W.XG (.clear _) w) (p.pa w) :=
  .canon (pa_def ..).symm

abbrev da : Dab p.obs (QSlot (W.XG (.clear _) w) ps) (p.slot w ps) :=
  (p.dab w).slot ps

/-- The comparison, integral to Paint coefficients, always on slots.
For the ambient comparison use the empty list. -/
abbrev txn :=
  (p.da w ps).txn

lemma txn_eq :
    p.txn w ps = Txn.canonSlot p.obs (pa_def ..).symm ps :=
  Dab.txn_slot_canon ..

lemma da_nil : p.da w [] = p.dab w :=
  (p.dab w).slot_nil

variable {w ps}

lemma isPMat (hw : W.Valid w) : IsPMat W.rays (p.pa w) := by
  rw [pa_def]; exact (W.isPMatG _ hw).change _

variable (x : W.Tray)

abbrev tray := p.slot x.w x.ps

abbrev sec (b : W.Box) := (Γ (p.tray b.toTray)).obj b.d

variable {x}

lemma regular (hx : x.Blank) : QSlot.Regular (p.pa x.w) x.ps :=
  (p.dab _).regular hx.regular

lemma trayPM (hx : x.Blank) : IsPMat W.rays (p.tray x) :=
  (hx.pm.change p.f).of_iso (p.da ..).iso

lemma conc {b : W.Box} (h : b.Sound) : Concentrated (p.tray b.toTray) b.d :=
  (p.txn _ _).conc h.conc

/-! ### Arrows

Written with both endpoints as slots so Lean infers cut lists. -/

abbrev origin (W : WX C) (w : W.α → Wrd W.I) (ps) :=
  QSlot (W.XG (.clear _) w) ps

variable {y z : W.α → Wrd W.I} {qs rs : List (Cut W.T)} {d e : W.T}

abbrev pushMap (f : origin W w ps ⟶ origin W y qs) : p.slot w ps ⟶ p.slot y qs :=
  (p.da w ps).map (p.da y qs) f

lemma natRel (f : origin W w ps ⟶ origin W y qs) :
    (p.txn w ps).NatRel (p.txn y qs) f (p.pushMap f) :=
  Dab.natRel _ _ _

lemma pushMap_id : p.pushMap (𝟙 (origin W w ps)) = 𝟙 _ :=
  Dab.map_id ..

lemma pushMap_comp (f : origin W w ps ⟶ origin W y qs) (g : origin W y qs ⟶ origin W z rs) :
    p.pushMap (f ≫ g) = p.pushMap f ≫ p.pushMap g :=
  Dab.map_comp ..

lemma pushMap_π :
    p.pushMap (ps := []) (QSlot.π (W.XG (.clear _) w) qs) = QSlot.π (p.pa w) qs := by
  unfold pushMap
  rw [da_nil]
  exact Dab.map_π ..

lemma txn_π :
    (p.txn w []).NatRel (p.txn w ps)
      (QSlot.π (W.XG (.clear _) w) ps) (QSlot.π (p.pa w) ps) :=
  p.pushMap_π ▸ p.natRel _

abbrev push (f : Sat (origin W w ps) (origin W y qs) d) :
    Sat (p.slot w ps) (p.slot y qs) d :=
  (p.da w ps).sat (p.da y qs) f

variable (f : Sat (origin W w ps) (origin W y qs) d)

lemma rel : (p.txn w ps).Rel (p.txn y qs) f (p.push f) :=
  Dab.rel ..

lemma push_id :
    p.push (.id (origin W w ps)) = .id _ :=
  Dab.sat_id ..

lemma push_comp (g : Sat (origin W y qs) (origin W z rs) e) :
    p.push (f.comp g) = (p.push f).comp (p.push g) :=
  Dab.sat_comp ..

lemma push_relax (h : d ≤ e) : p.push (f.relax h) = (p.push f).relax h :=
  Dab.sat_relax ..

lemma push_zero : p.push (0 : Sat (origin W w ps) (origin W y qs) d) = 0 :=
  Dab.sat_zero ..

lemma push_add (g : Sat (origin W w ps) (origin W y qs) d) :
    p.push (f+g) = p.push f + p.push g :=
  Dab.sat_add ..

lemma push_ofNat (a : origin W w ps ⟶ origin W y qs) :
    p.push (.ofNat a) = .ofNat (p.pushMap a) :=
  Dab.sat_ofNat ..

variable {f}

lemma push_refines {g : Sat (origin W w ps) (origin W y qs) e} {a}
    (h : f.Refines g a) : (p.push f).Refines (p.push g) a :=
  Dab.sat_refines _ _ _ h

lemma restrict (h : QSlot.Restr (W.XG (.clear _) w) ps qs) :
    QSlot.Restr (p.pa w) ps qs :=
  (p.dab w).restrict h

lemma pushMap_res (h : QSlot.Restr (W.XG (.clear _) w) ps qs) :
    p.pushMap (QSlot.res _ _ _ h) = QSlot.res _ _ _ (p.restrict h) :=
  Dab.map_res ..

lemma push_descend (f : Sat (origin W w ps) (origin W y ps) d)
    (h : QSlot.Restr (W.XG (.clear _) w) ps qs)
    (h' : QSlot.Restr (W.XG (.clear _) y) ps qs) :
    p.push (f.descend h h') = (p.push f).descend (p.restrict h) (p.restrict h') :=
  Dab.sat_descend ..

lemma push_slot (f : Sat (W.XG (.clear _) w) (W.XG (.clear _) y) d) :
    p.push (f.qslot ps) = (p.push (ps := []) (qs := []) f).qslot ps := by
  unfold push
  rw [da_nil, da_nil]
  exact Dab.sat_slot ..

/-! ### Further coefficients

Mainly when q factors strictly through p. -/

variable {Q : Type*} [Category.{0} Q] [Preadditive Q]

def extend (p : W.Paint P) (F : P ⥤ Q) [F.Additive] : W.Paint Q :=
  ⟨p.f ⋙ F⟩

structure Further (p : W.Paint P) (q : W.Paint Q) (F : P ⥤ Q) : Prop where
  eq : p.f ⋙ F = q.f

lemma further_extend (F : P ⥤ Q) [F.Additive] :
    p.Further (p.extend F) F :=
  ⟨rfl⟩

namespace Further
variable {p} {q : W.Paint Q} {F : P ⥤ Q} [F.Additive]
variable (h : p.Further q F) (w ps)
include h

lemma obs : p.obs ⋙ Obj.change F = q.obs :=
  (Obj.change_comp ..).symm.trans (Obj.change_congr h.eq)

lemma pa : (Sh.push (Obj.change F)).obj (p.pa w) = q.pa w := by
  rw [pa_def,pa_def,Sh.push_comp_obj h.obs.symm]

abbrev da : Dab (Obj.change F) (p.slot w ps) (q.slot w ps) :=
  (Dab.canon (h.pa w)).slot ps

abbrev txn : Txn (Obj.change F) (TMap.id W.T) (p.slot w ps) (q.slot w ps) :=
  (h.da w ps).txn

lemma txn_trans :
    q.txn w ps =
      ((p.txn w ps).trans (h.txn w ps)).changeF (eqToIso h.obs) := by
  rw [txn_eq,txn_eq]
  rw [txn, da, Dab.txn_slot_canon]
  exact Txn.canonSlot_trans ..

variable {w ps}
lemma push (f : Sat (origin W w ps) (origin W y qs) d) :
    (h.da w ps).sat (h.da y qs) (p.push f) = q.push f :=
  (Dab.canon_comp_slot_sat (p.pa_def w).symm (p.pa_def y).symm
     (h.pa w) (h.pa y) h.obs.symm f).symm

lemma rel_push (f : Sat (origin W w ps) (origin W y qs) d) :
    (h.txn w ps).Rel (h.txn y qs) (p.push f) (q.push f) := by
  rw [← h.push]
  exact Dab.rel ..

end Further


/-! ### Via a Glass -/

structure Via (p : W.Paint P) (g : Glass C.R) (F : W.vpG g ⥤ P) : Prop where
  eq : g.pushVP W ⋙ F = p.f

namespace Via
variable {p} {g : Glass C.R} {F : W.vpG g ⥤ P} [F.Additive]
variable (h : p.Via g F) (w ps)
include h

lemma obs : g.change W ⋙ Obj.change F = p.obs :=
  (Obj.change_comp ..).symm.trans (Obj.change_congr h.eq)

lemma pa : (Sh.push (Obj.change F)).obj (W.XG g w) = p.pa w := by
  rw [pa_def, Sh.push_comp_obj h.obs.symm]
  rw [W.XG_clear, W.XG_def]

abbrev da : Dab (Obj.change F) (QSlot (W.XG g w) ps) (p.slot w ps) :=
  (Dab.canon (h.pa w)).slot ps

abbrev txn := (h.da w ps).txn

lemma txn_trans :
    p.txn w ps =
      ((Tray.pushSlot ⟨w,ps⟩ g).trans (h.txn w ps)).changeF (eqToIso h.obs) := by
  rw [txn_eq, txn, da, Dab.txn_slot_canon]
  exact Txn.canonSlot_trans ..

end Via

end
end Paint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
