module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Gauge


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

set_option maxHeartbeats 30000
open Time Divide

namespace SharedCat.Mer

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] {D : AddSubmonoid (Cut T)}
variable {X Y Z U V W : T ⥤ C}

lemma inverse_unique {f g : Mer D X Y} {a : Mer D Y X}
    (h : f.comp a = .id _ _) (k : a.comp g = .id _ _) : f = g :=
  calc
    _ = f.comp (a.comp g) := by rw [k,comp_id]
    _ = _ := by rw [← assoc,h,id_comp]

/-- Vertical compatibility of two scores. -/
def Vista (h : Mer D X U) (k : Mer D Y V) (a : Mer D X Y) (b : Mer D U V) :=
  a.comp k = h.comp b

lemma Vista.comp {h : Mer D X U} {k : Mer D Y V} {l : Mer D Z W}
    {a : Mer D X Y} {b : Mer D U V} {r : Mer D Y Z} {s : Mer D V W}
    (t : Vista h k a b) (v : Vista k l r s) : Vista h l (a.comp r) (b.comp s) := by
  rw [Vista,Mer.assoc,v,← Mer.assoc,t,Mer.assoc]

variable [Abelian C] {ps qs : List (Cut T)}

lemma view {h : QSlot.Restr X ps qs} {k : QSlot.Restr Y ps qs}
    {a : Mer D (QSlot X ps) (QSlot Y ps)} {b : Mer D (QSlot X qs) (QSlot Y qs)}
    (v : a.descend h k = b) : Vista (.res _ h) (.res _ k) a b := by
  rw [Vista, ← v,Mer.res_descend]

lemma desc_nat (D : AddSubmonoid (Cut T)) (h : QSlot.Restr X ps qs)
    (a : QSlot X ps ⟶ QSlot X ps) (b : QSlot X qs ⟶ QSlot X qs)
    (e : a ≫ QSlot.res _ _ _ h = QSlot.res _ _ _ h ≫ b) :
    (Mer.ofNat D a).descend h h = .ofNat _ b := by
  rw [Mer.ofNat,Mer.descend_ofSat,Mer.ofNat]
  apply congrArg
  refine (Sat.descend_eq_iff ..).mpr (fun x y hy => ?_)
  rw [Sat.ofNat_app,Sat.ofNat_app,← Category.assoc,← NatTrans.comp_app,← e,NatTrans.comp_app,
    Category.assoc,← NatTrans.naturality,Category.assoc]

end SharedCat.Mer

namespace P6.Rail

variable {C : Context} {I : Type} {u : I → ℝ} (P : Rail u)
variable {s : Finset ℝ} (z : C.Zone s)
variable {x y : (z.wx u).α → Wrd (z.wx u).I}
variable {ps qs rs : List (Cut (z.wx u).T)}

lemma shift_vista {a : (P.paint z).Tent x ps y qs} {b : (P.paint z).Tent x rs y rs}
    {h : QSlot.Restr ((P.paint z).pa x) ps rs}
    {k : QSlot.Restr ((P.paint z).pa y) qs rs}
    (v : Mer.Vista (.res _ h) (.res _ k) a b) :
    Mer.Vista (.res _ h) (.res _ k) (P.shiftMer z a) (P.shiftMer z b) := by
  rw [Mer.Vista,← P.shiftMer_res z h,← P.shiftMer_res z k,← P.shiftMer_comp,
    ← P.shiftMer_comp,v]

lemma descend_softMer (a : (z.ink u).Tent x ps y ps)
    (h : QSlot.Restr ((z.wx u).trunk x) ps qs)
    (k : QSlot.Restr ((z.wx u).trunk y) ps qs) :
    (P.softMer z a).descend ((P.paint z).restrict h) ((P.paint z).restrict k) =
      P.softMer z (a.descend ((z.ink u).restrict h) ((z.ink u).restrict k)) := by
  induction a using Mer.induction
  rw [softMer_ofSat,Mer.descend_ofSat,Mer.descend_ofSat,softMer_ofSat]
  exact congrArg _ (Dab.sat_descend ..).symm

end P6.Rail

namespace P4.Divide.Coast.Ferry

open P6

variable {C : Context} {I : Type} {u : I → ℝ} {P : Rail u}
variable {s : Finset ℝ} {z : C.Zone s}
variable {c : Coast (z.wx u)} {q : Edge (z.wx u).b.u}
variable {qs : List (Cut (z.wx u).T)}

variable (g : Beacon c.q q)
variable (rx : QSlot.Restr ((z.wx u).trunk c.X) (c.atSea q) qs)
variable (ry : QSlot.Restr ((z.wx u).trunk c.Y) (c.atSea q) qs)
variable (w : Phase.Window ((z.wx u).shelf qs c.Y) c.m.y c.m.x)

include g w in
lemma descend_tail :
    (Mer.ofNat (F := (z.ink u).slot c.Y (c.atSea q)) (G := (z.ink u).slot c.Y (c.atSea q))
        (z.wx u).punct (c.tailwind q)).descend
      ((z.ink u).restrict ry) ((z.ink u).restrict ry) =
      Phase.minus ((z.wx u).shelf qs c.Y) c.m.y c.m.x := by
  obtain ⟨h,k⟩ := c.inkWeather g
  refine Mer.desc_nat _ _ _ _ ?_
  erw [tailwind, c.m.steam_flip h k,Category.assoc,
    h.xp_natural (Phase.lit_tray w.blank) k.ymark w.mx,
    h.xp_natural_assoc (Phase.lit_tray w.blank) k.xmark w.my]
  rfl

variable {a : Cut (z.wx u).P}
variable (f : c.Ferry P a)
variable (l : Mer.Fee (z.wx u).punct (c.fee a).val)

include l g

lemma sea :
    (Mer.ofSat (z.wx u).punct f.there).descend
      (Press.more.restrict _) (Press.more.restrict _) =
    P.softMer z (((z.ink u).tent (Mer.ofSat _ (c.leverOn q))).comp
      (.ofNat _ (c.tailwind q))) := by
  rw [Mer.descend_ofSat,WX.Paint.tent_ofSat,Mer.ofNat,← Mer.ofSat_comp,P.softMer_ofSat]
  exact Mer.inverse_unique
    ((f.inverted.descend (Press.more.restrict _) (Press.more.restrict _)).mer l .zero)
    ((f.right g).mer .zero ((Translate.beam_fee c.m).add .zero))

include w in
lemma descend_there :
    (Mer.ofSat (z.wx u).punct f.there).descend
      ((P.paint z).restrict ((Press.more.restrict _).trans rx))
      ((P.paint z).restrict ((Press.more.restrict _).trans ry)) =
    P.softMer z (((z.ink u).tent (Mer.ofSat _ ((c.lever q).descend
      ((Press.head.restrict _).trans rx) ((Press.head.restrict _).trans ry)))).comp
      (Phase.minus ((z.wx u).shelf qs c.Y) c.m.y c.m.x)) := by
  have eq := congrArg (fun t => Mer.descend t ((P.paint z).restrict rx)
    ((P.paint z).restrict ry)) (f.sea g l)
  rw [Mer.descend_descend] at eq
  refine eq.trans ((P.descend_softMer z _ rx ry).trans (congrArg (P.softMer z) ?_))
  rw [Mer.descend_comp _ ((z.ink u).restrict ry)]
  refine congrArg₂ Mer.comp ?_ (descend_tail g ry w)
  rw [← WX.Paint.tent_descend _ _ rx ry, Mer.descend_ofSat, leverOn, Sat.descend_descend]

end P4.Divide.Coast.Ferry

namespace P6.Translate

open WX.Paint
variable {X : Stage} {A B : Spot X}

abbrev Stage.glaze (X : Stage) := X.zone.ink Trial.b.u

abbrev Stage.mirror (X : Stage) := Trial.p.rail.paint X.zone

namespace Spot.Peep

variable (p : B.Peep Trial.b)
variable {x y z : (X.W Trial.b).α → Wrd X.axes}

abbrev shade (a : Tent0 (X.W Trial.b) x p.pane y p.pane) :
    X.glaze.Tent x p.stack y p.stack :=
  X.glaze.tent (a.descend (QSlot.killed_of_subset _ p.pane_stack)
    (QSlot.killed_of_subset _ p.pane_stack))

lemma shade_desc {ps d}
    (a : Sat (origin (X.W Trial.b) x ps) (origin (X.W Trial.b) y ps) d)
    (u : QSlot.Restr ((X.W Trial.b).trunk x) ps p.pane)
    (v : QSlot.Restr ((X.W Trial.b).trunk y) ps p.pane) :
    p.shade (.ofSat _ (a.descend u v)) =
      X.glaze.tent (.ofSat _ (a.descend
        (u.trans (QSlot.killed_of_subset _ p.pane_stack))
        (v.trans (QSlot.killed_of_subset _ p.pane_stack)))) := by
  rw [shade,Mer.descend_ofSat,Sat.descend_descend]

lemma flute {ps qs d}
    (a : Sat (origin (X.W Trial.b) x ps) (origin (X.W Trial.b) y ps) d)
    (u : QSlot.Restr ((X.W Trial.b).trunk x) ps p.pane)
    (v : QSlot.Restr ((X.W Trial.b).trunk y) ps p.pane)
    (u' : QSlot.Restr ((X.W Trial.b).trunk x) ps qs)
    (v' : QSlot.Restr ((X.W Trial.b).trunk y) ps qs)
    (h : QSlot.Restr ((X.W Trial.b).trunk x) qs p.stack)
    (k : QSlot.Restr ((X.W Trial.b).trunk y) qs p.stack) :
    (X.mirror.tent (.ofSat _ (a.descend u' v'))).descend
      (X.mirror.restrict h) (X.mirror.restrict k) =
    Trial.p.rail.softMer X.zone (p.shade (.ofSat _ (a.descend u v))) := by
  rw [← WX.Paint.tent_descend _ _ h k, Mer.descend_ofSat, Sat.descend_descend,
    p.shade_desc, Rail.softMer_tent]

lemma shade_comp (a : Tent0 (X.W Trial.b) x p.pane y p.pane)
    (b : Tent0 (X.W Trial.b) y p.pane z p.pane) :
    p.shade (a.comp b) = (p.shade a).comp (p.shade b) := by
  rw [shade,Mer.descend_comp _ (QSlot.killed_of_subset _ p.pane_stack),
    WX.Paint.tent_comp]

/-- All relevant cuts at a spot restrict further to the peep. -/
def Out (A : Spot X) : Prop :=
  ∀ ⦃w⦄, (X.W Trial.b).Valid w →
    QSlot.Restr ((X.W Trial.b).trunk w) (A.cuts Trial.b) p.stack

lemma outer : p.Out B :=
  fun _ _ => QSlot.killed_of_subset _ p.cuts_sub

abbrev ray (i) (h : p.Out A) :
    Phase.Prism Trial.p.rail ((A.atTag i).tray Trial.b) (p.tray A i) :=
  .res _ (X.mirror.restrict (h ((A.atTag i).valid Trial.b)))

end Spot.Peep

namespace Flare

variable {p : B.Peep Trial.b} (f : Flare p A) (h : p.Out A)
variable (t : A.Tune Trial.p)

include f in
lemma window (D : Spot X) :
    Phase.Window (p.tray D true) X.center A.pivot :=
  p.window true _ (List.mem_cons_of_mem _ List.mem_cons_self) f.tips

abbrev fee (p : B.Peep Trial.b) (A : Spot X) :=
  Phase.minus (p.tray A true) X.center A.pivot

abbrev note :=
  Trial.p.rail.softMer X.zone ((p.shade f.needle).comp (fee p A))

lemma listen_lever :
    (Mer.ofSat (X.W Trial.b).punct t.ferry.there).descend
      (X.mirror.restrict ((Press.more.restrict _).trans (f.sea (A.split_valid Trial.b))))
      (X.mirror.restrict ((Press.more.restrict _).trans (f.sea ((A.atTag true).valid _)))) =
    Trial.p.rail.softMer X.zone ((p.shade f.lever).comp (fee p A)) := by
  refine (t.ferry.descend_there f.pulse (f.sea (A.split_valid Trial.b))
    (f.sea ((A.atTag true).valid _)) (f.window A) t.bound).trans ?_
  exact congrArg _ (congrArg (Mer.comp · (fee p A)) (p.shade_desc _ _ _).symm)

lemma listen_fork :
    (Mer.ofSat (X.W Trial.b).punct (A.forkLit Trial.p)).descend
      (X.mirror.restrict (h ((A.atTag false).valid _)))
      (X.mirror.restrict (h (A.split_valid Trial.b))) =
    Trial.p.rail.softMer X.zone (p.shade (.ofSat _ (A.fuse Trial.b p.pane))) := by
  rw [Spot.forkLit,← WX.Paint.tent_ofSat]
  exact p.flute _ _ _ _ _ (h ((A.atTag false).valid _)) (h (A.split_valid Trial.b))

lemma tune :
    Mer.Vista (p.ray false h) (p.ray true h) t.liftUp f.note := by
  rw [t.liftUp_eq,note,needle,p.shade_comp,Mer.assoc,Rail.softMer_comp]
  refine Mer.Vista.comp (Mer.view (listen_fork h)) (Mer.view ?_)
  exact (Mer.descend_descend ..).trans (f.listen_lever t)

end Flare

namespace Passage

variable (e : Passage A B)
variable (p : B.Peep Trial.b) (i : Bool)

include e in
lemma inner : p.Out A :=
  fun _ hw => (e.cuts_restr _ hw).trans (p.outer hw)

abbrev under : Phase.Prism Trial.p.rail (p.tray A i) (p.tray B i) :=
  Trial.p.rail.softMer X.zone (p.shade (e.foil i p))

abbrev front := (e.under p i).comp (e.ring i p)

private lemma from_before {C : Context} {W : WX C}
    {D : Type*} [Category.{0} D] [Preadditive D] (m : W.Paint D)
    {x y ps qs rs}
    (u : QSlot.Restr (W.trunk x) ps qs)
    {d} (a : Sat (origin W x qs) (origin W y qs) d)
    (v : QSlot.Restr (m.pa x) qs rs)
    (w : QSlot.Restr (m.pa y) qs rs)
    {b}
    (k : (m.tent (.ofSat _ a)).descend v w = b) :
    Mer.Vista (.res _ ((m.restrict u).trans v)) (.res _ w)
      (m.tent (.ofSat _ (a.prepend (QSlot.res _ _ _ u)))) b := by
  rw [Mer.ofSat_prepend,← Mer.res, WX.Paint.tent_comp, WX.Paint.tent_res,
    Mer.Vista, Mer.assoc, ← k, ← Mer.res_descend v, ← Mer.assoc, Mer.res_res]

lemma look_raw :
    Mer.Vista (p.ray i (e.inner p)) (p.ray i p.outer) (e.breeze i) (e.under p i) :=
  from_before _ _ _ _ _ (p.flute _ _ _ _ _
    (p.outer ((A.atTag i).valid Trial.b)) (p.outer ((B.atTag i).valid Trial.b)))

lemma look :
    Mer.Vista (p.ray i (e.inner p)) (p.ray i p.outer) (e.wind i) (e.front p i) :=
  (e.look_raw p i).comp (Mer.view rfl)

lemma look_shift :
    Mer.Vista (p.ray i (e.inner p)) (p.ray i p.outer)
      (Avatar.shift (e.wind i)) (Trial.p.rail.shiftMer X.zone (e.front p i)) :=
  Trial.p.rail.shift_vista X.zone (e.look p i)

variable (a : Flare p A) (b : Flare p B)

lemma triangle :
    (e.front p false).comp b.note =
      a.note.comp (Trial.p.rail.shiftMer X.zone (e.front p true)) := by
  refine (e.refracts p).square (V := p.tray A false) (a.window A) (a.window B)
    (a := p.shade (e.foil false p)) (c := p.shade a.needle)
    (b := p.shade (e.foil true p)) (d := p.shade b.needle) ?_
  rw [← p.shade_comp, ← p.shade_comp, Flare.square]

lemma square (g : A.Tune Trial.p) (h : B.Tune Trial.p) :
    (e.wind false).comp h.liftUp = g.liftUp.comp (Avatar.shift (e.wind true)) := by
  refine e.detect (fun d => ?_)
  obtain ⟨p,a,b⟩ := d
  exact ((e.look p false).comp (b.tune p.outer h)).trans
    ((congrArg _ (e.triangle p a b)).trans
      (((a.tune (e.inner p) g).comp (e.look_shift p true)).symm))

lemma harmony (g : A.Tune Trial.p) (h : B.Tune Trial.p) :
    Spot.Matches g.liftUp h.liftUp e.adm.le :=
  ⟨_,e.wind_model,e.square g h⟩

end Passage

theorem achieved (X : Stage) : Nonempty X.Certificate := by
  choose t ok using fun A : Spot X => A.hasTune (tariff_offers X.C)
  exact certificate_of_key (fun A => (t A).liftUp) ok (fun _ _ _ hb {_} i =>
    Passage.harmony ⟨_,i,hb⟩ _ _)

end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
