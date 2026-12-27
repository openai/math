module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Loose.Touch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Seams
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr

/-!
# Separation after tensoring a narrow interval

Input to the gap argument. Also general utilities about testing
a cut for invertibility via high represented sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.WX

open P2 Log SharedCat QSlot Filter LegTwist

variable {C : Context} {W V : WX C} {g g' : Glass C.R}

variable {X : Sh W.I W.T (Obj (W.vpG g))}
variable {Y : Sh V.I V.T (Obj (V.vpG g'))}

/-- Representing a section increase by the given VP arrow.
No concentration necessary for this witness. -/
structure Ticket (X : Sh W.I W.T (Obj (W.vpG g))) (p : Cut W.T)
    (d : W.T) {x y : W.vpG g} (f : x ⟶ y) where
  src : RepBy ((Γ X).obj (d-p.val)) x
  tgt : RepBy ((Γ X).obj d) y
  rel : src.Rel tgt (inc (Γ X) p d) f

variable {p : Cut W.T} {q : Cut V.T} {d : W.T} {e : V.T}
    {x y : W.vpG g} {f : x ⟶ y}

private lemma pre_rel {D : Type*} [Category* D] [Preadditive D]
    {X Y X' Y' : Obj D} {x y : D} {r : RepBy X x} {t : RepBy Y y}
    {f g a} (h : r.Rel t f a) (u : X ≅ X') (v : Y ≅ Y') (e : f ≫ v.hom = u.hom ≫ g) :
    (r.pre u.symm).Rel (t.pre v.symm) g a := by
  rw [RepBy.Rel, ← cancel_epi u.hom, ← Category.assoc, ← e]
  simpa using h.hom

@[no_expose]
def Ticket.trans (h : Ticket X p d f)
    {F : W.vpG g ⥤ V.vpG g'} [F.Additive] {τ : TMap W.T V.T}
    (S : Txn (Obj.change F) τ X Y) (hp : τ.cut p = q) (hd : τ d = e) :
    Ticket Y q e (F.map f) := by
  have hsrc : τ (d-p.val) = e-q.val := by rw [τ.sub, hd, ← hp]; rfl
  exact ⟨_, _, pre_rel (h.rel.change F) (S.appTo hsrc) (S.appTo hd)
    (S.naturalityTo _ _ _ _)⟩

lemma Ticket.iso_iff (h : Ticket X p d f) :
    IsIso f ↔ IsIso (inc (Γ X) p d) := by
  rw [← isIso_comp_right_iff _ h.tgt.iso.hom, h.rel.hom, isIso_comp_left_iff]
  exact (isIso_iff_of_reflects_iso f (reps _)).symm

lemma Ticket.iso (h : Ticket X p d f) (hp : UnitCut X p) : IsIso f :=
  h.iso_iff.mpr ((hp.map _).inc_iso _)

/-- High ticket criterion. -/
lemma unit_high (hx : IsPMat W.rays X)
    (h : ∀ᶠ d in W.rays.high,
      ∀ {x y : W.vpG g} {f : x ⟶ y}, Ticket X p d f → IsIso f) :
    UnitCut X p := by
  have hs : W.rays.IsSheaf (Sat.translateBack p.val ⋙ X) := by
    rw [show Sat.translateBack p.val = (TMap.translate (-p.val)).functor from
      CategoryTheory.Functor.ext (fun _ => sub_eq_add_neg _ _) (fun _ _ _ => Subsingleton.elim ..)]
    exact hx.toIsSheaf.translate _
  refine hs.isIso_of_high hx.toIsSheaf ?_
  filter_upwards [h, hx.repr_high, (W.rays.high_shift (-p.val)).eventually hx.repr_high]
    with d hd ht hs
  rw [← sub_eq_add_neg] at hs
  obtain ⟨x, ⟨r⟩⟩ := RepBy.exists_repBy hs
  obtain ⟨y, ⟨t⟩⟩ := RepBy.exists_repBy ht
  have h' : Ticket X p d (r.send t (inc (Γ X) p d)) := ⟨r, t, r.rel_send ..⟩
  exact h'.iso_iff.mp (hd h')

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep

abbrev legSlot (W : WX C) (g : Glass C.R) (w : W.α → Wrd W.I)
    (i : W.I) (p : Cut W.L) :=
  QSlot (W.XG g w) [legCut i p]

variable {w : W.α → Wrd W.I} {i j : W.I} (hw : W.Valid w)

abbrev BandTicket (W : WX C) (g : Glass C.R) (w : W.α → Wrd W.I)
    (i : W.I) (A B : Band W.b) :=
  Ticket (W.legSlot g w i A.cut) (legCut i B.cut)

abbrev legTray (W : WX C) (w : W.α → Wrd W.I) (i : W.I) (p : Cut W.L) :
    W.Tray := ⟨w, [legCut i p]⟩

include hw in
lemma leg_blank (hl : W.Loose g) (i : W.I) (p : Cut W.L) :
    (W.legTray w i p).BlankG g := ⟨hw, regular_singleton.mpr (hl.reg_leg hw _ _)⟩

variable {A B : Band W.b}
abbrev Step.band (s : W.Step V) (A : Band W.b) := A.reindex s.r s.linLe

lemma Step.tm_band (s : W.Step V) (i : W.I) (A : Band W.b) :
    s.tm.cut (legCut i A.cut) = legCut (s.e i) (s.band A).cut :=
  s.tm_legCut i A.cut

@[no_expose]
def BandTicket.step (s : W.Step V) (hl : W.Loose g) (hl' : V.Loose g)
    (k : BandTicket W g w i A B d f) :
    BandTicket V g (s.word w) (s.e i) (s.band A) (s.band B) (s.tm d)
      ((s.pullG g).map f) :=
  k.trans (s.slotTxnG (leg_blank hw hl i A.cut)
    (leg_blank (s.valid hw) hl' (s.e i) (s.band A).cut)
    ⟨rfl, .of_eq (congrArg (fun p => [p]) (s.tm_band ..))⟩) (s.tm_band ..) rfl

/- Pair regularity for two legs. -/
include hw in
lemma leg_leg (hl : W.Loose g) (hne : i ≠ j)
    (A Z : Cut W.L) : Reg (W.legSlot g w j Z) (legCut i A) :=
  (hl.regular hw (show W.Forest true [legCut i A, legCut j Z] from
    ⟨[i, j], 0, .cons (.mark (.leg _ rfl)) (by simp [hne])
      (.cons (.mark (.leg _ rfl)) (by simp) .nil)⟩)).head

/-- Length and location test for the auxiliary interval. -/
def Narrow {α : Type} {b : Budget α} (Z : Band b) : Prop :=
  ∃ l r, (∀ t, l ≤ Z.lo t) ∧ (∀ t, Z.hi t ≤ r) ∧
    (∀ t, Z.hi t - Z.lo t ≤ mesh b t / 4)

include hw in
lemma double_unit (hne : i ≠ j) (A B Z : Band W.b) (hg : A.Gap B (mesh W.b))
    (hz : Narrow Z) :
    UnitCut (QSlot (W.legSlot (.rat _) w j Z.cut) [legCut i A.cut]) (legCut i B.cut) := by
  obtain ⟨l, r, hl, hr, hz⟩ := hz
  obtain ⟨p, q, m, hp, hq, ha, hg, pa, qb, hpin, hpr⟩ := gap_geometry A B Z hg l r hl hr hz
  have hs := (W.isPMatG (.rat _) hw).toIsSheaf
  have fr := (W.frameG (.rat _) hw).sliced
  have t := FrameRule.costEdges (p := m) (s := p) (t := q) hne hp hq ha hg
  have reg : Regular (W.XG (.rat _) w) [edgeCut i j p, edgeCut i j q] :=
    hs.regular (fr.clean_guard t)
  have rq := (reg.subperm (List.Perm.swap _ _ []).subperm).head
  have k : Killed (QSlot (W.XG (.rat _) w) [edgeCut i j p, edgeCut i j q]) (pinCut j m) :=
    hs.killed_qslot reg (fr.guarded t).2
  refine UnitCut.two_step (leg_leg hw W.loose_rat hne _ _) rq
    (W.loose_rat.thick hw hne p A.cut Z.cut ?_)
    (W.loose_rat.thick hw hne q B.cut Z.cut ?_)
    (k.res (killed_of_subset _ (List.Perm.swap _ _ []).subset))
    ((W.unpinned_rat Z.cut m hpin hpr).pin W.loose_rat hw j)
  · exact fun t => ⟨_, _, _, _, 1, 1, A.le t, Z.le t, (one_smul ..).symm, (one_smul ..).symm,
      fun s h x hz => by simpa using pa t s h x hz⟩
  · exact fun t => ⟨_, _, _, _, 1, 1, B.le t, Z.le t, (one_smul ..).symm, (one_smul ..).symm,
      fun s h x hz => by simpa using qb t s h x hz⟩

include hw in
lemma Along.gap_leaf (a : W.Along) (hg : A.Gap B (mesh W.b))
    {x y : W.vpG (.rat _)} {f : x ⟶ y}
    (k : BandTicket W (.rat _) w i A B d f)
    {Z : Band W.b} (hz : Narrow Z)
    {e : a.right.wx.T} {v : a.right.wx.vpG (.rat _)}
    (r : RepBy (((a.tray Z.cut).box e).secG (.rat _)) v) :
    IsIso (((a.tensor (.rat _)).right v).map f) := by
  obtain ⟨t⟩ := a.frozen hw Z.cut a.right.wx.loose_rat a.both.loose_rat r
  have hg' := a.step.valid hw
  have hx := W.isPMatG (.rat _) hw
  have hy := (a.onTray_blank hw Z.cut a.both.loose_rat).pm
  have cut (D : Band W.b) : ((a.left.joinMap a.right).right e).cut (legCut i D.cut) =
      legCut (a.left.e i) D.cut :=
    a.step.tm_band i D
  have hne := a.ne_top i
  have hd := t.descends (a.left.raysRight a.right e) hx.toIsWeak hy.toIsWeak hx.conc_high
    (regular_singleton.mpr (W.loose_rat.reg_leg hw i A.cut))
    (regular_singleton.mpr (leg_leg hg' a.both.loose_rat hne A.cut Z.cut))
    (by simp [cut])
  exact (k.trans (t.qslot hd) (cut B) rfl).iso (double_unit hg' hne A B Z hg hz)

/-! ## More ticket operations -/

abbrev BandUnit (W : WX C) (g : Glass C.R) (w : W.α → Wrd W.I)
    (i : W.I) (A B : Band W.b) :=
  UnitCut (W.legSlot g w i A.cut) (legCut i B.cut)

/- Test separation of arbitrary legs only on band subcuts. -/
include hw in
lemma unit_of_band (hl : W.Loose g) (hb : W.b.Light) (L M : Cut W.L)
    (h : ∀ A B : Band W.b, A.cut ≤ L → B.cut ≤ M → BandUnit W g w i A B) :
    UnitCut (W.legSlot g w i L) (legCut i M) := by
  have hc0 : (legCut i 0 : Cut W.T) = 0 := Subtype.ext (map_zero (oneLeg i))
  have hc L M : (legCut i (L + M) : Cut W.T) = legCut i L + legCut i M :=
    Subtype.ext (map_add (oneLeg i) _ _)
  unfold legSlot
  apply Band.sum_induction hb L
  · rw [hc0]
    exact .slot_zero ..
  · intro a b ha hb
    rw [hc]
    exact .slot_add (hl.reg_leg hw _ _) ha hb
  · intro A hA
    apply Band.sum_induction hb M
    · rw [hc0]; exact .zero _
    · intro a b ha hb
      rw [hc]
      exact ha.add hb
    · exact fun B hB => h A B hA hB

@[no_expose]
def BandTicket.more (k : BandTicket W g w i A B d f)
    (t : g.Over) :
    BandTicket W (g.trans t) w i A B d ((t.pushVP W).map f) :=
  k.trans ((W.legTray w i A.cut).moreSlot g t) rfl rfl

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
