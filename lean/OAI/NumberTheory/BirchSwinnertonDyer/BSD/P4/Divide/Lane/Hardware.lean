module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Sonar.Sonar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Frames and pins

Slicing gives splitting by a pairwise guard. Forest slots (edge and
source pin) will be the regular slots needed for patching. These facts
are used both in the archimedean realizations and on the sensor side.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist QSlot
open scoped Cut

namespace Lane

variable {C : Context} {W : WX C}
variable (m : Lane W) {w : W.α → Wrd W.I} {p : Edge W.b.u}
variable {ι : Type} [Fintype ι] (h : Pattern W.b.u ι)

/-! ## Source pins -/

private lemma edge_rooted (hp : Seam.Short W.b.u p.val.val) :
    W.Rooted false [m.e p] [m.y] :=
  Rooted.edge m.ne (.seam _ (Ctrl.Capped.of_edge hp))

private lemma forest (hp : Seam.Short W.b.u p.val.val) (a : Money W.b.u) :
    W.Forest false [pay m.x a,m.e p] :=
  ((m.edge_rooted hp).cons_mark (Mark.pin (i:=m.x) a.cut) (by simp [m.ne.symm])).forest

public lemma reg_coin (hp : Seam.Short W.b.u p.val.val)
    (hw : W.Valid w) (a : Money W.b.u) (N) :
    Reg ((sea W N w).slot [m.e p]) (pay m.x a) :=
  reg_sea _ ((W.loose_ord _).regular hw (m.forest hp a)).head

public abbrev panel : Panel ι W.T :=
  ⟨m.e h.total, fun j => m.e (h.p j), fun j => m.e_mono (h.le_total j), m.bill h⟩

public lemma page_slot (hw : W.Valid w) : W.station.Slot [(m.panel h).page] w :=
  (W.loose_ord _).solid (x:=⟨_,_⟩) hw (m.edge_rooted h.short_total).forest

public lemma page_blank (hw : W.Valid w) (g : Glass C.R) :
    (⟨w,[(m.panel h).page]⟩ : W.Tray).BlankG g :=
  (W.loose_ord _).blankG hw (m.edge_rooted h.short_total).forest

variable {k : Cut W.T} {a : Money W.b.u}

private lemma pin_tree (hk : k = pay m.x a) : W.Forest false [(m.panel h).page,k] :=
  hk.symm ▸ (m.forest h.short_total a).perm (List.Perm.swap ..)

public lemma pin_slot (hw : W.Valid w) (hk : k = pay m.x a) :
    W.station.Slot [(m.panel h).page,k] w :=
  (W.loose_ord _).solid (x:=⟨_,_⟩) hw (m.pin_tree h hk)

private lemma push_cart {I T D E : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Category* E] {F : Sh I T D} {p q}
    [Abelian E] [Abelian D]
    (h : CartSq F p q) (K : D ⥤ E) [PreservesFiniteLimits K] :
    CartSq ((Sh.push K).obj F) p q := by
  let H := (Functor.whiskeringRight (Chart I) D E).obj K
  have : PreservesFiniteLimits H := by constructor; intro; intros; unfold H; infer_instance
  exact h.map H

public lemma pin_blank (hw : W.Valid w) (hk : k = pay m.x a) (g : Glass C.R) :
    (⟨w,[(m.panel h).page,k]⟩ : W.Tray).BlankG g :=
  (W.loose_ord _).blankG hw (m.pin_tree h hk)

public lemma pin_cart (hw : W.Valid w) (hk : k = pay m.x a)
    {b c : Money W.b.u} (e : ∀ i v, b.fee i v = 0 ∨ c.fee i v = 0) :
    CartSq ((sky W w).slot [(m.panel h).page,k]) (pay m.x b) (pay m.x c) :=
  push_cart (((W.loose_ord _).regular hw (m.pin_tree h hk)).crt
    (W.isPMatG _ hw).toIsSheaf ((W.frameG _ hw).sliced.cr _ (b.apart_cut c e))).1 _

omit [Fintype ι] in
private lemma off_reg {ps} (hw : W.Valid w) (ht : W.Forest false ps) {b : Money W.b.u}
    (e : ∀ i v, a.fee i v = 0 ∨ b.fee i v = 0) (mem : pay m.x a ∈ ps) :
    Reg ((sea W h.N w).slot ps) (pay m.x b) := by
  apply reg_sea
  intro d
  have : IsIso (inc (QSlot (W.XQ w) ps) (pay m.x b) d) :=
    ((W.loose_ord _).regular hw ht).iso_of_mem (W.isPMatG _ hw).toIsSheaf mem
      ((W.frameG _ hw).sliced.cr _ (a.apart_cut b e)) d
  infer_instance

public lemma pin_off (hw : W.Valid w) (hk : k = pay m.x a)
    {b : Money W.b.u} (e : ∀ i v, a.fee i v = 0 ∨ b.fee i v = 0) :
    Reg ((sea W h.N w).slot [(m.panel h).page,k]) (pay m.x b) :=
  m.off_reg h hw (m.pin_tree h hk) e (by rw [← hk]; simp)

/-! ## Pairwise guarding and splitting -/

private lemma page_sum : (m.panel h).page = ∑ i, (m.panel h).leaf i :=
  map_sum m.eHom _ _

private lemma panel_fee : (m.panel h).fee = Fintype.card ι • pay m.x h.guardFee :=
  map_nsmul _ _ _

public lemma split (hw : W.Valid w) (g : Glass C.R) :
    Nonempty ((m.panel h).Split (Deck.plain (W.XG g w))) := by
  have rule {i j : ι} (ne : i ≠ j) : FrameRule
      (seamCut m.y m.x (h.p j)) (seamCut m.y m.x (h.p i))
      (unaryCut m.x h.guardFee.cut) :=
    .costEdges m.ne (h.short _) (h.short _) (h.disjoint ne.symm)
      (fun k => ⟨_,rfl,h.guards ne.symm k⟩)
  let f := (W.frameG g hw).sliced
  let sh := (W.isPMatG g hw).toIsSheaf
  refine Panel.nonempty_split _ _ (m.page_sum h) (m.panel_fee h).ge
    (fun _ _ ne => (sh.regular (f.clean_guard (rule ne))).head)
    (fun _ _ ne => sh.killed_qslot (sh.regular (f.clean_guard (rule ne))) (f.guarded (rule ne)).guard)
    ((W.loose_ord _).regular hw (m.forest h.short_total _)).head

variable (s : W.Probe)

public abbrev sensor := Sonar.panel (m.panel h) s

public lemma sensor_edge (p : Edge W.b.u) :
    Sonar.cut s (m.e p) = edgeCut m.y m.x (strip p s.i) :=
  WX.tw_edgeCut ..

public lemma sensor_leaf (i : ι) :
    (m.sensor h s).leaf i = edgeCut m.y m.x (strip (h.p i) s.i) :=
  m.sensor_edge s _

public abbrev atPole (v : Money W.b.u) (i : W.α) : Cut Pole :=
  ⟨_,v.cut.property i⟩

public lemma sensor_pin (v : Money W.b.u) :
    Sonar.cut s (pay m.x v) = STw.ordPin s.p m.x (atPole v s.i) :=
  WX.tw_pinCut ..

private lemma pair_probe (z : Wrd W.I) {i j : ι} (ne : i ≠ j) :
    Reg (QSlot (s.sense.X z) [(m.sensor h s).leaf i]) ((m.sensor h s).leaf j) ∧
      Killed (QSlot (s.sense.X z) [(m.sensor h s).leaf j,(m.sensor h s).leaf i])
        (Sonar.cut s (pay m.x h.guardFee)) := by
  have rule : FrameRule
      (seamCut m.y m.x (strip (h.p j) s.i))
      (seamCut m.y m.x (strip (h.p i) s.i))
      (unaryCut m.x ((TMap.ofHom (ordinary (P3.RefinedPole s.p))).cut (atPole h.guardFee s.i))) :=
    .costEdges m.ne ((h.short _).compact _) ((h.short _).compact _)
      (h.disjoint ne.symm _) ⟨_,rfl,h.guards ne.symm _⟩
  let f := (s.sense.sliceFrame z).sliced
  let sh := (s.sense.isPMat z).toIsSheaf
  rw [sensor_pin,sensor_leaf,sensor_leaf]
  let r := sh.regular (f.clean_guard rule)
  exact ⟨r.head,sh.killed_qslot r (f.guarded rule).guard⟩

public lemma split_probe (hw : W.Valid w) :
    Nonempty ((m.sensor h s).Split (Sonar.ping s w)) := by
  have t : W.station.Slot [(m.panel h).fee,(m.panel h).page] w :=
    (W.loose_ord _).solid (x:=⟨_,_⟩) hw (m.forest h.short_total _)
  apply Panel.nonempty_split _ (Sonar.cut s (pay m.x h.guardFee))
  · exact (congrArg (Sonar.cut s) (m.page_sum h)).trans (map_sum _ _ _)
  · exact ((congrArg (Sonar.cut s) (m.panel_fee h)).trans (map_nsmul _ _ _)).ge
  · exact fun _ _ ne => (m.pair_probe h s _ ne).1
  · exact fun _ _ ne => (m.pair_probe h s _ ne).2
  · exact (t.regSense s).head

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
