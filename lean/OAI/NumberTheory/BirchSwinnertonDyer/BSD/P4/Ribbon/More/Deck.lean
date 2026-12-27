module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorMove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.PeelBox.PeelSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlainSee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorNominal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPair

/-!
# An exterior singleton scene

A `Deck` presents all peels of the wire systems between a
fixed ribbon and this ribbon with plain spectators. We may pass
to such paired windows simultaneously for two ribbon pairs.

The knot squares of `Moves` reduce to local squares here. In
particular for simultaneous sailors it suffices to check compatibility
of the nominal formulas across peels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More

open P2 Log _root_.CategoryTheory CategoryTheory WX Limb SharedCat

variable {C : Context} {X Y X' Y' : Ribbon} {D D' : C.R.Rect}
variable {W : WX C} (i : W.α) (L M : W.Limb)
variable {p p' : L.wx.Pose} {q q' : W.Pose}

abbrev fringeBox (D : C.R.Rect) : M.wx.Box :=
  M.wx.rectBox (M.wx.rectPole i D)

structure Deck (_h : More C X D Y)
    (_hx : p.Lays (fun _ => X)) (_hy : q.Lays (fun _ => Y)) : Prop where
  apart : L.Apart M
  covers : M.wx.Covers D.live i

variable {i L M}
variable {h : More C X D Y} {h' : More C X' D' Y'}
variable {hx : p.Lays (fun _ => X)} {hy : q.Lays (fun _ => Y)}
variable {hx' : p'.Lays (fun _ => X')} {hy' : q'.Lays (fun _ => Y')}
variable {P : Prop}

lemma decks (h : More C X D Y) (h' : More C X' D' Y')
    (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live))
    (k : ∀ (W : WX C) (i : W.α) (L M : W.Limb)
      (p p' : L.wx.Pose) (q q' : W.Pose)
      (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y))
      (hx' : p'.Lays (fun _ => X')) (hy' : q'.Lays (fun _ => Y')),
      h.Deck i L M hx hy → h'.Deck i L M hx' hy' → P) : P := by
  have yt : C.Block (Y.axes C) := by rw [h.axes]; exact h.src_block.union h.plain.block
  have yt' : C.Block (Y'.axes C) := by rw [h'.axes]; exact h'.src_block.union h'.plain.block
  apply (h.src_block.union h'.src_block).pair (h.plain.block.union h'.plain.block) d (yt.union yt')
  intro W i L M a x z y
  obtain ⟨_,hx⟩ := (x.mono Set.subset_union_left).lays h.src
  obtain ⟨_,hx'⟩ := (x.mono Set.subset_union_right).lays h'.src
  obtain ⟨_,hy⟩ := (y.mono Set.subset_union_left).lays h.tgt
  obtain ⟨_,hy'⟩ := (y.mono Set.subset_union_right).lays h'.tgt
  exact k W i L M _ _ _ _ hx hy hx' hy'
    ⟨a,z.mono Set.subset_union_left⟩ ⟨a,z.mono Set.subset_union_right⟩

lemma with_deck (h : More C X D Y)
    (k : ∀ (W : WX C) (i : W.α) (L M : W.Limb) (p : L.wx.Pose) (q : W.Pose)
      (hx : p.Lays (fun _ => X)) (hy : q.Lays (fun _ => Y)), h.Deck i L M hx hy → P) : P := by
  apply h.decks h (h.crossed h)
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ a _ => k _ _ _ _ _ _ _ _ a

namespace Deck

variable (t : h.Deck i L M hx hy)
include t

lemma one : Subsingleton W.α := t.covers.one

lemma light : W.b.Light :=
  have := t.one
  W.b.light_finite

lemma plots : M.wx.PlotsRect (M.wx.rectPole i D) (fun _ => D) :=
  t.covers.plots h.plain

lemma sees : (fringeBox i M D).Sees i (C.plain D) := t.plots.sees i

-- keep t for convenient inference t.root
omit t in
lemma root : (t : h.Deck i L M hx hy) → L.step.e p.root = q.root := by
  intro _
  apply (W.k i).injective
  rw [hy.root,L.step.eq]
  exact (hx.root i).trans h.root.symm

lemma solid : M.wx.unitTray.Solid :=
  M.wx.station.slot_nil.mpr t.sees.blank.valid

lemma peelE {a : W.Cap} (ha : (X.wide C).High (a i)) :
    PeelBox L M (hx.wireBox.boxE a) (fringeBox i M D) (hy.wireBox.boxE a) :=
  .of_peel (hx.records.seesE a i ha) t.sees (hy.records.seesE a i (h.high ha))
    t.one t.apart (h.PeelE ha)

lemma peelB (v : W.Plc) (k l : W.Depth) :
    PeelBox L M (hx.wireBox.boxB v k l) (fringeBox i M D) (hy.wireBox.boxB v k l) :=
  .of_peel ((hx.records.capturesB v k l).sees i) t.sees ((hy.records.capturesB v k l).sees i)
    t.one t.apart (h.PeelB ..)

lemma peel : PeelTray L M hx.box.toTray M.wx.unitTray hy.box.toTray := by
  obtain ⟨a,ha,-⟩ := (X.wide C).exists_high_ge 0
  exact (t.peelE (a := .const _ a) ha).toPeelTray

abbrev stack := t.peel.stack hx.solid.blank t.solid.blank hy.solid.blank

variable (t' : h'.Deck i L M hx' hy')
include t'

/-- Exterior certificate with section witnesses. -/
lemma moves (f : C.specs.obj D ⟶ C.specs.obj D')
    (m : X.wide C ⟶ X'.wide C) (n : Y.wide C ⟶ Y'.wide C)
    (hf : h.CanMove f)
    (test : ∀ z, ∃ (a b : W.Cap) (_ : z ≤ a i) (ha : (X.wide C).High (a i))
      (hb : (X'.wide C).High (b i)), ∃ g j k,
      hx.OnE hx' a b (fun _ => m) g ∧
      t.sees.send t'.sees j = f ∧
      hy.OnE hy' a b (fun _ => n) k ∧
      (t.peelE ha).Square (t'.peelE hb)
        hx.solid.blank t.solid.blank hy.solid.blank
        hx'.solid.blank t'.solid.blank hy'.solid.blank g j k) :
    h.Moves h' f m n := by
  refine hf.of_onE _ _ _ fun z => ?_
  obtain ⟨a,b,le,ha,hb,_,_,_,g,j,k,e⟩ := test z
  exact ⟨_,_,le,ha,hb,g.allows i,k.allows i,
    ((t.peelE ha).eq_map (t'.peelE hb) t.one
      (hx.records.seesE a i ha) t.sees (hy.records.seesE a i (h.high ha))
      (hx'.records.seesE b i hb) t'.sees (hy'.records.seesE b i (h'.high hb))
      (g.sees i ha hb) j (k.sees ..) e).symm⟩

lemma refines (p : D ≤ D') : (fringeBox i M D).Refines (fringeBox i M D') :=
  .of_subset rfl ((LegTwist.rectangle_le_rectangle ..).mpr
    ((t.plots.le_iff t'.plots).mpr fun _ => p)) fun _ a => a

lemma sail {r s : W.α → Ration}
    {m : X.wide C ⟶ X'.wide C} {n : Y.wide C ⟶ Y'.wide C}
    {d e} {g : Sat hx.sys hx'.sys d} {k : Sat hy.sys hy'.sys e}
    (p : D ≤ D') (hf : h.CanMove (Box.inc C.specs p))
    (sm : hx.Sail hx' r (fun _ => m) g)
    (sn : hy.Sail hy' s (fun _ => n) k)
    (rel : t.stack.Rel t'.stack g (Sat.id _) k) :
    h.Moves h' (Box.inc C.specs p) m n := by
  refine t.moves t' _ _ _ hf fun z => ?_
  obtain ⟨a₀,ha,le⟩ := (X.wide C).exists_high_ge z
  let a : W.Cap := .const _ a₀
  obtain ⟨u,pu⟩ := sm.funded a
  obtain ⟨v,pv⟩ := sn.funded a
  obtain ⟨b₀,hb,ub⟩ := (X'.wide C).exists_high_ge (u i ⊔ v i)
  let b : W.Cap := .const _ b₀
  have ui (j) : u j ≤ b j := by rw [t.one.elim j i]; exact le_sup_left.trans ub
  have vi (j) : v j ≤ b j := by rw [t.one.elim j i]; exact le_sup_right.trans ub
  have pm := pu.weaken le_rfl ui
  have pn := pv.weaken le_rfl vi
  have w := t.refines t' p
  refine ⟨a,b,le,ha,hb,_,w.hom,_,sm.onE pm,
    (t.sees.send_res t'.sees w).trans (h.plain.res h'.plain p),sn.onE pn,?_⟩
  let fee := (t.peelE (a := a) ha).fee (t'.peelE (a := b) hb)
  let adv := (t.peel.qWeft hx.solid.blank t.solid.blank hy.solid.blank).rel_advance
    (t'.peel.qWeft hx'.solid.blank t'.solid.blank hy'.solid.blank)
    rel (sm.paid pm) (.nonneg _ (by rw [sub_zero]; exact sub_nonneg.mpr w.d)) (sn.paid pn) fee
  rw [Sat.advance_of_le (Sat.id _) (sub_nonneg.mpr w.d)] at adv
  rw [w.hom_map]
  exact (t.peelE (a := a) ha).square_of_sat (t'.peelE (a := b) hb)
    hx.solid.blank t.solid.blank hy.solid.blank
    hx'.solid.blank t'.solid.blank hy'.solid.blank adv (add_sub_cancel ..).le (add_sub_cancel ..).le

lemma goMatch (sx : X.star ≤ X'.star) :
    L.step.GoMatch hx hx' hy hy' := by
  refine ⟨t.root,t'.root,fun _ => h.coeff.symm,fun _ => h'.coeff.symm,fun j => ?_⟩
  have sy : Y.star ≤ Y'.star := by rwa [h.star,h'.star]
  exact (hx.edge_eq_connector _ sx).trans
    ((hy.edge_eq_connector _ sy).trans
      (congrArg₂ P3.Stars.Aster.connector h.star h'.star)).symm

omit t' in
lemma tag (x : Wrd Unit) :
    (h.tag x).Deck i L M
      (hx.tag (.const ..) (.inl t.light)) (hy.tag (.const ..) (.inl t.light)) :=
  ⟨t.apart,t.covers⟩

omit t' in
abbrev SquareB {h' : More C X' D Y'} (t' : h'.Deck i L M hx' hy')
    (v : W.Plc) (k l : W.Depth) (f g) :=
  (t.peelB v k l).Square (t'.peelB v k l)
    (hx.records.capturesB ..).sound.blank t.solid.blank (hy.records.capturesB ..).sound.blank
    (hx'.records.capturesB ..).sound.blank t'.solid.blank (hy'.records.capturesB ..).sound.blank
    f (𝟙 _) g

omit t' in
lemma bMoves {h' : More C X' D Y'} (t' : h'.Deck i L M hx' hy')
    {v : Place ℚ} (m : (X.wide C).band v ⟶ (X'.wide C).band v)
    (n : (Y.wide C).band v ⟶ (Y'.wide C).band v)
    (test : ∀ (k l : W.Depth), ∃ f g,
      hx.OnB hx' (.const _ v) k l k l (fun _ => m) f ∧
      hy.OnB hy' (.const _ v) k l k l (fun _ => n) g ∧
      t.SquareB t' (.const _ v) k l f g) :
    h.BMoves h' (𝟙 _) m n := by
  refine h.canMove_id.of_app _ _ _ fun k l => ?_
  obtain ⟨_,_,a,b,e⟩ := test (.const _ k) (.const _ l)
  exact ⟨k,l,a.start i,a.stop i,b.start i,b.stop i,
    ((t.peelB ..).eq_map (t'.peelB ..) t.one
      ((hx.records.capturesB ..).sees i) t.sees ((hy.records.capturesB ..).sees i)
      ((hx'.records.capturesB ..).sees i) t'.sees ((hy'.records.capturesB ..).sees i)
      (a.lifts i) t.sees.send_id (b.lifts i) e).symm⟩

end Deck
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
