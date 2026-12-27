module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectVerse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HdrLaw.HdrPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.PeelBox.PeelSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardWeft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TaggedMap

/-!
# Horizontal identification on single axes with spectators

Exteriority of horizontal knots under peeling off plain spectators,
via the section comparison formulas on native rows.

For `Rotor.tame_hdr`: When slot geometry peels (in both scalar
and primary versions) as unary slot with a scalar spectator, so do
the lyrics, and hence the horizontal knot (on the same auxiliary
pool). If matrix coordinates peel accordingly, to price this knot it
suffices to price the spectator and the unary slot identification.
For the latter we go to the universal rotor where we have
strict capture.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory Log SharedCat P2 Rect

variable {C : Context} {V : Primary} {c b : ℝ}

namespace WX

variable {W : WX C} {L M : W.Limb} {i : W.α}
open Limb
open scoped ObjLinear

attribute [local irreducible] Γ

lemma Limb.PeelBox.square_natRel
    {g : Glass C.R}
    {x x' : L.wx.Tray} {y y' : M.wx.Tray} {z z' : W.Tray}
    {d : L.wx.T} {e : M.wx.T} {f : W.T}
    (b : PeelBox L M (x.box d) (y.box e) (z.box f))
    (b' : PeelBox L M (x'.box d) (y'.box e) (z'.box f))
    (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (hx' : x'.BlankG g) (hy' : y'.BlankG g) (hz' : z'.BlankG g)
    {i : x.slotG g ⟶ x'.slotG g} {j : y.slotG g ⟶ y'.slotG g}
    {k : z.slotG g ⟶ z'.slotG g}
    (h : (b.toPeelTray.stack hx hy hz).NatRel
      (b'.toPeelTray.stack hx' hy' hz') i j k) :
    b.Square b' hx hy hz hx' hy' hz'
      ((Γmap i).app d) ((Γmap j).app e) ((Γmap k).app f) := by
  have hf : L.joinMap M d e = f := b.d
  subst f
  unfold Square iso
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    Tray.box, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
  exact h d e

-- Prove push-push abstractly to keep kernel conversion cheap.
private theorem push_push {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) {X Y Z : Raw R} (K : Knot X Y Z) :
    (K.push f).push g = K.push (g.comp f) := by rfl

private theorem push_peel (A B D : Dress C) (p : Nat.Primes) :
    (A.peelG B D (.rat _)).push (C.R.af p) =
    A.peelG B D ((Glass.rat _).trans (Glass.ratTowerPlus _ p)) := by
  exact push_push C.R.W.aAQ (C.R.af p) (A.peel B D)

theorem Verse.ballad_peel {X Y X' Y' S : Dress C}
    (h : Sung V c b X Y) (k : Sung V c b X' Y')
    (px : Dress.Peel X S X') (py : Dress.Peel Y S Y')
    (l : L.wx.Verse i V c b X Y) (w : W.Verse i V c b X' Y')
    {s : M.wx.Box} (z : s.SeesG (.rat _) i S) (o : M.wx.Orderly s.ps)
    (one : Subsingleton W.α) (a : L.Apart M)
    (p : Nat.Primes) (u) :
    ballad V c b X' Y' p u =
      ((Y.peelG S Y' (.rat _)).push (C.R.af p)).map
        ((X.peelG S X' (.rat _)).push (C.R.af p))
        (ballad V c b X Y p u) (𝟙 _) := by
  obtain ⟨ps, x, d, hx, vl, xl, yl⟩ := l
  obtain ⟨qs, y, e, hy, vw, xw, yw⟩ := w
  obtain rfl : L.e x = y :=
    (W.k i).injective ((L.step.eq i x).trans (hx.trans hy.symm))
  have bx := PeelBox.of_peel xl z xw one a px
  have by' := PeelBox.of_peel yl z yw one a py
  let g := Glass.ratTowerPlus C.R p
  have iz : (z.more g).send (z.more g) ((Γmap (𝟙 (s.slotG (.towerPlus _ p)))).app s.d) =
      𝟙 _ := by rw [Γmap_id, NatTrans.id_app]; exact (z.more g).send_id
  rw [← vl.send_ballad h hx xl yl, ← vw.send_ballad k hy xw yw, push_peel, push_peel]
  erw [← iz]
  apply (by'.square_iff_seesG bx one (yl.more g) (z.more g) (yw.more g)
    (xl.more g) (z.more g) (xw.more g)).mp
  apply by'.square_natRel bx
  refine vl.stack_row_left vw .solo .solo o p (bx.qWeft ..) (by'.qWeft ..) ?_ u
  intro j α β γ
  exact eq_of_heq (by'.pair_heq _ j _ γ)

end WX

open WX

namespace Gear

/-- A ballad recorded in every singleton window covering the first support. -/
structure Song (V : Primary) (c b : ℝ) (X Y : Dress C) : Prop where
  block : C.Block X.support
  verse : ∀ {W : WX C} {i}, W.Covers X.support i → Nonempty (W.Verse i V c b X Y)

namespace Song

variable {X Y X' Y' S : Dress C}

theorem sung (h : Song V c b X Y) : Sung V c b X Y :=
  (h.block.covers.mono fun _ k => h.verse k).frequently

theorem peel (h : Song V c b X Y) (k : Song V c b X' Y')
    (px : Dress.Peel X S X') (py : Dress.Peel Y S Y')
    (plain : S.cell.ps = 0) (p : Nat.Primes) (u) :
    ballad V c b X' Y' p u =
      ((Y.peelG S Y' (.rat _)).push (C.R.af p)).map
        ((X.peelG S X' (.rat _)).push (C.R.af p))
        (ballad V c b X Y p u) (𝟙 _) := by
  apply h.block.pair px.y.block px.disjoint k.block
  intro W i L M a x y w
  obtain ⟨l⟩ := h.verse x
  obtain ⟨t⟩ := k.verse w
  obtain ⟨s, z⟩ := px.y.exists_sees y
  refine l.ballad_peel h.sung k.sung px py t (z.push _) ?_ w.one a p u
  rw [← z.addr, WX.Box.addr_ps, WX.Tray.stampCuts] at plain
  simp at plain
  rw [plain]
  intro _ hv
  exact (Station.slot_nil _).mpr hv

/-- Peeling reduction for a ballad's horizontal knot. -/
theorem hdr_peel (h : Song V c b X Y) (k : Song V c b X' Y')
    (px : Dress.Peel X S X') (py : Dress.Peel Y S Y')
    (plain : S.cell.ps = 0)
    (sub : X.support ⊆ X'.support) (spec : S.support ⊆ X'.support)
    {P : Pool C}
    (hx : P.HdrLaw (ballad V c b X Y) (C.model.spread X.support))
    (hx' : P.HdrLaw (ballad V c b X' Y') (C.model.spread X'.support)) :
    P.hdr (ballad V c b X' Y') =
      (P.hdr (ballad V c b X Y)).shunt
        (X.peelG S X' (.rat _)) (Y.peelG S Y' (.rat _)) := by
  refine hx'.hdr_eq_shunt hx (px.tightG _) (py.tightG _) ?_ ?_
    (C.model.spread_mono spec)
    (C.model.spread_disjoint h.block.subset px.y.block.subset px.disjoint)
    ⟨2, Nat.prime_two⟩ (h.peel k px py plain _)
  · exact fun _ _ => C.R.aAQ_mem_aqSupport.mpr (px.y.over ..)
  · have g := px.over_of sub spec (Set.Subset.refl _)
    exact ⟨fun _ _ => C.R.aAQ_mem_aqSupport.mpr (g.hom ..),
      fun _ _ => C.R.aAQ_mem_aqSupport.mpr (g.inv ..)⟩

end Song
end Gear
end BSD.P4

/-
Horizontal knots priced on plots with one unary slot decorated,
plain spectators.
-/

namespace BSD.P4.Gear
open _root_.CategoryTheory CategoryTheory Log SharedCat P2 LegTwist Rect

variable {C : Context} {I : Type} {c : ℝ} {p : Cut Leg}

private theorem zero_basic_le (u : I → ℝ) : (Budget.basic 0).Le (.basic u) :=
  .of_same_scale (.const ..) rfl

theorem tame_peel {X S Y : I → Dress C} {b : Budget I}
    (split : ∀ i, Dress.Split (X i) (S i) (Y i))
    (gx : C.R.plot.Good b (VP.pmatrix fun i => (X i).raw))
    (gs : C.R.plot.Good b (VP.pmatrix fun i => (S i).raw)) :
    Knot.Tame (cold C) b (fun i => (X i).peelG (S i) (Y i) (.rat _)) :=
  have l := fun i => (split i).label
  have m := Knot.Tame.of_label l (Knot.Label.good l gx gs)
  ⟨(aCold C).map_good m.hom, (aCold C).map_good m.inv⟩

namespace Rotor

/-- Tooth visible at the upper cutoff. -/
@[expose]
def Visible (c : ℝ) (p : Cut Leg) : Prop :=
  ∃ a ≤ c, ∃ n : ℕ, p.val ≤ n • Leg.band a c

/-- Voice word at the unique axis. -/
@[expose]
def solo (V : Primary) (c : ℝ) : Wrd Unit :=
  Wrd.ins (.plus V) () c

variable (r : Rotor C I) (V : Primary)

theorem tagged (vis : Visible c p) :
    r.W.Tagged [legCut () (r.cut p)] () c := by
  obtain ⟨a, ha, n, hp⟩ := vis
  refine ⟨r.bounded.light, r.forest 0 1 p, a, ha, n, _, List.mem_singleton_self _, ?_⟩
  change (oneLeg () (r.cut p).val : r.W.T) ≤ n • (oneLeg () _ : r.W.T)
  rw [← map_nsmul]
  apply (oneLeg ()).monotone'
  exact fun _ => hp

theorem song (d : Pole) {x} (hx : x ∈ C.model.axes) (vis : Visible c p) :
    Song V c x (slot C x d 1 p) (slot C x d (solo V c) p) := by
  refine ⟨.singleton hx, ?_⟩
  intro U i h
  have := h.one
  let m := master C
  have e : U.Extends i m.W ⟨x, hx⟩ :=
    ⟨by rw [range]; exact h, h.spread_subset⟩
  have see (w) := ((valid_slot d w p hx).sees _ h
    (((e.step.match_box (m.tooth d w p)).addr i).symm.trans (m.address ..))).push (.rat _)
  have bd := Budget.bounded_finite U.b
  have tag := m.tagged vis
  have tag' := tag.step e.step (List.Subset.refl _) bd.light (tag.forest.step _)
  exact ⟨⟨_, _, e.step.tm (m.twist d), e.step.eq i (), tag'.ward bd, see 1, see (solo V c)⟩⟩

/-- Lyrics of the unary slot pair. -/
@[expose]
def tune (V : Primary) (c : ℝ) (x : ℝ) (d : Pole) (p : Cut Leg) :
    WX.Lyrics V (slot C x d 1 p) (slot C x d (solo V c) p) :=
  ballad V c x _ _

theorem tame_tune (d : Pole) (vis : Visible c p) (P : I → Pool C)
    (dis : ∀ i, Disjoint (r.W.support i) (P i).supp) :
    (∀ i, (P i).HdrLaw (tune V c (r.x i) d p) (r.W.support i)) ∧
      Knot.Tame C.R.W.plotAQ (.basic 0) (fun i => (P i).hdr (tune V c (r.x i) d p)) := by
  have cap (w) := (r.captures d w p).push (.rat _)
  have t := (r.tagged vis).plot_ballad (V := V) (cap 1) (cap (solo V c)) r.bounded
    (fun i => (song V d (r.mem i) vis).sung) P dis
  have pay (w) := (r.captures d w p).strict_push (r.strict d w p) (.rat _)
  exact ⟨t.law, t.tame (pay _) (pay _)⟩

variable {x : I → ℝ} {d : I → Pole}

theorem good_slot (u : I → ℝ) (hx : ∀ i, x i ∈ C.model.axes)
    (w : Wrd Unit) (p : Cut Leg) (fd : (Set.range d).Finite) :
    C.R.plot.Good (.basic u) (VP.pmatrix fun i => (slot C (x i) (d i) w p).raw) := by
  have := fd.fintype
  apply Plot.Good.cover (fun a : Set.range d => {i | d i = a})
    (fun i => ⟨⟨_, i, rfl⟩, rfl⟩)
  intro a
  let J := {i | d i = a.1}
  have e : (fun i : J => d i) = fun _ => a.val := funext fun i => i.property
  change C.R.plot.Good (.basic (u ∘ Subtype.val))
    (VP.pmatrix fun i : J => (slot C (x i) ((fun i : J => d i) i) w p).raw)
  rw [e]
  exact ((core _ (fun i : J => hx i)).strict a w p).good.mono (zero_basic_le _)

theorem tame_tune_cold (u : I → ℝ) (hx : ∀ i, x i ∈ C.model.axes)
    (fd : (Set.range d).Finite) (vis : Visible c p) (P : I → Pool C)
    (dis : ∀ i, Disjoint (C.model.spread {x i}) (P i).supp) :
    Knot.Tame (cold C) (.basic u) (fun i => (P i).hdr (tune V c (x i) (d i) p)) := by
  have := fd.fintype
  apply Knot.Tame.cover (fun a : Set.range d => {i | d i = a})
    (fun i => ⟨⟨_, i, rfl⟩, rfl⟩)
  intro a
  let J := {i | d i = a.1}
  change Knot.Tame (cold C) (.basic (u ∘ Subtype.val))
    (fun i : J => (P i).hdr (tune V c (x i) ((fun i : J => d i) i) p))
  have e : (fun i : J => d i) = fun _ => a.val := funext fun i => i.property
  rw [e]
  have t := ((core _ (fun i : J => hx i)).tame_tune V a vis
    (fun i => P i) (fun i : J => dis i)).2
  exact ⟨cold_good_of_zero C _ t.hom, cold_good_of_zero C _ t.inv⟩

theorem tame_hdr (u : I → ℝ) (fd : (Set.range d).Finite)
    (vis : Visible c p) (P : I → Pool C)
    {S X Y : I → Dress C}
    (px : ∀ i, Dress.Split (slot C (x i) (d i) 1 p) (S i) (X i))
    (py : ∀ i, Dress.Split (slot C (x i) (d i) (solo V c) p) (S i) (Y i))
    (plain : ∀ i, (S i).cell.ps = 0)
    (sub : ∀ i, {x i} ∪ (S i).support ⊆ (X i).support)
    (gs : C.R.plot.Good (.basic u) (VP.pmatrix fun i => (S i).raw))
    (songs : ∀ i, Song V c (x i) (X i) (Y i))
    (law : ∀ i, (P i).HdrLaw (ballad V c (x i) (X i) (Y i)) (C.model.spread (X i).support)) :
    Knot.Tame (cold C) (.basic u) (fun i => (P i).hdr (ballad V c (x i) (X i) (Y i))) := by
  have xsub (i) : {x i} ⊆ (X i).support := Set.subset_union_left.trans (sub i)
  have hx (i) : x i ∈ C.model.axes := (songs i).block.subset (xsub i rfl)
  have dis (i) := (law i).disjoint.mono_left (C.model.spread_mono (xsub i))
  have unary (i) :=
    ((core _ hx).tame_tune V (d i) vis P dis).1 i
  rw [funext fun i => (song V (d i) (hx i) vis).hdr_peel (songs i)
    (px i).toPeel (py i).toPeel (plain i) (xsub i) (Set.subset_union_right.trans (sub i))
    (unary i) (law i)]
  exact (tame_tune_cold V u hx fd vis P dis).shunt
    (tame_peel px (good_slot u hx _ p fd) gs)
    (tame_peel py (good_slot u hx _ p fd) gs)
    ((aCold C).map_good ((Pool.showsD C V).good.reindex P (zero_basic_le _)))
    ((aCold C).map_good gs)

end Rotor
end BSD.P4.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
