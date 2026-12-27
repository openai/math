module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp

/-!
# A packet in a point window

`W.Anchor i D τ p ps x`: packet placement at i with actual cut list ps
and root x.

* The root maps onto the packet root.
* Absolute stamp on `ps` gives the packet cuts.
* This is a covering window (so a single index).

One can use *any* twists `d` with prescribed stamp. We call matching
the packet twist at pole `a` `W.Deck`; `Anchor.base` etc.
provide such twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Rect

variable {C : Context}


namespace WX

variable (W : WX C)

structure Anchor (i : W.α) (D : Backdrop C) (τ : ℕ) (p : Packet) (ps : List (Cut W.T)) (x : W.I)
    : Prop where
  covers : W.Covers (D.foot p.face) i
  cuts : (↑(ps.map (W.stamp i).cut) : Multiset _) = p.cuts τ
  root : W.k i x = p.root

end WX


namespace Rect

theorem live_slabCut (τ : ℕ) (I : Slab) (x : ℝ) :
    (τ • I.cut x).val.live 0 ⊆ {x} := by
  change (τ • LegTwist.oneLeg x I.leg).live 0 ⊆ _
  rw [← map_nsmul]
  exact LegTwist.live_oneLeg ..

theorem Packet.live_cut {τ : ℕ} {p : Packet} {r : Cut (TT ℝ)} (h : r ∈ p.cuts τ) :
    r.val.live 0 ⊆ (p.face : Set ℝ) := by
  cases p with
  | cell A =>
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
    exact (live_slabCut ..).trans (Set.singleton_subset_iff.mpr hx)
  | step s I =>
    obtain h|h := Multiset.mem_cons.mp h
    · subst r
      exact (live_slabCut ..).trans (Set.singleton_subset_iff.mpr s.root_mem)
    let X : Ribbon := ⟨s.uniform,0,1,1⟩
    obtain ⟨x,hx,rfl⟩ := X.mem_cuts.mp h
    exact X.live_cut hx

namespace Backdrop

variable (D : Backdrop C) (τ : ℕ) (p : Packet)

@[simp] theorem live_rect : D.rect.live C.R.ref = D.live :=
  LegTwist.live_rectangle ..

theorem rect_add_pole_live (a) :
    (D.rect + p.pole a).live C.R.ref ⊆ D.foot p.face :=
  (LegTwist.live_add ..).trans (Set.union_subset
    ((D.live_rect).le.trans (D.live_foot _))
    ((LegTwist.live_unary ..).trans
      ((Set.singleton_subset_iff.mpr (show p.root ∈ (p.face : Set ℝ) from p.root_mem)).trans
        (D.face_foot _))))

theorem foot_block (h : Here C p.face) :
    C.Block (D.foot p.face) :=
  ⟨D.foot_finite _, D.foot_axes h⟩


theorem pocket_fits (w : Wrd ℝ) (h : w.axes ⊆ (p.face : Set ℝ)) (a) :
    (D.pocket τ p w a).cell.Fits C.R.ref (D.foot p.face) :=
  ⟨h.trans (D.face_foot _),fun _ r => (Packet.live_cut r).trans (D.face_foot _),
   D.rect_add_pole_live p a⟩

theorem pocket_one_fits (a) :
    (D.pocket τ p 1 a).cell.Fits C.R.ref (D.foot p.face) :=
  D.pocket_fits _ p _ (by simp) _

theorem cuff_fits (Y : Primary) (c a) (τ : ℕ := Y.height) :
    (D.cuff Y p c a τ).cell.Fits C.R.ref (D.foot p.face) :=
  D.pocket_fits _ p (p.ins Y c) (by simp [Packet.ins,p.root_mem]) _

theorem rect_mono : Monotone (rect (C := C)) :=
  fun _ _ h ↦ OrderHomClass.monotone _ (le_def.mp h)

end Backdrop
end Rect


namespace WX

variable (W : WX C) (i : W.α) (D : Backdrop C)

/-- Matching a packet twist. -/
abbrev Deck (p : Packet) (a : Rect.Caps) (d : W.T) :=
  W.stamp i d = D.rect + p.pole a

theorem deck_zero {p : Packet} {d} :
    W.Deck i D p 0 d ↔ W.stamp i d = D.rect := by
  simp [Deck]

variable {τ υ : ℕ}
variable {W i D} {E : Backdrop C} {p : Packet} {ps qs : List (Cut W.T)} {x y : W.I}

theorem Covers.anchor (g : W.Covers (D.foot p.face) i) (τ : ℕ) :
    ∃ ps x, W.Anchor i D τ p ps x := by
  obtain ⟨x,e⟩ := g.subset (D.face_foot p.face p.root_mem)
  have fit := (D.pocket_one_fits τ p 0).mono g.subset
  exact ⟨_,x,g,congrArg TCell.ps (W.addr_pack i g.one _ fit),e⟩

namespace Anchor

variable (h : W.Anchor i D τ p ps x)
include h

theorem one : Subsingleton W.α := h.covers.one

theorem here : Here C p.face :=
  (D.face_foot p.face).trans h.covers.block.subset

theorem change (e : W.Covers (E.foot p.face) i) : W.Anchor i E τ p ps x :=
  ⟨e,h.cuts,h.root⟩

theorem perm (k : W.Anchor i E τ p qs y) : ps.Perm qs :=
  Multiset.coe_eq_coe.mp (Multiset.map_injective (W.stamp_cut_injective i h.one)
    (h.cuts.trans k.cuts.symm))


theorem root_eq (k : W.Anchor i E υ p qs y) : x = y :=
  (W.k i).injective (h.root.trans k.root.symm)

theorem cut_mem {r : Cut W.T} (hr : (W.stamp i).cut r ∈ p.cuts τ) : r ∈ ps := by
  rw [← h.cuts] at hr
  obtain ⟨a,ha,e⟩ := List.mem_map.mp hr
  exact W.stamp_cut_injective i h.one e ▸ ha

/-- Twist at the given pole. -/
def level (a : Rect.Caps) : W.T :=
  W.unstamp i h.one (D.rect + p.pole a)

theorem deck (a : Rect.Caps) : W.Deck i D p a (h.level a) :=
  W.stamp_unstamp i h.one _ ((D.rect_add_pole_live p a).trans h.covers.subset)

abbrev base : W.T := h.level 0

theorem base_stamp : W.stamp i h.base = D.rect :=
  (W.deck_zero i D).mp (h.deck 0)

theorem stamp_mono {d e} (g : W.stamp i d ≤ W.stamp i e) : d ≤ e :=
  le_iff_stamp.mpr fun j ↦ h.one.elim i j ▸ g

theorem deck_mono {a b : Rect.Caps} {d e}
    (hd : W.Deck i D p a d) (he : W.Deck i D p b e) (g : a ≤ b) : d ≤ e :=
  h.stamp_mono (hd.le.trans ((add_le_add le_rfl (p.pole_mono g)).trans he.ge))

theorem level_mono : Monotone h.level :=
  fun _ _ g ↦ h.deck_mono (h.deck _) (h.deck _) g


theorem of_deck {a d} (hd : W.Deck i D p a d) : d = h.level a :=
  W.stamp_injective i h.one (hd.trans (h.deck _).symm)

omit h in
theorem deck_base {a} {d} (hd : W.stamp i d = D.rect)
    (t : W.T) (e : (W.stamp i).lin t = p.pole a) : W.Deck i D p a (d+t) :=
  ((W.stamp i).add ..).trans (by rw [hd,e])

theorem deck_pole {a d} (hd : W.stamp i d = D.rect) (b : W.P)
    (hb : b i = Pole.uniform a) : W.Deck i D p a (d + LegTwist.unary x b) :=
  deck_base hd _ (by rw [stamp_unary,h.root,hb]; rfl)

theorem base_mono {q} (k : W.Anchor i E υ q qs y) (g : D ≤ E) :
    h.base ≤ k.base :=
  h.stamp_mono (h.base_stamp.le.trans ((Backdrop.rect_mono g).trans k.base_stamp.ge))


/-- Address matching independent of words. -/
theorem addr {a d} (hd : W.Deck i D p a d)
    {w : W.α → Wrd W.I} {z : Wrd ℝ} (hw : (w i).reaxis (W.k i) = z) :
    (⟨⟨w,ps⟩,d⟩ : W.Box).addr i = (D.pocket τ p z a).cell :=
  TCell.ext hw h.cuts hd

theorem addr_one {a d} (hd : W.Deck i D p a d) :
    (⟨⟨1,ps⟩,d⟩ : W.Box).addr i = (D.pocket τ p 1 a).cell :=
  h.addr hd rfl


theorem addr_plus {a d} (hd : W.Deck i D p a d) (Y : Primary) (c : ℝ) :
    (⟨⟨fun _ => .ins (.plus Y) x c,ps⟩,d⟩ : W.Box).addr i = (D.cuff Y p c a τ).cell :=
  h.addr hd (by unfold Packet.ins; rw [← h.root]; rfl)

end Anchor

/-- Matching recovers an anchor, in a covering window. -/
theorem Covers.anchor_of_cuts (g : W.Covers (D.foot p.face) i)
    (e : (↑(ps.map (W.stamp i).cut) : Multiset _) = p.cuts τ) :
    ∃ x, W.Anchor i D τ p ps x := by
  obtain ⟨x,h⟩ := g.subset (D.face_foot p.face p.root_mem)
  exact ⟨x,g,e,h⟩

theorem Covers.anchor_of_addr (g : W.Covers (D.foot p.face) i)
    {z : W.Box} {a w} (e : z.addr i = (D.pocket τ p w a).cell) :
    (∃ x, W.Anchor i D τ p z.ps x) ∧ W.Deck i D p a z.d :=
  ⟨g.anchor_of_cuts (congrArg TCell.ps e), congrArg TCell.d e⟩

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
