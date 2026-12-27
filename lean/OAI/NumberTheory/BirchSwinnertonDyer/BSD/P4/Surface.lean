module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Laminate

/-!
# Scalar restriction formulas

At a packet contact both the scalar dressings are known and one
can compute the dressed restriction by quotient at slot level in
an arbitrary point window containing both footprints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat Rect

variable {τ υ ξ : ℕ}
variable {C : Context} {W : WX C} {i : W.α}
variable {D E : Backdrop C} {p q : Packet}

namespace WX.Anchor

variable {ps qs : List (Cut W.T)} {x y : W.I}
variable (h : W.Anchor i D τ p ps x) (k : W.Anchor i E υ q qs y)
variable {d e : W.T}
variable (g : Glass C.R)
include h

theorem baseFloor (hd : W.stamp i d = D.rect) :
    ((W.shelf ps 1).box d).SeesG g i (D.baseFloor τ p) :=
  ((D.base_valid τ h.here).sees _ h.covers
    ((h.addr_one ((W.deck_zero i D).mpr hd)).trans (D.pocket_zero _ p _))).push g

omit h in
theorem hot (hd : W.stamp i d = D.rect) (Y : Primary)
    (h : W.Anchor i D Y.height p ps x) :
    ((W.shelf ps (W.voice Y x p.slab.hi)).box d).SeesG g i (D.hot Y p) :=
  ((D.hot_valid Y h.here).sees _ h.covers
    ((h.addr_plus ((W.deck_zero i D).mpr hd) Y _).trans (D.pocket_zero _ p _))).push g


include k

theorem restr (t : Spanway τ p υ q) (w : W.α → Wrd W.I) :
    QSlot.Restr (W.XG g w) ps qs :=
  k.orderly.restrG (h.contact k t) (W.valid_singleton h.one w) g

theorem sends (t : Spanway τ p υ q) (m : d ≤ e) (w : W.α → Wrd W.I) :
    ((W.shelf ps w).box d).SendsG g ((W.shelf qs w).box e) :=
  .of_restr rfl (h.restr k g t w) m

end WX.Anchor


open Filter

theorem Rect.Backdrop.works_floor (t : Spanway τ p υ q) (b : D ≤ E) (hq : Here C q.face)
    (g : Glass C.R) :
    (PlayG.res C g).Works (D.baseFloor τ p).cell (E.baseFloor υ q).cell := by
  have hp : Here C p.face := fun _ hx ↦ hq (t.face hx)
  apply PlayG.works
  filter_upwards [(D.foot_block p hp).covers, (E.foot_block q hq).covers] with v d e
  obtain ⟨_,_,h⟩ := d.anchor τ
  obtain ⟨_,_,k⟩ := e.anchor υ
  have r := h.baseFloor g h.base_stamp
  have s := k.baseFloor g k.base_stamp
  exact PlayG.hit _ r.addr s.addr r.blank s.blank
    (PlayG.runs_res (h.sends k g t (h.base_mono k b) 1) _)


namespace WX.Box.SeesG

variable {u v : W.Box} {X Y : Dress C}

theorem send_push_of_works (hx : u.Sees i X) (hy : v.Sees i Y)
    (h : (PlayG.res C (.clear _)).Works X.cell Y.cell)
    (g : Glass C.R) (r : u.Sends v) (s : u.SendsG g v) :
    (hx.push g).send (hy.push g) s.hom = g.push.map (X.res Y) := by
  rw [← hx.send_res_of_works hy r h]
  exact (hx.send_more hy g (Box.skip_sends g r s)).symm

end WX.Box.SeesG

namespace WX.Anchor

variable {ps qs : List (Cut W.T)} {x y : W.I}
variable (h : W.Anchor i D τ p ps x) (k : W.Anchor i E υ q qs y)
variable (g : Glass C.R) (t : Spanway τ p υ q) (b : D ≤ E)

include b

theorem send_baseFloor {d e : W.T} (le : d ≤ e)
    (hd : W.stamp i d = D.rect) (he : W.stamp i e = E.rect) :
    (h.baseFloor g hd).send (k.baseFloor g he) (h.sends k g t le 1).hom =
      g.push.map ((D.baseFloor τ p).res (E.baseFloor υ q)) :=
  (h.baseFloor (.clear _) hd).send_push_of_works (k.baseFloor _ he)
    (Backdrop.works_floor t b k.here _) g (h.sends k _ t le 1) _



/-- Formula at the standard twists. -/
theorem send_base :
    (h.baseFloor g h.base_stamp).send (k.baseFloor g k.base_stamp)
      (h.sends k g t (h.base_mono k b) 1).hom =
      g.push.map ((D.baseFloor τ p).res (E.baseFloor υ q)) :=
  send_baseFloor h k g t b (h.base_mono k b) h.base_stamp k.base_stamp

end WX.Anchor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
