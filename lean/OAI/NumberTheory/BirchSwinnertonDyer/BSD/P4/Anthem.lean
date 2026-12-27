module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectVerse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surface

/-!
# Packet horizontal coordinates

`D.anthem`: native rows of the chosen gauges. Gives a tight
horizontal comparison at any free pool.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open Log WX

namespace Backdrop
variable {C : Context} (D : Backdrop C) (Y : Primary)

/-- Packet native horizontal rows. -/
def anthem (p : Packet) : Lyrics Y (D.baseFloor Y.height p) (D.hot Y p) :=
  ballad Y p.slab.hi p.root (D.baseFloor Y.height p) (D.hot Y p)

variable {p : Packet}

theorem sung_anthem (hp : Here C p.face) :
    Sung Y p.slab.hi p.root (D.baseFloor Y.height p) (D.hot Y p) :=
  ((D.foot_block p hp).covers.mono fun _ k =>
    let ⟨_,_,h⟩ := k.anchor Y.height
    ⟨⟨_,_,_,h.root,h.ward_top,h.baseFloor _ h.base_stamp,h.hot _ h.base_stamp Y⟩⟩).frequently

theorem hdr_anthem (hp : Here C p.face) {P : Pool C} (e : Free P (D.foot p.face)) :
    P.HdrLaw (D.anthem Y p) (C.model.spread (D.foot p.face)) := by
  obtain ⟨W,i,w,_,_,h⟩ := D.exists_anchor Y.height hp
  rw [← w]
  refine h.tagged.hdr_ballad h.one h.root (h.baseFloor _ h.base_stamp)
    (h.hot _ h.base_stamp Y) (D.sung_anthem Y hp) ?_
  rw [w]
  exact C.model.spread_disjoint (D.foot_axes hp) P.active_subset e.symm

end Backdrop
end BSD.P4.Rect


namespace BSD.P4.WX.Anchor
open Rect P2 Log
open scoped ObjLinear

variable {C : Context} {W : WX C} {i : W.α} {ps x} {d : W.T}
variable {D : Backdrop C} {p : Packet}

theorem send_anthem (Y : Primary) (h : W.Anchor i D Y.height p ps x)
    (hd : W.stamp i d = D.rect) (l : Nat.Primes) (u) :
    (h.hot (.towerPlus _ l) hd Y).send (h.baseFloor _ hd)
      ((Γmap ((h.ward_top.jet Y l).row u)).app d) =
      D.anthem Y p l u :=
  h.ward_top.send_ballad (D.sung_anthem Y h.here) h.root
    (h.baseFloor _ hd) (h.hot _ hd Y) l u

end BSD.P4.WX.Anchor

end OAI.NumberTheory.BirchSwinnertonDyer
