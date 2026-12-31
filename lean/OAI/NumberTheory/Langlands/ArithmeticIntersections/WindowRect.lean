module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PackRect
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.Port.PortGrow
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
import OAI.NumberTheory.Langlands.Port.PortLatSimilarity

/-!
# Rectangles and symmetries at Mega windows

* Hub window preserves rectangles with disjoint supports.
* Any permutation lifts: restriction along the window is compatible
  with pane transport. Also the lamp data transform by port action.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good] (a b : ℝ)

theorem window_rect : (M.window s a b).Rect := by
  rintro _ _ x y ⟨t, u, ht, hu, hx, hy, h⟩
  obtain ⟨z, hz, hz', ht', hu'⟩ := exists_zone ht hu h
  obtain ⟨c⟩ := M.quality.split hz hz'
  obtain ⟨x', hx'⟩ := c.sideL.rep x ht ht' hx
  obtain ⟨y', hy'⟩ := c.sideR.rep y hu hu' hy
  change s.paneSp a b M.hub (M.rep _) = (v.pane a b M.hub).rect
    (s.paneSp a b M.hub (M.rep x)) (s.paneSp a b M.hub (M.rep y))
  rw [M.rep.app_rect, ← hx', ← hy']
  exact s.paneSp_rect c.iso a b x' y'

variable {M}

theorem Lifts.window_sp {g : Sym} {u : IsoA M.hub.inB M.hub.inB}
    (h : M.Lifts g u) {m} (x : M.space.pred m) :
    v.panePort a b (.ofIso u) ((M.window s a b).sp x) =
      (M.window s a b).sp (g • x) := by
  change _ = s.paneSp a b M.hub (M.rep (g • x))
  rw [← h.app, s.paneSp_port]
  rfl

end Packet.Mega

namespace Arith.Place

open Packet

variable {R : Arith} (v : R.Place) {A B : R.Bundle} (a b : ℝ)

theorem panePort_one (p : BPort A B) (x : (v.pane a b A).pred Mat.one) :
    v.panePort a b p x = (v.redTensor a b).port p x := by
  have e := v.panePort_apply a b p x
  erw [Mat.liftPort_one] at e
  exact e

theorem panePort_peek (p : BPort A B) (L : v.Lat A) :
    v.panePort a b p (show (v.pane a b A).pred Mat.one from L.peek a b) =
      (p.lat L).peek a b := by
  have e : v.grow a b B ((v.redTensor a b).port p (L.peek a b)) =
      v.grow a b B ((p.lat L).peek a b) := by
    rw [← p.lat_grow, Lat.grow_peek, Lat.grow_peek,
      p.lat_sup, p.lat_inf, p.lat_scalar, p.lat_scalar]
  have e' := congrArg (fun L' : v.Lat B => L'.peek a b) e
  simp only [Lat.peek_grow] at e'
  rw [v.panePort_one]
  exact e'

end Arith.Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections
