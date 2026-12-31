module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Quality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithmeticWindow
public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek

/-!
# Mega windows and lattice pairing

`M.window s a b` ordinary, at specialization on hub.
On its destination (`Place.pane`):
`lamp` reads a lattice as a cut inside unit, `germ` conversely.
`glow` sees through the window and lattice simultaneously.
`floor` restricts vision to an initial segment.

Pairing `J` is in longitudinal units * rank; not centered.
We define with a chosen window; later prove the same formula for any containing
window. No assumption of finite height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W)
variable {v : M.S.Place}

def lamp (v : M.S.Place) (a b : ℝ) (L : v.Lat M.hub) :
    Cut (v.pane a b M.hub) :=
  .place (.single 0) (L.peek a b)

def germ (v : M.S.Place) (a b : ℝ) (y : Cut (v.pane a b M.hub)) :
    v.Lat M.hub :=
  v.grow a b M.hub (Cut.shadow (.single 0) y)

variable [M.Quality] (s : Specialization v) [s.Good]

def paneObs (a b : ℝ) : Obs M.space (v.pane a b M.hub) where
  sp {D} p := s.ppSp a b (X := M.hub.arrays D) (M.rep p)
  sp_bot {_} := by rw [M.rep.app_bot]; exact s.ppSp_bot _ _
  sp_top {_} := by rw [M.rep.app_top]; exact s.ppSp_top _ _
  inc {_ _} f {p q} h := (s.spMap a b).inc (M.hub.arrays.map f)
    (show M.hub.arrayPP.map f (M.rep p) ≤ M.rep q by rw [← M.rep.app_map]; exact M.rep.mono h)
  scale := width a b
  nonneg := le_max_right ..
  len {D} p := by
    rw [← M.quality.len_rep]
    exact s.redLen_ppSp _ _ (A := M.hub.arrays D) _

abbrev window (a b : ℝ) : M.space.Window where
  dst := v.pane a b M.hub
  toObs := M.paneObs s a b

@[simp] theorem window_scale (a b) : (M.window s a b).scale = width a b := rfl

def glow (a b : ℝ) (L : v.Lat M.hub) (X : Cut M.space) :
    Cut (M.window s a b).dst :=
  (M.window s a b).cut X ⊗ᵤ M.lamp v a b L

def floor (a b h : ℝ) (X : Cut M.space) : Cut (M.window s a b).dst :=
  M.glow s a b (v.scalarLat _ h) X

def J (L : v.Lat M.hub) (X : Cut M.space) : ℝ :=
  (M.glow s L.peekBounds.1 L.peekBounds.2 L X).rk + L.peekBounds.1 * X.rk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
