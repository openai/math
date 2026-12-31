module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Garden
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Window
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Align

/-! Readings at a window. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe

open scoped Ac

-- Eager projection reduction is cheaper on light frames.
set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable {H : Heart} {C : DGCat.{0}} {Y : Mint H}

def Receives (j : Light C Y.metal d) (R : Roll G (Line ℚ d) H.C) (x : G.Rep C.Obj)
    (v : G.Obj) {Z} (u : x.obj v ⟶ Z)
    (ok : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t)) :=
  ∃ sq : Light.Frame j (R.post Y.up) x, On sq v u ok k

variable {S : Graph} {h : G.Dap S}
  {R : Roll S (Line ℚ d) H.C} {W : Roll G (Line ℚ d) H.C}
  {x : G.Rep C.Obj} {y : S.Rep C.Obj}
  {j : Light C Y.metal d} {v : G.Obj} {a : h.ok v}

theorem pane_cell
    (wn : Roll.Window h W R) (g : h.Gloss x y) {Z Z'}
    {u : x.obj v ⟶ Z} {u' : y.obj (h.obj v a) ⟶ Z'}
    (peg : Align u u' (g.iso v a))
    (sq : Light.Frame j (R.post Y.up) y)
    {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj (h.obj v a) t)}
    (onRead : On sq (h.obj v a) u' ok k)
    {t} (l : W.live v t) (yes : ok t)
    {tar : Sb (W.obj v t)}
    (eq : Mor.push (wn.iso v a t).hom (k t) = tar) :
    Align (((testView j).map u).app t) (Y.up.map tar.proj)
      ((wn.post Y.up).pane (g.post (testView j)) sq v a t l) :=
  Align.trans (peg.map (Light.trace j t))
    (Reads.change (onRead t (wn.live a l) yes) _ eq)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
