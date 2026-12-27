module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.UnderStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Quill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See

/-!
# Sensor lift at a finite place

A seam for the β-square on pages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory Module Common P4 P2 SharedCat Log WX Rect
open scoped _root_.Matrix ComplexConjugate

open scoped ObjLinear

variable {C : Context} (B : Bead C)

abbrev post (V : Primary) (a : Rect.Caps) :=
  (Backdrop.nominal C).dressE V B.scene B.hi a

def Picket (V : Primary) (h : V.obj.DRWeights 0 1)
    (a : Rect.Caps) (p : Nat.Primes)
    (v : Matrix Unit V.obj.ι ℤ)
    (z : (post B V a).raw.finite p ⟶ (post B double a).raw.finite p) : Prop :=
  ∃ (W : WX C) (_ : Subsingleton W.α) (i : W.α) (x : W.I),
    W.k i x = B.x.val ∧
    ∃ (ps : List (Cut W.T)) (t : W.T)
      (hx : (W.shelf ps (W.voice V x B.hi)).Solid)
      (hy : (W.shelf ps (W.voice double x B.hi)).Solid)
      (r : ((W.shelf ps (W.voice V x B.hi)).box t).SeesG (.towerPlus _ p) i (post B V a))
      (s : ((W.shelf ps (W.voice double x B.hi)).box t).SeesG (.towerPlus _ p) i (post B double a))
      (f : (W.shelf ps (W.voice V x B.hi)).slotF p ⟶
        (W.shelf ps (W.voice double x B.hi)).slotF p),
      hx.TraceF hy f ((quill V h v W x B.hi).tip ps p) ∧
      z = r.send s ((Γmap f).app t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
