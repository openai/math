module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps

/-!
# External coefficient wires

A wire over a coefficient link after UL consists of a link for
the coefficients functor at a row (same link used at every row),
plus a link along UL. A harness asserts a collection of wires that
realize the desired linking on arrows and cuts.

This file only generic sheet, no coherent/pack data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {N G J : Sheet} [G.Length]
    {Φ : N.Map G} {F : (UP U (fun _ => G)).Map J} {Ψ : N.Map J}

structure CoeffWire (Φ : N.Map G) (F : (UP U (fun _ => G)).Map J) (y : Ψ.Link) where
  mid : G.Ob
  rowIso : G.Arr
  dom : Φ.Dom y.src
  rowOn : rowIso :ₒ Φ.ob y.src ⟶ mid
  rowIsIso : rowIso.Iso
  colIso : J.Arr
  fits : UP.Fits U (fun _ => mid)
  colDom : F.Dom (UP.ob U (fun _ => mid))
  colOn : colIso :ₒ F.ob (UP.ob U (fun _ => mid)) ⟶ y.tgt
  colIsIso : colIso.Iso

namespace CoeffWire

variable {y z : Ψ.Link} (w : CoeffWire Φ F y) (v : CoeffWire Φ F z)

def row : Φ.Link :=
  ⟨y.src, w.mid, w.dom, w.rowIso, w.rowOn, w.rowIsIso⟩

def col : F.UPLink :=
  ⟨fun _ => w.mid, y.tgt, w.fits, w.colDom, w.colIso, w.colOn, w.colIsIso⟩

@[simp] theorem src_row : w.row.src = y.src := rfl
@[simp] theorem tgt_row : w.row.tgt = w.mid := rfl
@[simp] theorem src_col : w.col.src = (fun _ => w.mid) := rfl
@[simp] theorem tgt_col : w.col.tgt = y.tgt := rfl

/-- Build from the two links. -/
def mk' (r : Φ.Link) (c : F.UPLink)
    (hs : r.src = y.src) (hm : c.src = fun _ => r.tgt) (ht : c.tgt = y.tgt) :
    CoeffWire Φ F y where
  mid := r.tgt
  rowIso := r.iso
  dom := hs ▸ r.dom
  rowOn := by rw [← hs]; exact r.iso_on
  rowIsIso := r.isIso
  colIso := c.iso
  fits := hm ▸ c.fits
  colDom := hm ▸ c.dom
  colOn := by rw [← hm, ← ht]; exact c.iso_on
  colIsIso := c.isIso

theorem row_mk' (r : Φ.Link) (c : F.UPLink) (hs hm ht) :
    (mk' (y := y) r c hs hm ht).row = r :=
  Map.Link.ext hs.symm rfl

theorem col_mk' (r : Φ.Link) (c : F.UPLink) (hs hm ht) :
    (mk' (y := y) r c hs hm ht).col = c :=
  Map.UPLink.ext hm.symm rfl

def zero : CoeffWire Φ F (0 : Ψ.Link) :=
  mk' 0 0 rfl rfl rfl

def plus : CoeffWire Φ F (y ⊞ z) :=
  mk' (w.row ⊞ v.row) (w.col.plus v.col) rfl rfl rfl

variable [N.Tensor] [G.Tensor] [G.Reg] [G.Rectangle] [G.ProductLength]
    [J.Tensor] [Φ.Sym] [F.Sym] [Ψ.Sym]

def one : CoeffWire Φ F (1 : Ψ.Link) :=
  mk' 1 1 rfl rfl rfl

def mul : CoeffWire Φ F (y*z) :=
  mk' (w.row * v.row) (w.col * v.col) rfl rfl rfl

end CoeffWire

variable [N.Tensor] [G.Tensor] [G.Reg] [G.Rectangle] [G.ProductLength] [J.Tensor]

/-- Wire system for a generic UL. -/
structure Harness (Φ : N.Map G) (F : (UP U (fun _ => G)).Map J) (Ψ : N.Map J)
    [Φ.PP] [F.PP] [Ψ.PP] [Φ.Sym] [F.Sym] [Ψ.Sym] where
  Good {y : Ψ.Link} : CoeffWire Φ F y → Prop
  total (y : Ψ.Link) : ∃ w : CoeffWire Φ F y, Good w
  arr {y z} {w : CoeffWire Φ F y} {v : CoeffWire Φ F z} {f : N.Arr} :
    Good w → Good v → (f :ₒ y.src ⟶ z.src) →
      w.col.Arr v.col (fun _ => w.row.arr v.row f) (y.arr z f)
  cut {y} {w : CoeffWire Φ F y} {X} :
    Good w → X ≤ y.src.full →
      w.col.Cut (fun _ => w.row.cut X) (y.cut X)
  zero : Good .zero
  one : Good .one
  plus {y z} {w : CoeffWire Φ F y} {v : CoeffWire Φ F z} :
    Good w → Good v → Good (w.plus v)
  mul {y z} {w : CoeffWire Φ F y} {v : CoeffWire Φ F z} :
    Good w → Good v → Good (w.mul v)

end OAI.NumberTheory.BSD.RADCOM.C10
