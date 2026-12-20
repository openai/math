module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open OAI.NumberTheory.HeckeWeil.AR Sheet

/-- Clear cut on a neutral bundle: rational of degree zero. -/
structure Clear (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Reg A X where
  neutral : W.Neutral A
  eq : W.deg A X = 0

variable {W : Coh} {A : W.C.Ob} {X : W.G.Cut}

lemma Clear.reg (h : W.Clear A X) : W.Reg A X := h.toReg

lemma Neutral.clear_iff (h : W.Neutral A) : W.Clear A X ↔ W.Reg A X ∧ W.deg A X = 0 :=
  ⟨fun x => ⟨x.reg, x.eq⟩, fun x => ⟨x.1, h, x.2⟩⟩

lemma Reg.clear_of_nonneg (hx : W.Reg A X) (h : W.Neutral A)
    (h' : 0 ≤ W.deg A X) : W.Clear A X :=
  ⟨hx, h, le_antisymm (h.le hx) h'⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
