module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

/-- Normal form presentation. -/
structure Replacement (W : Coh) where
  o : Over W.G
  [strict : o.coh.Strict]
  c : W.C.Map o.coh.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  [ce : c.IsEquiv]
  eta_ob (A) : o.coh.η.ob (c.ob A) = W.η.ob A
  eta_arr (f) : o.coh.η.arr (c.arr f) = W.η.arr f
  eta_unit : o.coh.η.arr c.unit = W.η.unit
  eta_split (A B) : o.coh.η.arr (c.split A B) = W.η.split A B
  bundle (A) : o.coh.Bundle (c.ob A) ↔ W.Bundle A
  d (A) : o.coh.d (c.ob A) = W.d A

namespace Replacement
attribute [instance] strict ct cp cs ce
end Replacement

/-- Hypotheses to adjust a morphism. `i` is the monoidal comparison
η ∘ c ⇒ g ∘ η (written pointwise, already simplifying the strict
tensor factors). -/
structure CanAdjust
    {W V : Coh} [W.Strict] [V.Strict]
    (c : W.C.Map V.C) [c.Sym]
    (g : W.G.Map V.G)
    (i : W.C.Ob → V.G.Arr) : Prop where
  rk (X) : (g.ob X).rk = X.rk
  bundle {A} : W.Bundle A → V.Bundle (c.ob A)
  d (A) : V.d (c.ob A) = W.d A
  on (A) : i A :ₒ V.η.ob (c.ob A) ⟶ g.ob (W.η.ob A)
  iso (A) : (i A).Iso
  natural (f : W.C.Arr) :
    i f.tgt ⊚ V.η.arr (c.arr f) = g.arr (W.η.arr f) ⊚ i f.src
  unit : i 1 = V.η.arr c.unit
  split (A B) : i (A * B) = i A * i B ⊚ V.η.arr (c.split A B)

class Strictifier : Prop where
  present (W : Coh) : Nonempty (Replacement W)
  adjust
      {W V : Coh} [W.Strict] [V.Strict]
      {c : W.C.Map V.C} [c.Total] [c.PP] [c.Sym]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {i : W.C.Ob → V.G.Arr} :
      CanAdjust c g i →
      ∃ (F : W.Map V) (τ : c.Trans F.c), F.Over g ∧ τ.IsIso ∧ τ.Monoidal ∧
        ∀ A, V.η.arr (τ.app A) = i A

end OAI.NumberTheory.BSD.RADCOM.Coh
