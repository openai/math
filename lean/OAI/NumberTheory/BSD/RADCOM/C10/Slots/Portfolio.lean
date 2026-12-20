module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Prog

/-!
# Portfolio of cursor programs

Extending all slots together along a directed index, naturally for
cylinders and coefficient operations, and absorbing arbitrary split
extensions even in words of several copies of the slot. This combines
the universal geometry (`Geo.Tower`) with an amplifier bank procedure.
Importantly, we can take the index type uniform over all starting programs,
needed for the final arithmetic world to be fixed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {s : Kit} {Ω : Samples}

structure Prog.Step (g g' : Prog s Ω) where
  geo : g.geo.Ext g'.geo
  amp (C : Type) [Fintype C] (Y) : (g.scale C Y).Amp (g'.scale C Y)

namespace Prog.Step

variable {g g' : Prog s Ω} (u : Step g g')
variable {C D : Type} [Fintype C] [Fintype D]

def ext (a : D ↪ C) (Y) : (g.stage a Y).Ext (g'.stage a Y) :=
  ⟨u.geo.word a, u.amp C Y⟩

def lift {Y} (T : g.Tpl C Y) : g'.Tpl C Y :=
  (T.lift (u.geo.pe.repeat C)).fat (u.amp C Y).toFat

theorem ext_lift (a : D ↪ C) (Y) (T : g.Tpl C Y) :
    (u.ext a Y).lift T = u.lift T := rfl

structure Natural : Prop where
  exterior (C : Type) [Fintype C] (Y : s.N.Ob) {U} : U ≤ Y.full →
    u.lift (g.exterior C Y U) = g'.exterior C Y U
  image {C : Type} [Fintype C] {Y Z} {f : s.N.Arr} :
    (f :ₒ Y ⟶ Z) → ∀ T : g.Tpl C Y,
    u.lift (g.image Z f T) = g'.image Z f (u.lift T)
  preimage {C : Type} [Fintype C] {Y Z} {f : s.N.Arr} :
    (f :ₒ Y ⟶ Z) → ∀ T : g.Tpl C Z,
    u.lift (g.preimage Y f T) = g'.preimage Y f (u.lift T)
  amp {C : Type} [Fintype C] {Y} (Z) (T : g.Tpl C Y) :
    u.lift (g.amp Z T) = g'.amp Z (u.lift T)
  rename {C J : Type} [Fintype C] [Fintype J] {Y}
      (e : C ≃ J) (T : g.Tpl C Y) :
    u.lift (g.rename e T) = g'.rename e (u.lift T)
  peel {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J] {Y}
      (e : C ⊕ C' ≃ J) (Z) (T : g.Tpl C Y) :
    u.lift (g.peel e Z T) = g'.peel e Z (u.lift T)

end Prog.Step

structure Portfolio (s : Kit) (Ω : Samples) (Idx : Type 1) [LE Idx] where
  prog : Idx → Prog s Ω
  step {i j : Idx} (h : i ≤ j) : Prog.Step (prog i) (prog j)

structure Portfolio.Law {Idx : Type 1} [Preorder Idx] (p : Portfolio s Ω Idx) : Prop where
  natural {i j : Idx} (h : i ≤ j) : (p.step h).Natural
  refl {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C) (Y) (i : Idx) :
    ((p.step (le_refl i)).ext a Y).Sim (.refl _)
  trans {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C) (Y)
      {i j k : Idx} (h : i ≤ j) (h' : j ≤ k) :
    (((p.step h).ext a Y).trans ((p.step h').ext a Y)).Sim ((p.step (h.trans h')).ext a Y)
  absorb {C D : Type} [Fintype C] [Fintype D] [Nonempty C] {a : D ↪ C} {Y} {i : Idx}
      {R} (e : ((p.prog i).stage a Y).Ext R) :
    ∃ j, ∃ h : i ≤ j, ∃ f, (e.trans f).Sim ((p.step h).ext a Y)

class HasPortfolios : Prop where
  exists_portfolios (s : Kit) :
    ∃ (Idx : Type 1) (_ : Preorder Idx), Nonempty Idx ∧ IsDirectedOrder Idx ∧
      ∀ (Ω : Samples) (g : Prog s Ω),
        ∃ p : Portfolio s Ω Idx, p.Law ∧ ∃ i, p.prog i = g

end OAI.NumberTheory.BSD.RADCOM.C10
