module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt

/-!
# Definition over algebraic numbers descends to optima
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

lemma Tile.Opt.defined {T : Tile} {r : ℕ} {J : FI} {X Z : Set (T.Ext r J)}
    (h : T.Opt X Z) (hs : T.Spec) (hz : Z ⊆ T.space r J) (hX : Defined X) : Defined Z :=
  (h.comp hs hz).defined (hX.inter ((hs.defined (hs.sp_fst h.irr hz)).preimage T.qmorph_fst))

variable {S : Type} [Var S] [QForm S] {special : Set S → Prop} {Y Z : Set S}

lemma defined_specialClosure (hs : ∀ W, special W → Defined W) :
    Defined (specialClosure special Z) :=
  defined_iInter fun W => defined_iInter fun h => defined_iInter fun _ => hs W h

lemma Optimal.defined (h : Optimal special Y Z) (hs : SpecialSpec special)
    (hd : ∀ W, special W → Defined W) (hY : Defined Y) : Defined Z :=
  (h.comp hs).defined (hY.inter (defined_specialClosure hd))
