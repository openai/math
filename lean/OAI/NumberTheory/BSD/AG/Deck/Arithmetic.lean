module

public import OAI.NumberTheory.BSD.AG.Deck.API
public import OAI.NumberTheory.BSD.AG.Deck.Defined
public import OAI.NumberTheory.BSD.AG.Jet.Unary
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs

/-!
# Arithmetic API for deck translation

Over fields of definition, isometry for sup norms,
and effect on unary jet orders.
-/

noncomputable section

set_option autoImplicit false

-- For performance of Kalg instance synthesis, as in Marks.Encode
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo Pt)
open AG

open RankCircuits.EC (World)

@[expose] public section

class DeckArithmeticAPI : Prop where
  defined_deck {E : Geo} {V : Width} {k : ℕ} {T : Axis → Pt} {s : MarkVal}
      {F : ShaFiniteness.Amb} {J : Scope} (hv : DeckWidth k V) (ht : k • T = 0) (hj : V.In J)
      (hd : ∀ i ∈ J, T i ∈ ShaFiniteness.Defined (i.color.geo E) F) (hs : DefinedOrd E V F s) :
    DefinedOrd E V F (BSD.deck E V T s)
  supOrd_deck (E : Geo) {V : Width} {k : ℕ} {T : Axis → Pt} (hv : DeckWidth k V)
      (ht : k • T = 0) (w : World) (s : MarkVal) :
    supOrd E V w (deck E V T s) = supOrd E V w s
  unaryOrder_toS_deck (E : Geo) (i : Axis) (n : ℕ) {k : ℕ} {T : Axis → Pt}
      (hv : DeckWidth k (n • i.sq)) (ht : k • T = 0) (P : Pt) (s : MarkVal) :
    unaryOrder (i.color.geo E) n P (toS E i n (deck E (n • i.sq) T s)) =
      unaryOrder (i.color.geo E) n (P + T i) (toS E i n s)

export DeckArithmeticAPI (supOrd_deck unaryOrder_toS_deck)

variable [DeckArithmeticAPI] {E : Geo} {V : Width} {k : ℕ} {T : Axis → Pt} {s : MarkVal}
  {F : ShaFiniteness.Amb} {J : Scope}

lemma DefinedOrd.deck (hv : DeckWidth k V) (ht : k • T = 0) (hj : V.In J)
    (hd : ∀ i ∈ J, T i ∈ ShaFiniteness.Defined (i.color.geo E) F) (hs : DefinedOrd E V F s) :
    DefinedOrd E V F (BSD.deck E V T s) :=
  DeckArithmeticAPI.defined_deck hv ht hj hd hs

lemma DefinedOrd.deck' (hv : DeckWidth k V) (ht : k • T = 0)
    (hd : ∀ i, T i ∈ ShaFiniteness.Defined (i.color.geo E) F) (hs : DefinedOrd E V F s) :
    DefinedOrd E V F (BSD.deck E V T s) := by
  obtain ⟨_,hj⟩ := V.exists_in
  exact hs.deck hv ht hj (fun i _ => hd i)

end
end OAI.NumberTheory.BSD
