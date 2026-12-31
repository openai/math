module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Restrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Spectator pricing and its wrapping

The pricing by actual degrees on wires with spectator. An API stating
that a full subsystem can be wrapped back into arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator

open Elim
open scoped Ac

variable {R : Arith}

section Price

variable {C : Ac.{0}} [Tensor C]
  (H : Spectator R) (F : TFun C R.B)

abbrev degree [Coherent R] (A : C) : Degree ((H.wire F).pred A) :=
  (H.obj.tensor (F A)).degree

/-- Conditions for actual degrees to define a pricing. -/
structure IsPrice [Coherent R] : Prop where
  sum {A B} (p : (H.wire F).pred A) (q : (H.wire F).pred B) :
    H.degree F (bip A B) ((H.wire F).prod p q) = H.degree F A p + H.degree F B q
  iso {A B} (e : IsoA A B) (p : (H.wire F).pred A) :
    H.degree F B ((H.wire F).map e.hom p) = H.degree F A p
  cylinder {A} (B : C) (p : (H.wire F).pred A) (hp : H.degree F A p ≠ ⊥) :
    H.degree F A p * ↑((H.wire F).mass B) + H.degree F B ⊤ * ↑(rk p) ≤
      H.degree F (A ⊗ₒ B) ((H.wire F).ten.cyl B p)

class PriceAPI : Prop where
  isPrice {R : Arith} [Full R] {C : Ac.{0}} [Tensor C]
    (H : Spectator R) (F : TFun C R.B) : H.IsPrice F

variable [PriceAPI] [Full R]

/-- The pricing by actual degrees after adding the spectator. -/
def price : Pricing (Symbols.trivial C) (H.wire F) where
  degree {A} _ := H.degree F A
  same_rat _ _ _ := id
  degree_prod _ _ p q := (PriceAPI.isPrice H F).sum p q
  degree_match _ p := (PriceAPI.isPrice H F).iso _ p
  le_cyl _ _ p := (PriceAPI.isPrice H F).cylinder _ p

theorem price_degree {A} (x : (Symbols.trivial C).sym A) :
    (H.price F).degree x = H.degree F A := rfl

theorem price_rational {A} (p : (H.wire F).pred A) :
    (H.price F).Rational p ↔ (H.obj.tensor (F A)).d p ≠ ⊥ := Iff.rfl

end Price

section Wrap

variable {O S : Arith}

/-- A model of a subsystem by a strong extension. -/
structure Model (H : Spectator R) (F : TFun O.B R.B) (U : (H.wire F).Sub) (n : Map O S) where
  strong : n.Strong
  e : (S.wireOver n.bundleT).Emb (H.wire F)
  range {A} (q : (H.wire F).pred A) : (∃ p, e p = q) ↔ U.mem q
  d (A : O.B) (p : (n.bundle A).Cut) :
    (n.bundle A).d p = (H.obj.tensor (F A)).d (e (X := A) p)

/-- A full subsystem with spectator can be modeled. Moreover, old cuts
are preserved. In particular, *all* old cuts are in this subsystem.
We give the special case for the old arithmetic itself, then the case
of a strong extension. -/
class ModelAPI : Prop where
  model_id [PriceAPI] {O : Arith} [Full O] [Trimmed O]
    (v : ℕ → O.Place) (hv : Pairwise fun i j => (v i).Coprime (v j))
    (H : Spectator O)
    (U : (H.wire (TFun.id O.B)).Sub) [U.sys.Complete]
    (hu : ((H.price _).restrict U.incl).Full) :
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S)
      (n : Map O S) (M : H.Model (TFun.id O.B) U n),
      ∀ (A : O.B) (p : Bundle.Cut A),
        M.e (X := A) (n.g.sub p) = H.broadcast (TFun.id O.B) (X := A) p
  model [PriceAPI] {O R : Arith} [Full O] [Trimmed O] [Full R]
    (v : ℕ → O.Place) (hv : Pairwise fun i j => (v i).Coprime (v j))
    (m : Map O R) (hm : m.Strong) (H : Spectator R)
    (U : (H.wire m.bundleT).Sub) [U.sys.Complete]
    (hu : ((H.price _).restrict U.incl).Full) :
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S)
      (n : Map O S) (M : H.Model m.bundleT U n),
      ∀ (A : O.B) (p : Bundle.Cut A),
        M.e (X := A) (n.g.sub p) = H.broadcast m.bundleT (X := A) (m.g.sub p)

end Wrap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
