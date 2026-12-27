module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Candle

/-!
# Multiplicative inverse-det coordinate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Module

variable {p : Nat.Primes}

abbrev cost {K : Type} [Field K] {I : Tracks} {A : Trio K} (X : Candle I A)
    (x : Basis (Fin 2) K A.H1) : K :=
  X.rawCost x

lemma pricing_ne {K : Type} [Field K] {I : Tracks} {A : Trio K} (X : Candle I A)
    (h : A.Pure) (x : Basis (Fin 2) K A.H1) : cost X x ≠ 0 :=
  (X.rawCost_unit h x).ne_zero

lemma pricing_price (p : Nat.Primes) {K : Type} [NormedField K] {I : Tracks} {A : Trio K}
    (X : Candle I A) (h : A.Pure) (x : Basis (Fin 2) K A.H1) :
    pitch p (cost X x) = X.price p x :=
  X.pitch_rawCost p h x

lemma pricing_move {K L : Type} [Field K] [Field L] {I : Tracks} {A : Trio K} {B : Trio L}
    {σ : K →+* L} {g : Trio.Map σ A B}
    {X : Candle I A} {Y : Candle I B} (f : X.Map Y g)
    (h : A.Pure) (k : B.Pure) (x : Basis (Fin 2) K A.H1) (y : Basis (Fin 2) L B.H1)
    (e : ∀ i, g.h1 (x i) = y i) :
    cost Y y = σ (cost X x) :=
  (f.rawCost h k x y e).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
