module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut


namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {S : Scene ι T}

namespace Eval

/-- The derived-category evaluation pad requirements, with negative
(outer) list J. -/
structure Pad (W : Bundle S (CochainComplex C ℤ)) (I J : Finset ι) (a : ℕ → ι → Cut T) :
    Prop where
  final (i : ι) (hi : i ∈ J) :
    (W.obj.obj ((S.prev J i : T) - S.div I i - a J.card i)).Acyclic
  vanish {s : ℕ} (hs : s < J.card) (i : ι) (hi : i ∈ J) (idx_eq : idx J i = s)
    (f : ((S.prev J i : T) - S.div (prefn I (s+1)) i - a (s+1) i) ⟶
          ((S.prev J i : T) - S.div (prefn I s) i - a s i)) :
    locD.map (W.obj.map f) = 0

variable {I J : Finset ι} {W : Bundle S (CochainComplex C ℤ)}
  {G : PGrid S (CochainComplex C ℤ) I J} {g : S.Tri J}

structure Stairs (E : Eval G (NegSys.const W g)) (a : ℕ → ι → Cut T) : Prop where
  mono : Monotone a
  bill (s) (hs : s ≤ J.card) : E.Bill (a s)
  pad : Pad W I J a

end Eval

namespace Coeval

/-- The derived-category coevaluation pad requirements, with positive
(outer) list J. -/
structure Pad (W : Bundle S (CochainComplex C ℤ)) (I J : Finset ι) (a : ℕ → ι → Cut T) :
    Prop where
  final (i : ι) (hi : i ∈ J) :
    (W.obj.obj (-(S.prev J i : T) + S.div I i + a J.card i)).Acyclic
  vanish {s : ℕ} (hs : s < J.card) (y : Faces J)
    (f : ((S.div (prefn I s) (apex y) : T) + a s (apex y)) ⟶
          ((S.div (prefn I (s+1)) (apex y) : T) + a (s+1) (apex y))) :
    locD.map ((W.slot (rays y)).map f) = 0

variable {I J : Finset ι} {W : Bundle S (CochainComplex C ℤ)}
  {G : NGrid S (CochainComplex C ℤ) I J} {g : S.Tri J}

structure Stairs (E : Coeval G (PosSys.const W g)) (a : ℕ → ι → Cut T) : Prop where
  mono : Monotone a
  bill (s) (hs : s ≤ J.card) : E.Bill (a s)
  pad : Pad W I J a

end Coeval

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
