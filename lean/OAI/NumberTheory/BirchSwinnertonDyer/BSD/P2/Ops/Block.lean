module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Master
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Quartet
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.TensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Gauss

/-- Our big room has objects of possibly infinite length. This datum pins down
its genuine tensor length category (equivalent to its finite part). -/
structure Atlas (D : Type) [SmallCategory D] [Abelian D] [LengthInf D] where
  T : TensorCat.{0}
  gaussian : Gaussian T
  incl : T ⥤ D
  [full : incl.Full]
  [faithful : incl.Faithful]
  [add : incl.Additive]
  [lim : PreservesFiniteLimits incl]
  [colim : PreservesFiniteColimits incl]
  len X : elen (incl.obj X) = ENNReal.ofReal (SharedCat.len X)
  cover (X : D) (h : elen X < ⊤) : ∃ Y, Nonempty (incl.obj Y ≅ X)

attribute [instance] Atlas.full Atlas.faithful Atlas.add Atlas.lim Atlas.colim

variable {K : Type} [Fintype K]

/-- Interface for context spaces after taking witnesses.
`Block.exists` proves existence. `Sequence.Dawn.exists_goal`
also gives the realization on the original sections. -/
structure Block (P : K → Pencil) (z : Ribbon) (I : Type) [Fintype I] (q : Quartet) where
  D : Type
  [cat : SmallCategory D]
  [ab : Abelian D]
  [len : LengthInf D]
  [lin : Linear ℚ D]
  atlas : Atlas D
  X : D
  b : Ctx z I K → (I → Twist P) → Subobject X
  vol a t : esize (b a t) = ENNReal.ofReal a.vol
  mono {a c} (h : a ≤ c) (t) : b a t ≤ b c t
  meet a c : b (a ⊓ c) 0 = b a 0 ⊓ b c 0
  cue {x : Twist P} {m} {y : Fin m → Bar K × Twist P}
    (h : Cue x y) (i a t) : b a (t + solo i x) ≤
      Finset.univ.sup fun j => b (a + .bars (solo i (y j).1)) (t + solo i (y j).2)
  snapshot : q.Snapshot (fun a => b a 0) (fun s => (esize s).toReal)
  ops : Set (End X)
  comm : ∀ f ∈ ops, ∀ g ∈ ops, Commute f g
  witness {J : Type} [Countable J] (a : J → Ctx z I K) (t : J → I → Twist P)
    (e : Eqs J) (k : J)
    (h : Possible (fun δ j (x : FM.El X) => x ∈ b (a j + .box (.ball δ)) (t j)) e k) :
    ∃ f : J → End X, Satisfies e f ∧ IsUnit (f k) ∧
      ∀ j, f j ∈ ops ∧ ∀ c d, (b c d).push (f j) ≤ b (a j + c) (t j + d)

attribute [instance] Block.cat Block.ab Block.len Block.lin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
