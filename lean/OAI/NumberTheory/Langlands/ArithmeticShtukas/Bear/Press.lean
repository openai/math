module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand

/-! Press-reading: a row in a single-face venue earning around a given vertex at all sufficiently wide packets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)

open Cache
variable {M : Type} [GeneralizedBooleanAlgebra M]

def Press (r : Recipe U (x.lamp m) M) (Ω : M) (wide : Qty → Prop)
    (v : (Stand.bill x U F m).seeds.Obj) : Prop :=
  ∃ (R : Row M (Stand.venue x U F m).C.Obj)
    (i : R.src ≅ (Stand.gen x U F m).obj v),
    ∀ p : (Stand.test x U F m).Packet,
      let b := (Stand.bill x U F m).plate v p.val
      wide b.tag.width →
      Stand.Earns x U m F r Ω R v i.hom p b.tag.width b.box (Tape.id _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
