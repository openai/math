module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross

/-!
# Raw Tide lens motion beyond strips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}

section
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {P : Projector x y b}

abbrev Admits (x : Lot K I) (q : Qty) (p : Batch x.M.N) :=
  ∃ z m c, Swell x.M x.hedge.st q p z m c

def Issue (h : P.Plugged) (wide : Qty → Prop) {Z : Type} [GeneralizedBooleanAlgebra Z]
    (r : Recipe x.U x.v.lamp Z) (r' : Recipe y.U y.v.lamp Z) : Prop :=
  (∃ fee, r.Good x.hedge.st wide fee) ∧ Cross h wide r r'

structure Navigation (h : P.Plugged) : Prop where
  valid (t : Buoy I K) : t.Valid x → (t.reindex b.base).Valid y
  spans : Spans x
  holds {q p} : Admits x q p → Holds x p
  admits {u : P.Band} {p p' q} (_ : Shadow u p p') : Admits x q p → Admits y q p'
  sees {Z} [GeneralizedBooleanAlgebra Z] {wide r r'} : Issue h wide r r' →
    ∀ {u : P.Band} {p p' q} (s : Shadow u p p') (a : Admits x q p),
      wide q → ∀ z : Z, (rim s h (holds a)).sees (r.k q p z) (r'.k q p' z)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
