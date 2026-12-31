module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel

/-!
# Pair-price recovery on stable tests

From relaxed tests to stable tests via a packed plan (two synchronized
directed junctions). Interface: stable recovery of the thermal lower price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

namespace PairTest
variable {I : Type}

structure StableBound (t : Timer I) (k : Kit C) {A B : I → C}
    (T : ∀ i, PairTest (A i) (B i)) (β ε : ℝ) : Prop
    extends RelaxBound t k T β ε where
  stable_X : Stable t k (fun i => (T i).X)
  stable_Y : Stable t k (fun i => (T i).Y)
  stable_U : Stable t k (fun i => (T i).U)
  stable_V : Stable t k (fun i => (T i).V)

end PairTest

open Pricing PairTest

def StablePriceTheorem : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] {I : Type} {t : Timer I} {k : Kit C} {o : Observation I C},
    o.Law t k → HasDuels t k o →
    ∀ {p : I → Shape}, (∀ i, Fintype.card (p i).pos = t.n i) →
    ∀ {c e A B} (_ : k.good A) (_ : k.good B) {f : Mor A B} {d z ε : ℝ}, 0 ≤ d →
    ↑z < thermal (o.base.law (.leaf A c) (.leaf B e) f) d →
    0 < ε →
    ∃ T u β, StableBound t k T β ε ∧ Gain t k o c e (powersMap p f) T u ∧ z < u + d * β

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
