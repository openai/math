module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow

/-! # Pairing of places in a passage -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Topology

class PlaceBridgeAPI : Prop where
  paired {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} (p : Passage U R S)
    (v : ∀ i, (R i).Place) {c : ℝ} :
    0 < c → Tendsto (fun i => (v i).weight) U.f (𝓝 c) →
    ∃ w, Nonempty (PlaceBridge p v w)
  unique {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    {v w w'} :
    PlaceBridge p v w → PlaceBridge p v w' → w = w'
  coprime {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    {v w v' w'} :
    PlaceBridge p v w → PlaceBridge p v' w' →
      (∀ᶠ i in U.f, (v i).Coprime (v' i)) → w.Coprime w'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
