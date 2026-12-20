module

public import OAI.NumberTheory.BSD.C02.Rot.Twist.Deck

/-!
## Twists that force crossings to be full

Triangle edges are indexed by their tails, going to successor mod 3.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Twist

open Transcendence.Tensor
open scoped Classical

abbrev Square := Page → Bool × Bool

def triangleLayout : Layout Page Square :=
  Layout.pi fun a => Layout.wire a (a + 1) Bool

def triangle (K : Type) [Field K] : Square → K :=
  tpi fun _ => wire Bool K

class TriangleFull : Prop where
  high : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
    ∀ {K S : Type} [Field K] [CharZero K] {W : Finset S → ℝ}
      (p : ExtendedRiemannHypothesis.Price W (ExtendedRiemannHypothesis.trivAV K))
      (f : EuclideanSpace ℝ (Fin n) → S),
      (∀ x y, W {f x, f y} = dist x y) →
      ∃ (D : Deck) (l : D.Col → ℕ) (u : D.Col → EuclideanSpace ℝ (Fin n)),
        (∀ c, ‖u c‖ = 1) ∧ 0 < D.copies l ∧
        D.logTag + (1 + Fintype.card D.Col) * D.overhead l ≤ ε * D.copies l ∧
        ↑((6 * Real.log 2 - ε) * D.copies l) ≤
          p.val (D.layout id (f 0) (fun c _ => f (u c))
            (fun c => triangleLayout.pow (l c)))
            (D.tensor (fun c => tpow (triangle K) (l c)))

end OAI.NumberTheory.BSD.C02.Rot.Twist
