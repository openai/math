module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-! 
# Component bound for addition at displaced sites

Estimate used in the proof of Measurements X:add. Uniform in the scale,
local scene, and base time. Uses the residual-block catalyst argument.
 -/

@[expose] public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Vertical.Catalyst

/-- Supplies assumed for a piece in the two-piece decomposition.
The endpoint grades are independent of the target reading threshold.
Use the left endpoint as row if `r = false`, right if `r = true`. -/
structure Endpoints {p : ℕ} [Fact p.Prime] {N L : Type}
    (c : LocalScene p N) (K : Kit c.s p N L)
    (t S d W : ℝ) (r : Bool) (X : Signal p L) : Prop where
  live_left : K.Live (t - 2*S) X
  live_left' : K.Live (t - S) X
  live_center : K.Live t X
  live_right' : K.Live (t + S) X
  live_right : K.Live (t + 2*S) X
  left : K.Full c.frame (0, t - 2*S) X (if r then d - 2*S*W else d+1)
  right : K.Full c.frame (0, t + 2*S) X (if r then d+1 else d - 2*S*W)
  center : K.Full c.frame (0,t) X d

/-- Decomposition of one addend. -/
def Split {p : ℕ} [Fact p.Prime] {N L : Type}
    (c : LocalScene p N) (K : Kit c.s p N L)
    (t S d W : ℝ) (X : Signal p L) : Prop :=
  ∃ X₀ X₁, Endpoints c K t S d W false X₀ ∧
    Endpoints c K t S d W true X₁ ∧ X = X₀ + X₁

/-- To read at `x` all integer powers at step `q` of a sum, it suffices
(with arbitrarily small score loss and cost) to read all powers of the addends
at a single finer step and have two-piece decompositions with full vertical
supplies on a sufficiently long finite range. Applies also after multiplying
by a held indicator at `x`. -/
class AddTheorem : Prop where
  charge_add (z : Plane) (b : ℝ) {q : ℚ≥0} (hq : 0 < q)
      {d W : ℝ} (hd : d < 0) (hW : 0 < W)
      {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ h : ℚ≥0, 0 < h ∧ ∀ᶠ S : ℝ in atTop,
      ∀ (t : ℝ) {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] [Finite L]
        (a : Apt N) (c : LocalScene p N) (P : Probe c.D.data L)
        (K : Kit c.s p N L) (u : Set L) (X Y : Signal p L),
      let x : Book N := ((a.site z).1, z.im + t)
      K.Good → Offer.record x u ∈ K.stock →
      Split c K t S d W X → Split c K t S d W Y →
      Available c P K (Offer.step c.frame x (bit u * X) b h) →
      Available c P K (Offer.step c.frame x (bit u * Y) b h) →
      Charge c P K {Offer.step c.frame x (bit u * (X + Y)) (b - η) q} ε

end Vertical.Catalyst
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
