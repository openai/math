module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.ColorLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ColorLane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterCross.Cluster
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks

/-!
# Cluster crossings

Paper 1, `toric:clusters`, `mixed:assembled`. See `Lane` for the meaning of compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace ETape.Color

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
variable {F : GField}

/-- Local rules for colored slots. Use with valid tapes/colors and sector decomposition
of the prime places according to the palette. -/
structure Clustered (c : t.Color F) (A : Palette R F) : Prop where
  spans (v : FinPlace F) (B w) {a b : ℝ} (s : Set F.G) :
    a ≤ b → (∀ g ∈ s, ∀ σ ∈ v.inertia ℚ, g * σ ∈ s) →
    A.sp v a b (t.S B w) (c.cell B w s) ⊔
      A.sp v a b (t.S B w) (c.cell B w sᶜ) = ⊤
  sends {v : FinPlace F} {j B C s s'} {a b : ℝ} :
    a ≤ b → Price.ClusterCross v j B C s s' (b-a) →
    (c.lane B s).Sends (c.lane C s') (A.place v) a b
  unramified (p : Nat.Primes) (h : P.Eval p → F.G) :
    (∀ v : FinPlace F, v.p = p → v.ramIdx ℚ = 1) →
    (∀ v : FinPlace F, v.p = p → ∀ e : P.Eval p, e.Picks (A.place v) → h e = v.arFrob ℚ) →
    c.LocalAt p h

end ETape.Color

end OAI.NumberTheory.Langlands.ArithmeticIntersections
