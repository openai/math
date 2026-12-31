module

public import OAI.NumberTheory.Langlands.Bose.Window
public import OAI.NumberTheory.Langlands.Bose.Label
public import OAI.NumberTheory.Langlands.Bose.Fresh
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval

/-!
# Exact sensor price

The seam uses this price with the *same* fresh slot measured at both
ends, possibly to different bodies and profiles. The band can vary per
coordinate but needs to cover both ends at once.
-/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor _root_.MeasureTheory

/-- API assumption; theorem `freshWindowAPI` for closure. -/
class FreshWindowAPI : Prop where
  join : ∀ {K} [Field K] {p : Price Space K} {τ}, p.MetricLaw τ → τ.side = 0 →
    ∀ {b : ℝ}, 0 < b →
    ∀ {ι L} [Fintype ι] [Fintype L] [Nonempty L] {q} {y : ι → L → K},
    Fresh p τ q y →
    ∀ {B C : Body} {f g : ι → ℂ → ℝ},
    (∀ i, ∃ a, InBand a (q*a) B (f i) ∧ InBand a (q*a) C (g i)) →
    ∀ T : ℝ,
    p.cost ((
      (labels B.base id * ∏ i, window b B (f i) (y i)) *
      (labels C.base id * ∏ i, window b C (g i) (y i)).place (pt T 0 + ·)
    ).map (fun v => ∑ l, v l)) =
    ↑(meanWidth (B.bridge C T) * Real.log (Nat.card L) +
      ∑ i, ∫ z : Space,
        max (f i z.snd) (T * z.fst + g i z.snd) -
        max (B z.snd) (T * z.fst + C z.snd)
        ∂(beta b))

end OAI.NumberTheory.Langlands.Bose
