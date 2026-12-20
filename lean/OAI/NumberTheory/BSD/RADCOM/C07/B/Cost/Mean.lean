module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Fee
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets

/-!
# Staircase and mean fee comparison
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

class FeeTheory : Prop where
  /-- Staircase: two opposing chains; the tensor rectangles between
  them, intersected, pay at most sum of normalized fee bounds. -/
  stair {W : Coh} [W.Core]
    {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B)
    {ι : Type} [LinearOrder ι] {x y : ι → W.G.Cut} {a b : ℝ}
    (hx : Antitone x) (hy : Monotone y)
    (hxa : 0 ≤ a) (hyb : 0 ≤ b)
    (xfee : ∀ i, W.Fee A (x i) a)
    (yfee : ∀ i, W.Fee B (y i) b) :
    W.Fee (A * B)
      (meets (W.η.ob A * W.η.ob B).full fun i =>
        (W.η.ob A).cross (W.η.ob B) (x i) (y i))
      (a * W.r B + W.r A * b)
  /-- Mean comparison. Y-fee bound from X-fee bound,
  if there is one comparing map per scale.
  Nonnegativity on X-side; only controlled poles required. -/
  compare {W : Coh} [W.Core] {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B)
    (nn : ∀ x, W.Reg A x → 0 ≤ W.qdeg A x)
    {X Y : ℝ → W.G.Cut} (hx : Antitone X) (hy : Antitone Y)
    {T J K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (xzero : ∀ t ≤ 0, X t = (W.η.ob A).full)
    (yzero : ∀ t ≤ 0, Y t = (W.η.ob B).full)
    (xfee : ∀ t ≤ T, W.Fee A (X t) J)
    (arrows : ∀ j : ℕ, ∃ f, W.Rational B A f ∧
      W.pole B A f ≤ K * (j + 1 : ℝ) ^ 2 ∧
      let δ := T * (1/2)^j / 16
      ∀ t, t + δ ≤ T → Y (t + δ) ≤ f.comap (X t) ∧ f.comap (X t) ≤ Y (t - δ)) :
    W.MeanFee T B Y (2 * J + 12 * K)

end OAI.NumberTheory.BSD.RADCOM.Coh
