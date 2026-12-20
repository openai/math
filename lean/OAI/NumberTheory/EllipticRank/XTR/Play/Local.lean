module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Band
public import OAI.NumberTheory.EllipticRank.XTR.Taylor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

open _root_.OAI.NumberTheory.RankCircuits.Normal

@[internal] def cdf (s x : ℝˢ) := ★(curve s x)
theorem cdf_unit (s x) : 0 ≤ cdf s x ∧ cdf s x ≤ 1 := by
  standardize; exact curve_bounds ..

/-- Scalar Taylor with clipped square in second order.
Within cutoff, the cubic error fits the slack; outside, use
peeled second moment. -/
private theorem shifted {s t : ℝˢ} (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (J*t^2)) (x y : ℝˢ) :
    |htail s (x+t*y)^2 - htail s x^2 - 2*t*y*howe s x -
        cdf s x * (t^2 * Deck.square y)| ≤
      t^2 * (δ⁻¹ + 8 * peel clip y ^2) := by
  have pos : 0 < s := by trop
  have e :
      |htail s (x+t*y)^2 - htail s x^2 - 2*t*y*howe s x -
          cdf s x * (t^2*y^2)| ≤
        min 1 (2*|t*y|/s) * (t^2*y^2) := by
    rw [←mul_pow,mul_assoc 2]; standardize with pos; simpa using taylor pos x (t*y)
  by_cases k : |y| ≤ clip
  · unfold Deck.square; rw [min_eq_left k,sq_abs]
    apply e.trans
    rw [mul_left_comm]
    gcongr
    xtrop only [k,hs,small,sq_nonneg (peel clip y)]
  · have l : 0 ≤ cdf s x * (t^2 * Deck.square y) ∧
        cdf s x * (t^2 * Deck.square y) ≤ t^2*y^2 := by
      have cp := cdf_unit s x
      constructor
      · apply mul_nonneg cp.1; unfold Deck.square; positivity
      refine (mul_le_of_le_one_left ?_ cp.2).trans ?_
      · unfold Deck.square; positivity
      gcongr; unfold Deck.square; xtrop
    have m : t^2*y^2 ≤ t^2*(4 * peel clip y ^2) := by
      gcongr
      exact peel_square (by trop) (by trop)
    have z := e.trans (mul_le_of_le_one_left (by positivity) (min_le_left ..))
    have b : 0 ≤ cdf s x * (t^2*y^2) ∧ cdf s x * (t^2*y^2) ≤ t^2*y^2 := by xtrop only [cdf_unit s x]
    rw [abs_le] at z ⊢
    constructor <;> linarith only [m,l,z,b,show 0 ≤ t^2 * δ⁻¹ by trop]

/-- Variance expansion corresponding to one step. -/
private theorem diffuse {s t r : ℝˢ} (f : Fuel) (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (J*t^2)) (x)
    (e : s^2 + f.val * t^2 = r^2) :
    |htail r x^2 - htail s x^2 - cdf s x * (f.val*t^2)| ≤ t^2 * δ⁻¹ := by
  let a := hsqrt f.val*t
  have eq : a^2 = f.val*t^2 := by unfold a; rw [mul_pow]; congr 1; xtrop
  have pos : 0 < s := by trop
  have step : a^2 + s^2 = r^2 := by rw [eq,add_comm,e]
  rw [← eq]
  apply le_trans (b:= std taylorC * (|a| / s) * a^2)
  · standardize with pos step; exact heat pos x _ r step
  rw [eq,←mul_assoc,mul_comm _ (t^2)]
  gcongr
  xtrop

/-- Compare actual step with Gaussian one. -/
theorem local_heat {s t r : ℝˢ} (f : Fuel) (hs : δ⁻¹ ≤ s)
    (small : accuracy.Mod (J*t^2)) (x y)
    (e : s^2 + f.val * t^2 = r^2) :
    |htail s (x+t*y)^2 - htail r x^2 - 2*t*(y*howe s x) -
        t^2 * (Deck.square y * cdf s x - f.val * cdf s x)| ≤
      t^2 * (2*δ⁻¹ + 8*peel clip y ^ 2) := by
  have a := abs_le.mp (shifted hs small x y)
  have b := abs_le.mp (diffuse f hs small x e)
  rw [abs_le]
  constructor <;> linarith

end OAI.NumberTheory.RankCircuits.XTR.Player
