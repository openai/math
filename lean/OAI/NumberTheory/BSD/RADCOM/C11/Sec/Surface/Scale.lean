module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Lower
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Scale
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Deck

/-!
# Amplified surfaces

At scale n with N = vol n, amplify both probes by amp n, the diagonal
charge by N, each graph to a batch.

Lower bound on normalized slice sum with weights rounded per batch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR

variable {I J Λ : Type} [Fintype I] [Fintype J]
  {C : Sheet} [C.Linear KB] {V : C.Ob}
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)
  [C.Length] [C.Complete]
  (F : J → C.Cut) (a : J → ℝ)
  [Fintype Λ]
open Rand

def amplify (n : ℕ) : SitePlane I (Batch a n) where
  x := amp n • p.x
  y := amp n • p.y
  k := (amp n : ℤ)^2 * p.k
  r j := p.r j.1

local notation "P" => p.amplify a

section
omit [Fintype I] [Fintype J]

lemma amplify_x (n) : (P n).x = amp n • p.x := rfl
lemma amplify_y (n) : (P n).y = amp n • p.y := rfl
lemma amplify_k (n) : (P n).k = (amp n : ℤ)^2 * p.k := rfl
lemma amplify_r (n j) : (P n).r j = p.r j.1 := rfl

lemma amplify_k_real (n) : ((P n).k : ℝ) = vol n * p.k := by simp [amplify_k, vol_eq]

lemma amplify_slope (n j) : (P n).slope j = amp n • p.slope j.1 := by
  rw [slope, slope, amplify_x, amplify_y, amplify_r, smul_add, smul_comm]

lemma amplify_cross (n j l) : (P n).cross j l = p.cross j.1 l.1 := rfl

end

section
omit [Fintype J] [Fintype Λ]

lemma amplify_core (n i) :
    core A (P n).x (P n).y (P n).k i = (amp n : ℤ)^2 • core A p.x p.y p.k i :=
  core_nsmul ..

lemma amplify_det (n i) :
    ((core A (P n).x (P n).y (P n).k i).det : ℝ) =
      (vol n)^2 * (core A p.x p.y p.k i).det := by
  simp only [amplify_core, Matrix.det_smul, Fintype.card_fin, vol_eq]
  push_cast
  rfl

lemma amplify_pos (h : p.Positive A) (n) : (P n).Positive A := by
  intro i
  rw [amplify_core]
  have m := amp_pos n
  constructor
  · exact mul_pos (by positivity) (h i).1
  · rw [Matrix.det_smul]
    exact mul_pos (by positivity) (h i).2

def Tall : Prop := ∀ i, mass a + A.width i p.x < (p.k : ℝ)

end

omit [Fintype Λ] in
lemma amplify_tall (ha : ∀ j, 0 ≤ a j) (h : p.Tall A a)
    {K : ℕ} (hK : p.k = K) (n i) :
    (P n).total A i 0 0 < (2 * K * den n : ℕ) := by
  rw [total_hor, amplify_x, Atlas.width_nsmul]
  have h₁ := total_le ha n
  have h₂ := mul_lt_mul_of_pos_right (h i) (vol_pos n)
  unfold Rand.total at h₁
  rw [Int.natCast_mul, Int.natCast_mul, ← hK, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [amplify_k_real, ← vol_eq]
  change _ < _ * vol n
  linarith only [h₁,h₂]

/-- Bill at real weights and assigned scalar credits c. -/
def bill (c : J → ℝ) : ℝ :=
  (∑ i, (core A p.x p.y p.k i).det * len (g.lane.cut {i})) +
    (∑ j, a j * (c j + p.k * ((p.r j : ℝ)^2 + 1) * len (F j))) +
    (∑ j, ∑ l, a j * a l * p.cross j l * len (F j ⊓ F l)) / 2

omit [C.Complete] in
lemma continuous_bill (c : J → ℝ) : Continuous (fun w ↦ p.bill g A F w c) := by
  unfold bill
  fun_prop

variable [C.Reg] [CodeFacts]

def strip (n i : ℕ) : ℝ :=
  𝖤 (fun b ↦ len ((P n).slice g A (fun j ↦ F j.1) b i)) / vol n

lemma bill_le (ha : ∀ j, 0 ≤ a j) (hp : p.Positive A) (ht : p.Tall A a)
    (c : J → ℝ) (hc : ∀ j, g.Lower A (p.slope j) (F j) (c j))
    {K : ℕ} (hK : p.k = K) (n) :
    p.bill g A F (rounded a n) c ≤
      (∑ i ∈ Finset.range (2 * K * den n), p.strip g A F a n i) / vol n := by
  unfold strip
  have v := vol_pos n
  rw [← Finset.sum_div, div_div, ← pow_two, le_div_iff₀' (by positivity), ← law.sum]
  simp_rw [(P n).slice_sum _ _ _ _ _ (p.amplify_tall A a ha ht hK n)]
  have credit (j : Batch a n) : g.Lower A ((P n).slope j) (F j.1) (vol n * c j.1) := by
    rw [amplify_slope, vol_eq, g.lower_nsmul]
    exact hc _
  refine le_trans (le_of_eq ?_) ((P n).lower g A _ _ (p.amplify_pos A a hp n) credit)
  rw [bill, mul_add, mul_add, mul_div_assoc']
  simp only [amplify_r, amplify_k_real, amplify_cross, amplify_det]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg (· / 2) ?_)
  · simp only [Finset.mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rounded]
    field_simp
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    unfold rounded
    field_simp

end OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
