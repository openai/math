module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Vault
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Stock
public import OAI.NumberTheory.Langlands.LMS.Scalar
import OAI.NumberTheory.Langlands.LMS.Average

/-!
# Distance data for stocks via disintegration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

open LMS BTMetric

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : LMS C} {L : Ω → LMS C} {d : Disintegration S μ L}
  {x y : S 1} {f g : Ω → ℝ}
  {J : Type} {s : J → Ω → ℝ}

private lemma normAvg (hx : d.Rel x (fun i => shift 0 (f i))) :
    Average μ (dist x 0 ^ 2) (fun i => f i ^ 2) := by
  have a := hx.integrable_dist_sq (d.rel_zero 1)
  have b := hx.integral_dist_sq (d.rel_zero 1)
  simp [dist_shift_self] at a b
  exact ⟨a,b⟩

private lemma corr (hx : d.Rel x (fun i => shift 0 (f i)))
    (hy : d.Rel y (fun i => shift 0 (g i))) :
    ∫ i, f i * g i ∂μ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2 := by
  have a : Average μ (dist x y ^ 2) (fun i => (f i - g i) ^ 2) := by
    have a := hx.integrable_dist_sq hy
    have b := hx.integral_dist_sq hy
    simp [dist_shift_shift_self] at a b
    exact ⟨a,b⟩
  refine Average.integral_eq (((((normAvg hx).add (normAvg hy)).sub a).div_const 2).congr
    (.of_forall fun i => ?_))
  dsimp
  ring

lemma vault_of_stock (hs : Stock μ s) (h : ∀ j, d.Scalar (s j)) : Vault S J := by
  choose x hx using h
  have hn (j) : dist (x j) 0 ^ 2 = 1 := by
    refine (normAvg (hx j)).eq (.const 1) (.of_forall fun i => ?_)
    dsimp
    rw [← sq_abs, hs.sign, one_pow]
  refine ⟨x, fun j => ?_, fun j => ?_, hn, fun j k hjk => ?_⟩
  · rw [((d.rel_zero _).shift _).le_iff (hx j)]
    exact .of_forall fun i => shift_mono_right _ (abs_le.mp (hs.sign _ _).le).1
  · rw [(hx j).le_iff ((d.rel_zero _).shift _)]
    exact .of_forall fun i => shift_mono_right _ (abs_le.mp (hs.sign _ _).le).2
  · have := corr (hx j) (hx k)
    rw [hs.orth hjk, hn, hn] at this
    linarith

private lemma val (hx : d.Rel x (fun i => shift 0 (f i)))
    (hl : shift 0 (-1) ≤ x) (hu : x ≤ shift 0 1) (hn : dist x 0 ^ 2 = 1) :
    ∀ᵐ i ∂μ, |f i| = 1 := by
  rw [((d.rel_zero _).shift _).le_iff hx] at hl
  rw [hx.le_iff ((d.rel_zero _).shift _)] at hu
  rw [(normAvg hx).eq_iff (.const 1) (by
    filter_upwards [hl,hu] with i hi hj
    have a := rk_mono hi; have b := rk_mono hj
    simp [rk_shift] at a b
    nlinarith)] at hn
  filter_upwards [hn] with i hi
  nlinarith [sq_abs (f i), abs_nonneg (f i)]

lemma exists_stock (d : Disintegration S μ L) (hL : ∀ i, (L i).UnitScalar)
    (h : Vault S J) : ∃ s : J → Ω → ℝ, Stock μ s := by
  classical
  obtain ⟨x,hl,hu,hn,hc⟩ := h
  let f (j : J) := d.unitVar hL (x j)
  let s j i := if |f j i| = 1 then f j i else 1
  have hx (j) : d.Rel (x j) (fun i => shift 0 (s j i)) := by
    have q : d.Rel (x j) (fun i => shift 0 (f j i)) := d.rel_unitVar hL _
    apply q.congr
    filter_upwards [val q (hl j) (hu j) (hn j)] with i hi
    simp [s, hi]
  refine ⟨s, fun j => ?_, fun j i => ?_, fun {j k} hjk => ?_⟩
  · have fm := (Lp.stronglyMeasurable (f j)).measurable
    exact Measurable.ite (measurableSet_eq_fun fm.norm measurable_const) fm measurable_const
  · dsimp [s]
    split
    · assumption
    · norm_num
  · rw [corr (hx j) (hx k), hn, hn, hc j k hjk]
    norm_num

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
