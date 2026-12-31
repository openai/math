module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Gridding with a thin boundary budget

A `Camera` codes a list φ of real coordinates at a chosen resolution R. We choose
the offset by maximizing a **convex** absolute-value integral minus quadratic cost.
Thus we get a linear boundary-layer mass bound down to *all* scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace OAI.Analysis.Langlands.Age

/-- A finite code. -/
structure Camera (X : Type*) where
  n : ℕ
  snap : X → Fin n

namespace Camera

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]

/-- Good resolution on [-M,M], thin boundary layers for measure μ with mass at most M. -/
structure Clear (C : Camera X) (φ : X → ι → ℝ) (μ : Measure X) (M R : ℝ) : Prop where
  count : C.n ≤ (10 * M * R)^Fintype.card ι
  measurable : Measurable C.snap
  congr {x y} : φ x = φ y → C.snap x = C.snap y
  fine {x y} (h : C.snap x = C.snap y)
    (hx : ∀ i, |φ x i| ≤ M) (hy : ∀ i, |φ y i| ≤ M) (i : ι) :
      |φ x i - φ y i| ≤ 1 / R
  layers (r : ℝ) (hr : 0 < r) : ∃ s : Set X, MeasurableSet s ∧
    μ.real s ≤ (Fintype.card ι * 100 * M * R) * r ∧
    (∀ x, x ∉ s → ∀ y, (∀ i, |φ x i - φ y i| ≤ r) → C.snap x = C.snap y)

variable {μ : Measure X} [IsFiniteMeasure μ] {M R : ℝ}

private theorem center {u : X → ℝ} (hu : Integrable u μ) (hu' : Measurable u)
    (hM : 1 ≤ M) (hm : μ.real univ ≤ M) :
    ∃ c ∈ Icc (1/4 : ℝ) (3/4), ∀ r : ℝ, 0 < r →
      μ.real {x | |u x - c| ≤ r} ≤ 100 * M * r := by
  let f (c : ℝ) := ∫ x, |u x - c| ∂μ
  have hi (c) : Integrable (fun x => |u x - c|) μ := (hu.sub (integrable_const c)).abs
  have hf (a b : ℝ) : f a - f b ≤ M * |a-b| := by
    calc
      _ = ∫ x, |u x - a| - |u x - b| ∂μ := (integral_sub (hi _) (hi _)).symm
      _ ≤ ∫ _ : X, |a - b| ∂μ := integral_mono ((hi _).sub (hi _))
        (integrable_const _) fun x => (abs_sub_abs_le_abs_sub ..).trans (by
          rw [sub_sub_sub_cancel_left, abs_sub_comm])
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg (a-b))
  have hpos : 0 < M := by linarith
  have hc : Continuous f := by
    refine (lipschitzWith_iff_dist_le_mul.mpr ?_ :
      LipschitzWith ⟨M, hpos.le⟩ f).continuous
    intro x y
    rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨hf x y, (hf y x).trans_eq (by rw [abs_sub_comm y]; rfl)⟩
  obtain ⟨c, -, win⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (show Continuous (fun x => f x - 8 * M * (x - 1/2)^2) by fun_prop).continuousOn
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal] at win
  have hmarg : c ∈ Icc (1/4 : ℝ) (3/4) := by
    have h := win (1/2) (by constructor <;> norm_num)
    have : 8 * |c - 1/2|^2 ≤ |c - 1/2| := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      rw [sq_abs]
      linarith [hf c (1/2)]
    have : |c - 1/2| ≤ 1/4 := by nlinarith
    rw [abs_le] at this
    constructor <;> linarith
  refine ⟨c, hmarg, fun r hr => ?_⟩
  rcases le_total (1/8) r with hr'|hr'
  · refine le_trans (measureReal_mono (subset_univ _)) (hm.trans ?_)
    nlinarith
  have h₁ := win (c + 2*r) (by constructor <;> linarith [hmarg.1, hmarg.2])
  have h₂ := win (c - 2*r) (by constructor <;> linarith [hmarg.1, hmarg.2])
  let s := {x | |u x - c| ≤ r}
  have hs : MeasurableSet s := measurableSet_le (hu'.sub_const c).norm measurable_const
  apply (mul_le_mul_iff_left₀ hr).mp
  calc
    μ.real s * r = ∫ x, s.indicator (fun _ => r) x ∂μ := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ (∫ x, (|u x - (c + 2*r)| + |u x - (c - 2*r)|) -
         2*|u x - c| ∂μ) := by
      refine integral_mono ((integrable_const _).indicator hs)
        (((hi _).add (hi _)).sub ((hi _).const_mul _)) (fun x => ?_)
      dsimp only
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        change |u x - c| ≤ r at hx
        linarith [neg_le_abs (u x - (c + 2*r)), le_abs_self (u x - (c - 2*r))]
      · rw [indicator_of_notMem hx, sub_nonneg]
        exact (abs_add_le _ _).trans' (by
          rw [show u x - (c + 2*r) + (u x - (c - 2*r)) = 2*(u x - c) by ring, abs_mul]
          norm_num)
    _ = f (c + 2*r) + f (c - 2*r) - 2 * f c := by
      simp only [f]
      rw [integral_sub, integral_add (hi _) (hi _), integral_const_mul]
      · exact (hi _).add (hi _)
      · exact (hi _).const_mul _
    _ ≤ _ := by nlinarith [mul_nonneg hpos.le (sq_nonneg r)]

private theorem same_floor {x y c r : ℝ} (hc : c ∈ Icc (1/4 : ℝ) (3/4))
    (hr : r < 1/4) (h : r < |Int.fract x - c|) (hy : |x-y| ≤ r) :
    ⌊x-c⌋ = ⌊y-c⌋ := by
    rw [abs_le] at hy
    rcases lt_abs.mp h with h|h
    · have hx := Int.fract_lt_one x
      simp only [Int.fract] at h hx
      trans ⌊x⌋
      · rw [Int.floor_eq_iff]; constructor <;> linarith [hc.1]
      · symm; rw [Int.floor_eq_iff]; constructor <;> linarith [hc.1]
    · have hx := Int.fract_nonneg x
      simp only [Int.fract] at h hx
      trans (⌊x⌋ - 1)
      · rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hc.2]
      · symm; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hc.2]

private theorem one_dim {f : X → ℝ} (hf : Measurable f) (hM : 1 ≤ M)
    (hm : μ.real univ ≤ M) (hR : 1 ≤ R)
    {N : ℕ} (hN : 4*M*R ≤ N) :
    ∃ q : X → Fin (N+1), Measurable q ∧
      (∀ x y, f x = f y → q x = q y) ∧
      (∀ x y, q x = q y → |f x| ≤ M → |f y| ≤ M → |f x - f y| ≤ 1/R) ∧
      ∀ r : ℝ, 0 < r → ∃ s : Set X, MeasurableSet s ∧
        μ.real s ≤ 100 * M * R * r ∧
        (∀ x, x ∉ s → ∀ y, |f x - f y| ≤ r → q x = q y) := by
  have rp : 0 < R := by linarith
  let g x := (f x + M) * R + 1
  have hg : Measurable g := by unfold g; fun_prop
  have hi : Integrable (fun x => Int.fract (g x)) μ := by
    refine Integrable.of_bound hg.fract.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg (g x))]
    exact (Int.fract_lt_one _).le
  obtain ⟨c, hc, h⟩ := center hi hg.fract hM hm
  let pack (z : ℤ) : Fin (N+1) := ⟨min z.toNat N, by omega⟩
  let q (x : X) := pack ⌊g x - c⌋
  have hq {x} (hx : |f x| ≤ M) : ((q x).val : ℤ) = ⌊g x - c⌋ := by
    rcases abs_le.mp hx with ⟨l, u⟩
    have h1 : 0 ≤ ⌊g x - c⌋ := Int.floor_nonneg.mpr (by
      dsimp only [g]; nlinarith [hc.2])
    have h2 : (⌊g x - c⌋ : ℝ) ≤ N := (Int.floor_le _).trans (by
      dsimp only [g]; nlinarith [hc.1])
    have : ⌊g x - c⌋ ≤ (N : ℤ) := by exact_mod_cast h2
    dsimp only [q, pack]
    omega
  refine ⟨q, (measurable_of_countable pack).comp (hg.sub_const c).floor,
    fun x y h => by simp [q, g, h], ?_, ?_⟩
  · intro x y h hx hy
    obtain ⟨lx,ux⟩ := Int.floor_eq_iff.mp (hq hx).symm
    obtain ⟨ly,uy⟩ := Int.floor_eq_iff.mp (hq hy).symm
    rw [h] at lx ux
    dsimp only [g] at lx ly ux uy
    rw [le_div_iff₀ rp, ← abs_of_pos rp, ← abs_mul, abs_le]
    constructor <;> linarith
  · intro r hr
    rcases lt_or_ge (R*r) (1/4) with lt|ge
    · refine ⟨{x | |Int.fract (g x) - c| ≤ R*r}, measurableSet_le (hg.fract.sub_const c).norm measurable_const, ?_,
        fun x hx y hy => ?_⟩
      · simpa [mul_assoc] using h (R*r) (by positivity)
      · refine congrArg pack (same_floor hc lt (lt_of_not_ge hx) ?_)
        dsimp [g]
        rw [add_sub_add_right_eq_sub, ← sub_mul, add_sub_add_right_eq_sub, abs_mul,
            abs_of_pos rp, mul_comm]
        gcongr
    · refine ⟨univ, MeasurableSet.univ, hm.trans ?_, by simp⟩
      nlinarith

/-- A clear camera always exists. -/
theorem exists_clear {φ : X → ι → ℝ} (hφ : Measurable φ) (hM : 1 ≤ M)
    (hm : μ.real univ ≤ M) (hR : 1 ≤ R) :
    ∃ C : Camera X, C.Clear φ μ M R := by
  classical
  let N := ⌈4*M*R⌉₊
  choose q mq cq fq lq using fun i =>
    one_dim ((measurable_pi_apply i).comp hφ) hM hm hR (N := N) (Nat.le_ceil _)
  let e := Fintype.equivFin (ι → Fin (N+1))
  refine ⟨⟨_, fun x => e (fun i => q i x)⟩,
    ?_, (measurable_of_countable e).comp (Measurable.of_eval mq), ?_, ?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
    have h : (N : ℝ) < 4*M*R+1 := Nat.ceil_lt_add_one (by nlinarith)
    gcongr
    nlinarith
  · intro x y h
    exact congrArg e (funext fun i => cq i x y (congrFun h i))
  · intro x y h hx hy i
    exact fq i x y (congrFun (e.injective h) i) (hx i) (hy i)
  · intro r hr
    choose s ms bs qs using fun i => lq i r hr
    refine ⟨⋃ i, s i, MeasurableSet.iUnion ms, ?_, fun x hx y hy => ?_⟩
    · refine (measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum (fun i _ => bs i)).trans ?_)
      simp [mul_assoc]
    · exact congrArg e (funext fun i => qs i x (fun h => hx (mem_iUnion.mpr ⟨i,h⟩)) y (hy i))

end Camera
end OAI.Analysis.Langlands.Age
