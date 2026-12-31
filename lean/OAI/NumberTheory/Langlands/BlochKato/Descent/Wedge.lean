module

public import OAI.Analysis.Langlands.Age.Valid
import OAI.Analysis.Langlands.Age.Support

/-!
# Localization in the convolution estimate

The one-sided approximate identity is only needed on the forgiving side:
global loss is controlled with V-weight, while H-weight would have a free tail.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Analysis.Langlands

open Filter Topology _root_.MeasureTheory Age TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {M : Age.Score G} {X Y : ℝ}

/-- The integrated upper bound on the merge profile, tested against
continuous positive null Ages. -/
def Tested (M : Age.Score G) (X Y : ℝ) (g : TimeGroup G → ℝ) : Prop :=
  ∀ U : Age G, M.Null U → 0 ≤ U → Continuous U →
    ∀ l, l ≤ g → Integrable (fun k => U k * l k) (kappa G) →
    ∫ k, U k * l k ∂kappa G ≤ H U * X + V U * Y

/-- A reference profile on which the inequality is an equality. -/
def Benchmark (M : Age.Score G) (X Y : ℝ) (g : TimeGroup G → ℝ) : Prop :=
  ∀ U : Age G, M.Null U →
    Integrable (fun k => U k * g k) (kappa G) ∧
    ∫ k, U k * g k ∂kappa G = H U * X + V U * Y


theorem Tested.no_rise {g r} (h : Tested M X Y g) (valid : M.Valid)
    (avg : Benchmark M X Y r) (C : ℝ) (c_pos : 0 < C)
    (bound : ∀ k, r k - C * u k ≤ g k) (δ : ℝ) (d_pos : 0 < δ)
    {k₀} (rise : ∀ᶠ k in 𝓝 k₀, r k + δ * u k ≤ g k) : False := by
  obtain ⟨b,-,ct,pos,big,out⟩ := valid.rich.bump k₀ {k | r k + δ * u k ≤ g k} rise
  have vb : 0 < V b :=
    integral_pos_of_integrable_nonneg_nonzero (continuous_u.mul ct)
      b.integrable_u (fun k => mul_nonneg (u_pos k).le (pos k))
      (mul_pos (u_pos k₀) big).ne'
  obtain ⟨U,dom,null,small,cont⟩ := valid.majorant_V b (δ * V b / C) (by positivity)
  have pn := pos.trans dom
  let l k := r k - C * u k + ((C+δ) * (u k * b k)) / U k
  have bp (k) : 0 ≤ b k := pos k
  have bu (k) : b k ≤ U k := dom k
  have le : l ≤ g := by
    intro k
    rcases (bp k).eq_or_lt with z|z
    · simpa [l,z.symm] using bound k
    refine le_trans ?_ (show r k + δ * u k ≤ g k from
      of_not_not (fun n => z.ne' (out k n)))
    dsimp [l]
    rw [← le_sub_iff_add_le', div_le_iff₀ (z.trans_le (bu k))]
    have := u_pos k
    linear_combination ((C+δ)*u k)*(bu k)
  obtain ⟨int,eq⟩ := avg U null
  have e : (fun k => U k * l k) =
      fun k => (U k * r k - C * (u k * U k)) + (C+δ) * (u k * b k) := by
    ext k
    by_cases z : U k = 0
    · rw [z,le_antisymm ((bu k).trans z.le) (bp k)]; ring
    unfold l
    field_simp
  have ii := U.integrable_u.const_mul C
  have jj := b.integrable_u.const_mul (C+δ)
  have t := h U null pn cont l le (by rw [e]; exact (int.sub ii).add jj)
  have zz : Integrable (fun k => U k * r k - C * (u k * U k)) (kappa G) := int.sub ii
  rw [e, integral_add zz jj, integral_sub int ii,
    integral_const_mul, integral_const_mul, eq] at t
  change _ - C * V U + (C+δ) * V b ≤ _ at t
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ c_pos] at small
  linarith

theorem Tested.bound {g r} (h : Tested M X Y g) (valid : M.Valid)
    (avg : Benchmark M X Y r)
    (loss : ∃ C : ℝ, ∀ k, r k - C * u k ≤ g k)
    {k₀} (cr : ContinuousAt r k₀) (ls : LowerSemicontinuousAt g k₀) :
    g k₀ ≤ r k₀ := by
  obtain ⟨C,bound⟩ := loss
  by_contra! bad
  obtain ⟨a,r1,r2⟩ := exists_between bad
  obtain ⟨z,j,j'⟩ := exists_between r1
  let δ := (z - r k₀)/u k₀
  have d : 0 < δ := div_pos (sub_pos.mpr j) (u_pos _)
  apply h.no_rise valid avg (max 1 C) (by positivity) _ δ d (k₀ := k₀)
  · have top : r k₀ + δ * u k₀ < a := by
      rwa [div_mul_cancel₀ _ (u_pos k₀).ne', add_sub_cancel]
    filter_upwards [ls a r2,
      (cr.add (continuousAt_const.mul continuous_u.continuousAt)).eventually_lt_const top]
      with k up lo
    exact le_of_lt (lo.trans up)
  · intro k
    apply le_trans _ (bound k)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right ..) (u_pos k).le) _


private theorem affine_benchmark : Benchmark M X Y (fun k => X + Y * u k) := by
  intro U _
  have i := U.integrable.mul_const X
  have j := U.integrable_u.mul_const Y
  have e (k) : U k * (X + Y * u k) = U k * X + (u k * U k) * Y := by ring
  simp_rw [e]
  refine ⟨i.add j,?_⟩
  rw [integral_add i j, integral_mul_const, integral_mul_const]
  rfl

theorem Tested.less {g r : TimeGroup G → ℝ} (h : Tested M X Y g)
    (A B : ℝ) (le : ∀ k, r k ≤ g k + (A + B * u k)) :
    Tested M (X+A) (Y+B) r := by
  intro U null pos ct l low i
  obtain ⟨j,c⟩ := affine_benchmark (X := A) (Y := B) U null
  have z := h U null pos ct (fun k => l k - (A + B * u k))
    (fun k => sub_le_iff_le_add.mpr ((low k).trans (le k)))
    (by simp_rw [mul_sub]; exact i.sub j)
  simp_rw [mul_sub] at z
  rw [integral_sub i j,c] at z
  linarith

theorem tested_limit {ι : Type*} {m : Filter ι} [m.NeBot]
    {g : TimeGroup G → ℝ} {a b : ι → ℝ}
    (a' : Tendsto a m (𝓝 X)) (b' : Tendsto b m (𝓝 Y))
    (h : ∀ᶠ i in m, Tested M (a i) (b i) g) : Tested M X Y g := by
  intro U n p c l low int
  exact ge_of_tendsto ((a'.const_mul _).add (b'.const_mul _))
    (h.mono fun _ t => t U n p c l low int)

open scoped RealInnerProductSpace

def mergeAge (x y : Age G) (k : TimeGroup G) :=
  x + rt k • y.left k⁻¹

theorem continuous_mergeVec (law : M.Sound) (x y : Age G) :
    Continuous (fun k => M.vec (mergeAge x y k)) := by
  simp_rw [mergeAge, map_add, map_smul]
  exact continuous_const.add (continuous_rt.smul
    ((law.continuous_left y).comp continuous_inv))

private theorem price_cross (law : M.Sound) (x y : Age G) (k : TimeGroup G) :
    M.Q (mergeAge x y k) =
      M.Q x + u k * M.Q y +
        rt k * ⟪M.vec (y.check.right k), M.vec x.check⟫ := by
  rw [← law.Q_check (mergeAge x y k), mergeAge, check_add, check_smul,
    left_check, inv_inv,
    Score.Q_add, Score.Q_smul, law.Q_right, law.Q_check, law.Q_check,
    map_smul, real_inner_smul_right, real_inner_comm,
    show rt k ^ 2 = u k from by rw [rt,u,sq,←Real.exp_add,add_halves]]

theorem benchmark_merge (law : M.Sound) {x y : Age G}
    (hx : x.Compact) (hy : y.Compact) (a b : ℝ) :
    Benchmark M (M.Q x - a) (M.Q y - b)
      (fun k => M.Q (mergeAge x y k) - (a + u k * b)) := by
  intro U n
  let f (k : TimeGroup G) := M.Q x - a + (M.Q y - b) * u k
  have z := affine_benchmark (X := M.Q x - a) (Y := M.Q y - b) U n
  change Integrable (fun k => U k * f k) _ ∧ ∫ k, U k * f k ∂kappa G = _ at z
  let g k := ⟪M.vec (y.check.right k), M.vec x.check⟫
  have ker : M.Kernel (y.convolve x.check) g := law.convolution _ _ hy hx.check
  have eq (k) : U k * (M.Q (mergeAge x y k) - (a + u k * b)) =
      U k * f k + U.sig k * g k := by
    rw [price_cross law, U.sig_apply]
    unfold f g; ring
  obtain ⟨C,w⟩ := ker.bounded
  have j : Integrable (fun k => U.sig k * g k) (kappa G) := by
    simp_rw [mul_comm _ (g _)]
    exact U.regular.integrable.bdd_mul (c := C) ker.continuous.aestronglyMeasurable
      (Eventually.of_forall fun _ => le_trans (Real.norm_eq_abs _).le (w _))
  simp_rw [eq]
  refine ⟨z.1.add j, ?_⟩
  rw [integral_add z.1 j, z.2, ← ker.inner U, n.vec, inner_zero_left, add_zero]

theorem Tested.merge {g} (valid : M.Valid) {x y : Age G}
    (hx : x.Compact) (hy : y.Compact) {a b : ℝ}
    (h : Tested M (M.Q x - a) (M.Q y - b) g)
    (loss : ∃ C : ℝ, ∀ k, M.Q (mergeAge x y k) - (a + u k * C) ≤ g k)
    {k₀} (ls : LowerSemicontinuousAt g k₀) :
    a + u k₀ * b ≤ M.Q (mergeAge x y k₀) - g k₀ := by
  rw [le_sub_comm]
  refine h.bound valid (benchmark_merge valid.toSound hx hy a b) ?_ ?_ ls
  · obtain ⟨C,w⟩ := loss
    refine ⟨C-b, fun k => le_trans ?_ (w k)⟩
    exact le_of_eq (by ring)
  · exact ((((continuous_mergeVec valid.toSound x y).norm.pow 2).div_const 2).sub
      (continuous_const.add (continuous_u.mul continuous_const))).continuousAt

end Descent
end OAI.NumberTheory.Langlands.BlochKato
