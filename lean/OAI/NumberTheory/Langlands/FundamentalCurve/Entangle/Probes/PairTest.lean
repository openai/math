module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes

/-! Duality of paired tests with cone-valued degrees. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
namespace Probes

open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]
variable {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J)
variable {κ : Fin 2 → ℝ}

lemma sq_mix {g : Test ι →ₗ[ℝ] ℝ} (hg : ∀ T ∈ tests ι, 0 ≤ g T)
    (b : Fin 2) (x y : ι → ℝ) :
    g (mix b x y)^2 ≤ g (probe b x) * g (probe b y) := by
  have h : discrim (g (probe b x)) (2*g (mix b x y)) (g (probe b y)) ≤ 0 := by
    apply discrim_le_zero
    intro t
    refine le_trans (hg _ (probe_mem b (t • x + y))) (le_of_eq ?_)
    rw [probe_add]
    simp only [probe_smul, mix_smul1, map_add, map_smul, smul_eq_mul]
    ring
  unfold discrim at h
  linarith

lemma causal_val (hk : ∀ b, κ b ∈ Set.Ioc 0 1)
    {g : Test ι →ₗ[ℝ] ℝ} (hg : ∀ T ∈ tests ι, 0 ≤ g T) :
    (X.val Y κ g).Causal := by
  refine ⟨hg _ X.mem, hg _ Y.mem, ?_⟩
  rw [Lor.Q_eq, sub_nonneg]
  simp only [val, test, map_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  simp only [z]
  split
  · next h =>
      rw [map_smul, smul_eq_mul, mul_pow, Real.sq_sqrt (hk _).1.le, ← h]
      exact (mul_le_of_le_one_left (sq_nonneg _) (hk _).2).trans (sq_mix hg ..)
  · rw [map_zero, zero_pow (by decide)]
    exact mul_nonneg (hg _ (probe_mem _ _)) (hg _ (probe_mem _ _))

def pairTest (κ : Fin 2 → ℝ) (p : Lor (I × J)) : Test ι :=
  p.1 • Y.test + p.2.1 • X.test - (2:ℝ) • ∑ i, p.2.2 i • X.z Y κ i

omit [Fintype ι] in
lemma pair_val (p : Lor (I × J)) (g : Test ι →ₗ[ℝ] ℝ) :
    p.pair (X.val Y κ g) = g (X.pairTest Y κ p) := by simp [Lor.pair, val, pairTest]

open Matrix

private def quad (b : Fin 2) (v : ι → ℝ) : Test ι →ₗ[ℝ] ℝ where
  toFun T := star v ⬝ᵥ (sym T b) *ᵥ v
  map_add' := by simp [add_mulVec]
  map_smul' := by simp [smul_mulVec]

private lemma quad_nonneg (b : Fin 2) (v : ι → ℝ) : ∀ T ∈ tests ι, 0 ≤ quad b v T :=
  fun _ h => (posSemidef_iff_dotProduct_mulVec.mp (h b)).2 v

lemma pairTest_mem (hk : ∀ b, κ b ∈ Set.Ioc 0 1)
    {p} (hp : Lor.Causal p) : X.pairTest Y κ p ∈ tests ι := by
  intro b
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hermitian_sym .., fun v => ?_⟩
  change 0 ≤ quad b v _
  rw [←pair_val]
  exact hp.pair_nonneg (causal_val X Y hk (quad_nonneg _ _))

lemma pairTest_int (hk : ∀ b, κ b ∈ Set.Ioc 0 1)
    (hx : X.test ∈ interior (tests ι)) {p} (hp : Lor.Timelike p) :
    X.pairTest Y κ p ∈ interior (tests ι) := by
  refine interior_iff_posDef.mpr fun b =>
    posDef_iff_dotProduct_mulVec.mpr ⟨hermitian_sym .., fun v hv => ?_⟩
  change 0 < quad b v _
  rw [←pair_val]
  refine hp.pair_pos (causal_val X Y hk (quad_nonneg _ _)) fun h => ?_
  have := (interior_iff_posDef.mp hx b).dotProduct_mulVec_pos hv
  exact this.ne' (congrArg Prod.fst h)
