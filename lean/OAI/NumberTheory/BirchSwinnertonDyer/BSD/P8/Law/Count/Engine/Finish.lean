module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Stabilizer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Pair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-! ### The general average and its special case in genus one -/

theorem fixed_distribution {V : Type*} [AddCommGroup V] [Module (ZMod q) V] [Finite V]
    {e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q}
    (alt : e.IsAlt) (nd : e.Nondegenerate)
    (g : ℕ) (dim : finrank (ZMod q) V = 2*g) (f : ℕ → ℝ) :
    law e f = RS q g f :=
  law_unique _ (RS_start q) (RS_shift q) (RS_bias q) alt nd g dim f

theorem average {V : Type*} [AddCommGroup V] [Module (ZMod q) V] [Finite V]
    {e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q} [Fintype (Sp e)]
    (alt : e.IsAlt) (nd : e.Nondegenerate)
    (g r : ℕ) (dim : finrank (ZMod q) V = 2*g) :
    (𝔼 f : Sp e, conditional q r (nullity f)) =
      proportion q g r := by
  rw [← av_eq]
  exact (fixed_distribution q alt nd g dim _).trans (RS_cond q g r)

theorem elliptic_eq (r : ℕ) : proportion q 1 r = elliptic q r := by
  rw [proportion_sum, elliptic]
  simp only [sum_range_succ, sum_range_zero, zero_add, term, pow_zero, b_zero, div_one,
    pow_one, b_step, one_mul, argument]
  rw [zpow_sub₀ (qnz q), z_Q, zpow_ofNat]
  field_simp [qnz q,Qnz]
  rfl

/-! ### Explicit asymptotic as q grows -/

namespace Bound

def small (j : ℕ) := (Q q j * q)⁻¹

lemma small_pos (j : ℕ) : 0 < small q j := inv_pos.mpr (mul_pos (Qpos q _) (qp q))

omit [Fact q.Prime] in
lemma base : small q 0 = (q : ℝ)⁻¹ := by simp [small]

omit [Fact q.Prime] in
lemma next : small q 1 = ((q : ℝ)^3)⁻¹ := rfl

lemma mono : Antitone (small q) := by
  intro i j h
  unfold small
  gcongr
  · exact mul_pos (Qpos q _) (qp q)
  · exact pow_le_pow_right₀ (q1 q).le (by omega)

lemma half (j) : 2 * small q j ≤ 1 := by
  have k := mono q (Nat.zero_le j)
  rw [base] at k
  have h : 2 * (q : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (qp q)).mpr (q2 q)
  linarith

lemma sq2 : 2 ≤ (q : ℝ)^2 :=
  (q2 q).trans (le_self_pow₀ (q1 q).le (by decide))

lemma decay (j : ℕ) : 2 * small q (j+1) ≤ small q j :=
  calc
    _ ≤ (q : ℝ)^2 * small q (j+1) := by gcongr; exacts [(small_pos q _).le, sq2 q]
    _ = _ := by
      rw [small, small, Q_step]
      field_simp [qnz q, Qnz]

lemma product (g j : ℕ) :
    (∏ i ∈ range g, (1 - small q (i+j))) ∈ Set.Icc (1 - 2 * small q j) 1 := by
  induction g generalizing j with
  | zero => simpa using (small_pos q j).le
  | succ g ih =>
    rw [prod_range_succ', zero_add]
    simp only [show ∀ x : ℕ, x+1+j = x+(j+1) by omega]
    obtain ⟨l,h⟩ := ih (j+1)
    constructor
    · rw [mul_sub, mul_one]
      have k := mul_le_mul_of_nonneg_right h (small_pos q j).le
      linarith [decay q j]
    · exact _root_.le_trans (_root_.mul_le_of_le_one_left (by linarith [half q j]) h) (by linarith [small_pos q j])

lemma beta_tail (r : ℕ) (hr : 0 < r) :
    ∃ x ∈ Set.Icc (0:ℝ) (2 * small q 1),
      beta q r = (1-x) * (1 - (q:ℝ)⁻¹) := by
  have eqn (i : ℕ) : (q : ℝ)^(-(2 * (i:ℤ) + 1)) = small q i := by
    rw [zpow_neg, zpow_add₀ (qnz q), z_Q, zpow_one, small]
  obtain ⟨g,k⟩ : ∃ g, (r+1)/2 = g+1 := ⟨(r+1)/2 - 1, by omega⟩
  simp only [beta, eqn]
  rw [k, prod_range_succ', base]
  obtain ⟨l,h⟩ := product q g 1
  refine ⟨1 - ∏ i ∈ range g, (1 - small q (i+1)),
    ⟨by linarith, by linarith⟩, by ring⟩

def ratio (r j : ℕ) := (q : ℝ) / (Q q ((r+1)/2) * (Q q (j+1) - 1))

lemma ratio_pos (r j) : 0 < ratio q r j :=
  div_pos (qp q) (mul_pos (Qpos q _) (excess q _))

lemma ratio_step (r j) : term q r (j+1) = - term q r j * ratio q r j := by
  rw [term, term, b_step, pow_succ, ratio, argument]
  field_simp [(excess q j).ne', Qnz, bnz]

lemma ratio_small (r j) :
    ratio q r j ≤ 2 * small q ((r+1)/2 + j) := by
  have h : 2 ≤ Q q (j+1) :=
    (sq2 q).trans (pow_le_pow_right₀ (q1 q).le (by omega))
  calc
    _ = Q q (j+1) / (Q q (j+1) - 1) * small q ((r+1)/2 + j) := by
      rw [ratio, small, Q_add q ((r+1)/2)]
      field_simp [(excess q j).ne', qnz q, Qnz]
      rw [Q_step, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (excess q _)).mpr (by linarith))
      (small_pos q _).le

lemma ratio_le (r j) : ratio q r j ≤ 1 := (ratio_small q r j).trans (half q _)

lemma alternating (r g j : ℕ) :
    ∃ x ∈ Set.Icc (0:ℝ) (ratio q r j),
      (∑ i ∈ range (g+1), term q r (i+j)) = term q r j * (1-x) := by
  induction g generalizing j with
  | zero => exact ⟨0, ⟨le_rfl, (ratio_pos q _ _).le⟩, by simp⟩
  | succ g ih =>
    obtain ⟨x,⟨h,l⟩,k⟩ := ih (j+1)
    replace l := l.trans (ratio_le q _ _)
    refine ⟨ratio q r j * (1-x), ⟨mul_nonneg (ratio_pos q _ _).le (by linarith), ?_⟩, ?_⟩
    · rw [mul_sub, mul_one]
      exact sub_le_self _ (mul_nonneg (ratio_pos q _ _).le h)
    rw [sum_range_succ', zero_add]
    simp only [show ∀ i : ℕ, i+1+j = i+(j+1) by omega]
    rw [k, ratio_step]
    ring

omit [Fact q.Prime] in
lemma term_zero (r) : term q r 0 = 1 := by simp [term]

lemma initial : ratio q 0 0 = (q:ℝ)⁻¹ + ratio q 1 0 := by
  have h := (excess q 0).ne'
  norm_num [ratio, Q] at h ⊢
  field_simp [qnz q, h]
  ring

lemma error_zero (g : ℕ) :
    |1 - proportion q (g+1) 0 - (q : ℝ)⁻¹| ≤ 4 * small q 1 := by
  rw [proportion_sum, show beta q 0 = 1 by simp [beta], one_mul,
    sum_range_succ', term_zero]
  obtain ⟨x,⟨hx,hx'⟩,k⟩ := alternating q 0 g 1
  rw [k, ratio_step, term_zero]
  have ha : x ≤ 2 * small q 1 := hx'.trans (ratio_small q 0 1)
  have hb : ratio q 1 0 ≤ 2 * small q 1 := ratio_small q 1 0
  have h1 := mul_nonneg (ratio_pos q 0 0).le hx
  have h2 := mul_le_mul_of_nonneg_right (ratio_le q 0 0) hx
  rw [abs_le]
  constructor <;> linarith [initial q, ratio_pos q 1 0]

lemma error_pos (g r : ℕ) (hr : 0 < r) :
    |1 - proportion q g r - (q : ℝ)⁻¹| ≤ 4 * small q 1 := by
  obtain ⟨x,⟨hx,hx'⟩,b⟩ := beta_tail q r hr
  obtain ⟨y,⟨hy,hy'⟩,k⟩ := alternating q r g 0
  simp only [add_zero] at k
  rw [proportion_sum, k, term_zero, one_mul, b]
  have hyb : y ≤ 2 * small q 1 :=
    hy'.trans ((ratio_small q r 0).trans
      (mul_le_mul_of_nonneg_left (mono q (by omega)) (by norm_num)))
  have hxy := mul_nonneg hx hy
  have hxy' := mul_le_mul_of_nonneg_right (hx'.trans (half q 1)) hy
  have az : (q : ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (qp q).le, inv_le_one_of_one_le₀ (q1 q).le⟩
  have hu : 0 ≤ x+y-x*y := by linarith
  have hz := mul_nonneg hu az.1
  have hz' := mul_le_mul_of_nonneg_left az.2 hu
  rw [abs_le]
  constructor <;> linarith

end Bound

theorem asymptotic (g r : ℕ) (hg : 0 < g) :
    |1 - proportion q g r - (q : ℝ)⁻¹| ≤ 10 / (q : ℝ)^3 := by
  rw [div_eq_mul_inv, ← Bound.next]
  apply le_trans (b := 4 * Bound.small q 1)
  · cases r
    · cases g
      · omega
      · exact Bound.error_zero q _
    · exact Bound.error_pos q _ _ (by omega)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Bound.small_pos q _).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
