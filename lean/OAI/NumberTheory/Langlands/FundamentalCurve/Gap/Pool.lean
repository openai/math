module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Quantize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Match.Efficient
public import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Pooled width lower bound
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators


variable {Ω : Type*} [Fintype Ω]

theorem cs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : Ω → ℝ} (hf : (𝔼 x, f x ^ 2) ≤ a^2) (hg : (𝔼 x, g x ^ 2) ≤ b^2) :
    (𝔼 x, f x * g x) ≤ a*b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (Finset.expect_mul_sq_le_sq_mul_sq _ f g).trans
    (mul_le_mul hf hg (Finset.expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem cs' [Nonempty Ω] {a : ℝ} (ha : 0 ≤ a) {f : Ω → ℝ}
    (hf : (𝔼 x, f x ^ 2) ≤ a^2) :
    (𝔼 x, f x) ≤ a := by
  simpa using cs ha zero_le_one hf (g:=fun _ => 1) (by simp)

variable {I S : Type*} [Fintype I] [DecidableEq I] {n : ℕ} [Fintype S]
  {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} {F : Score (Sb (bipro X))}
  {K : ℝ} {M : Match I S} (he : M.Efficient F n K)


open Score MeasureTheory

theorem rms_est (hx : 0 < len C (bipro X)) {v : Ω → S → ℝ} {b : ℝ}
    (h : ∀ s, (𝔼 x, v x s ^ 2) ≤ b) :
    (𝔼 x, chargeRms X (v x) ^ 2) ≤ b := by
  simp_rw [chargeRms_sq, ← Finset.expect_div, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [div_le_iff₀ hx, mul_comm b, Length.apply_bipro, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) ((len C).nonneg _)

theorem width_avg (hl : F.L2) (v : Ω → S → ℝ) :
    F.width (fun s => 𝔼 x, v x s) ≤ 𝔼 x, F.width (v x) := by
  obtain ⟨o,p,e⟩ := exists_width_eq (X:=X) (fun s => 𝔼 x, v x s)
  rw [e F hl]
  simp_rw [Finset.expect_mul, ← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun _ _ => le_width hl ..

include he


theorem Match.Efficient.l2 : F.L2 := Bounded.l2 ⟨_,_,he.range⟩

variable (hx : 0 < len C (bipro X)) {Q : Quant} {ν : ℝ} (hv : Q.Valid ν)
    {q : Fin n → ℝ} (hu : q ⬝ᵥ q = 1)

include hx

theorem Match.Efficient.nd_le : F.nd2 0 ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [nd2_zero_sq, npair, pair_self_eq_integral, Sb.rk_top, one_pow, div_le_one hx]
  calc
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂F.law := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const _) ?_
      filter_upwards [ae_mem_iff.mpr he.range] with x hx
      change x ^ 2 ≤ 1
      nlinarith [hx.1,hx.2]
    _ = _ := by simp

include hv hu

theorem approx_rms_sq :
    (𝔼 ω, chargeRms X (M.approx Q ω q - M.charge ω q) ^ 2) ≤ ν ^ 2 :=
  rms_est hx (fun s => M.approx_sq he.active hu hv s)

def pooled (M : Match I S) (Q : Quant) (q : Fin n → ℝ) (ω : Sample I n) : S → ℝ :=
  √n • (fun s => 𝔼 σ : SignedPerm n, M.approx Q (σ.move ω) q s)

theorem pooled_rms_sq :
    (𝔼 ω, chargeRms X (pooled M Q q ω - M.dot ω) ^ 2) ≤ ν ^ 2 := by
  apply rms_est hx
  intro s
  have hn := he.pos
  have eq ω : (pooled M Q q ω - M.dot ω) s =
      √n * ((𝔼 σ : SignedPerm n, M.approx Q (σ.move ω) q s) - M.dot ω s / √n) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
    rfl
  simp_rw [eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_expect]
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact M.approx_pool_sq he.active hn hu hv s

/-- Lower bound for some widths on charges, via pooling. -/
theorem pooled_width (Y : Sample I n → Score (Sb (bipro X)))
    (hl : ∀ ω, (Y ω).L2)
    (hi : ∀ (σ : SignedPerm n) ω, Y (σ.move ω) = Y ω)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hν : 0 ≤ ν) (hd : (𝔼 ω, (Y ω).nd2 F ^ 2) ≤ ξ ^ 2) :
    1 / K ≤ (𝔼 ω, √n * (Y ω).width (M.approx Q ω q)) + 2 * (ν * ξ + ν + ξ) := by
  let v := pooled M Q q
  let a ω := (Y ω).nd2 F
  let b (ω : Sample I n) := chargeRms X (M.dot ω)
  let c ω := chargeRms X (v ω - M.dot ω)
  have ha ω : (Y ω).nd2 0 ≤ a ω + 1 :=
    (nd2_triangle (hl _) he.l2 (bounded_constant 0).l2).trans
      (add_le_add le_rfl (he.nd_le hx))
  have hb : (𝔼 ω, b ω ^ 2) ≤ 1 ^ 2 :=
    rms_est hx (fun s => by simp [M.dot_sq he.active he.pos])
  have hc : (𝔼 ω, c ω ^ 2) ≤ ν ^ 2 := pooled_rms_sq he hx hv hu
  have vw : (𝔼 ω, (Y ω).width (v ω)) ≤ 𝔼 ω, √n * (Y ω).width (M.approx Q ω q) :=
    calc
      _ ≤ 𝔼 ω, 𝔼 σ : SignedPerm n, √n * (Y (σ.move ω)).width (M.approx Q (σ.move ω) q) := by
        refine Finset.expect_le_expect fun ω _ => ?_
        simp_rw [hi, ← Finset.mul_expect, v, pooled, width_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (width_avg (hl _) _) (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [Finset.expect_comm]
        refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
        apply le_of_eq
        exact Fintype.expect_equiv σ.move _ _ fun _ => rfl
  apply he.test.trans
  calc
    _ ≤ 𝔼 ω, ((Y ω).width (v ω) + 2 * (c ω * a ω + c ω + b ω * a ω)) := by
      refine Finset.expect_le_expect fun ω _ => ?_
      have p : - (2 * b ω * a ω) ≤ _ :=
        (abs_le.mp (abs_width_sub_le (hl ω) he.l2 (M.dot ω))).1
      have r : - (2 * c ω * (a ω + 1)) ≤ (Y ω).width (v ω) - (Y ω).width (M.dot ω) :=
        (abs_le.mp ((width_abs_sub_le (hl ω) _ _).trans
          ((width_le (hl ω) _).trans (mul_le_mul_of_nonneg_left (ha ω)
            (mul_nonneg (by norm_num) (chargeRms_nonneg ..)))))).1
      linarith only [p,r]
    _ ≤ _ := by
      simp only [Finset.expect_add_distrib, ← Finset.mul_expect]
      rw [← Finset.mul_expect] at vw
      gcongr
      · exact cs hν hξ hc hd
      · exact cs' hν hc
      · simpa using cs zero_le_one hξ hb hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
