module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GapAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Calibrate
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Nearby
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Quantize

/-!
# Forcing a grade anomaly
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

open Entangle
open scoped Matrix.Norms.Elementwise ENNReal

variable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C} {ι : Type} [Fintype ι]
    {c : Chart (Sb (bipro X)) ι} {slope : S → Test ι →ₗ[ℝ] ℝ}
    {κ : Fin 2 → ℝ} {e : Form (Test ι)}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {K : ℝ}
    {F : Score (Sb (bipro X))} {M : Match I S}

open Score

/-- Witness grade and output of a perturbed prox. -/
structure Witness (F : Score (Sb (bipro X))) (b : Score2 (Sb (bipro X)))
    {k : ℕ} (G : FlagChain (Sb (bipro X)) k) (n : ℕ) : Prop where
  slices : Set.range b.ge ⊆ Set.range G.cut
  finds : ∀ Y : Score2 (Sb (bipro X)), ∃ a : Score2 (Sb (bipro X)),
    a.nd2 b.toScore ≤ Y.nd2 F + 1/√n ∧ ∀ f, a.width f ≤ Y.width f

variable (hs : c.Sectors slope) (hx : 0 < len C (bipro X))
    (he : M.Efficient F n K)

include he

private theorem expect_pay (q : Fin n → ℝ) (hu : q ⬝ᵥ q = 1) :
    (𝔼 ω, pay X (M.charge ω q)) = len C (bipro X) := by
  simp_rw [pay, Finset.expect_sum_comm, ← Finset.expect_mul, sq,
    M.cov_charge he.active, hu]
  simp [Length.apply_bipro]


include hs hx

private theorem upper (Q : Quant) (q : Fin n → ℝ) (ω : Sample I n)
    {k l : ℕ} {G : FlagChain (Sb (bipro X)) k} {H : FlagChain (Sb (bipro X)) l}
    {b} (w : Witness F b G n)
    (hg : c.Good H) (hr : Set.range G.cut ⊆ Set.range H.cut)
    {t u : Test ι} (ht : t ∈ tests ι) (hu : u ∈ tests ι)
    (htq : ∀ s, 0 < len C (X s) → slope s t = M.charge ω q s)
    (huq : ∀ s, 0 < len C (X s) → slope s u = -M.charge ω q s) :
    let v := deficit (c.state κ e H) t u (pay X (M.charge ω q)) / len C (bipro X)
    0 ≤ v ∧ √n * b.width (M.approx Q ω q) ≤
      (16 * Q.d * K + 1) * (√(3*v) + 2 * chargeRms X (M.approx Q ω q - M.charge ω q)) := by
  have hn := he.pos
  obtain ⟨Y,hY,hd,hw⟩ := he.nearby Q ω q
  obtain ⟨a,ha,hw'⟩ := w.finds ⟨Y,hY⟩
  have cost : √n * a.nd2 b.toScore ≤ 16 * Q.d * K + 1 := by
    apply (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    rw [nd2_comm]
    exact add_le_add hd le_rfl
  have align : H.Aligned b.toScore := by
    intro i t
    obtain ⟨j,hj⟩ := hr (w.slices (Set.mem_range_self t))
    rw [← hj]
    exact (le_total i j).imp (fun h => H.mono h) (fun h => H.mono h)
  obtain ⟨hv,wb⟩ := width_bound (κ:=κ) (e:=e) hs hg hx ht hu _ htq huq a b align
    (M.approx Q ω q)
  refine ⟨hv, ?_⟩
  have np := (hw' (M.approx Q ω q)).trans_eq hw
  have le : b.width (M.approx Q ω q) ≤ b.width (M.approx Q ω q) - a.width (M.approx Q ω q) := by
    linarith only [np]
  apply (mul_le_mul_of_nonneg_left (le.trans wb)
    (Real.sqrt_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (chargeRms_nonneg ..)))

private theorem achieve {Q : Quant} {ν : ℝ} (hK : 1 ≤ K)
    (hn : 0 < ν) (hv : Q.Valid ν)
    (hsml : (16 * Q.d * K + 1) * (ν + 2*ν) + 2 * (ν*ν + ν + ν) < 1/K)
    {m : Sample I n → ℕ} {G : ∀ ω, FlagChain (Sb (bipro X)) (m ω)}
    (b : Sample I n → Score2 (Sb (bipro X)))
    (hi : ∀ (σ : SignedPerm n) ω, b (σ.move ω) = b ω)
    (hd : (𝔼 ω, (b ω).nd2 F ^ 2) ≤ ν ^ 2)
    (w : ∀ ω, Witness F (b ω) (G ω) n) :
    Anomaly M c slope κ e G (ν ^ 2 / 3) := by
  intro m' H hg hr q hu P N hp hn' hpq hnq
  let v ω := deficit (c.state κ e (H ω)) (P ω) (N ω)
    (pay X (M.charge ω q)) / len C (bipro X)
  have ub ω := upper (κ:=κ) (e:=e) hs hx he Q q ω (w ω) (hg ω) (hr ω)
    (hp ω) (hn' ω) (hpq ω) (hnq ω)
  have lb := pooled_width he hx hv hu (fun ω => (b ω).toScore)
    (fun ω => (b ω).l2) (fun σ ω => congrArg Score2.toScore (hi σ ω))
    hn.le hn.le hd
  suffices h : ν ^ 2 / 3 ≤ 𝔼 ω, v ω by
    unfold v at h
    rw [← Finset.expect_div, le_div_iff₀ hx] at h
    apply h.trans_eq
    simp only [deficit, Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      expect_pay he q hu, Fintype.expect_const]
  by_contra! hs
  have sq : (𝔼 ω, √(3*v ω)) ≤ ν := by
    apply cs' hn.le
    have nv ω : 0 ≤ 3*v ω := mul_nonneg (by norm_num) (ub ω).1
    simp_rw [Real.sq_sqrt (nv _), ← Finset.mul_expect]
    linarith only [hs]
  apply hsml.not_ge
  apply lb.trans (add_le_add _ le_rfl)
  apply (Finset.expect_le_expect fun ω _ => (ub ω).2).trans
  rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (add_le_add sq (mul_le_mul_of_nonneg_left
    (cs' hn.le (approx_rms_sq he hx hv hu)) (by norm_num))) (by
      have : 0 ≤ K := by linarith
      positivity)

omit hs hx he

def Small (K ν : ℝ) : Prop :=
  ∃ Q : Quant, Q.Valid ν ∧
    (16 * Q.d * K + 1) * (ν + 2*ν) + 2 * (ν*ν + ν + ν) < 1/K

theorem exists_small (hK : 1 ≤ K) : ∃ ν > 0, Small K ν := by
  have : 0 < K := by linarith
  obtain ⟨Q,ν,hn,hv,h⟩ := Quant.exists_valid (min 1 (1 / K / (48*K))) (by positivity)
  rw [lt_min_iff, lt_div_iff₀ (by positivity : 0 < 48*K)] at h
  have nu : ν < 1 := by nlinarith [h.1, Nat.cast_nonneg (α:=ℝ) Q.d]
  exact ⟨ν,hn,Q,hv,by nlinarith [h.2]⟩

include hs hx he

theorem anomaly {ν : ℝ} (hK : 1 ≤ K)
    (hn : 0 < ν) (hsml : Small K ν)
    {m : Sample I n → ℕ} {G : ∀ ω, FlagChain (Sb (bipro X)) (m ω)}
    (b : Sample I n → Score2 (Sb (bipro X)))
    (hi : ∀ (σ : SignedPerm n) ω, b (σ.move ω) = b ω)
    (hd : (𝔼 ω, (b ω).nd2 F ^ 2) ≤ ν ^ 2)
    (w : ∀ ω, Witness F (b ω) (G ω) n) :
    Anomaly M c slope κ e G (ν ^ 2 / 3) := by
  obtain ⟨Q,hv,hsml⟩ := hsml
  exact achieve hs hx he hK hn hv hsml b hi hd w

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
