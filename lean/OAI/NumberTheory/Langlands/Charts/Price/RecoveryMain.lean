module

public import OAI.NumberTheory.Langlands.SeamRecovery
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.Charts.Bridge
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.DyadicKMClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.Rel

/-!
# Recovery (target theorem)

Paired index formulation. Also spelling out uniform estimates,
order criterion, and generation of the system for clarity.
-/

namespace OAI.NumberTheory.Langlands.Charts.Price

attribute [local instance]
  Volume.quad LMS.dichotomyAPI LMS.dyadicKMAPI LMS.completionTheory LMS.relTheory

open Filter

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} (P : H.Price)

/-- P1 realization:Q:recover. -/
public theorem recover (p : P.Good) : ∃ r : P.Recovery, r.S.Generates (fun x => ∃ a, r.map a = x) := by
  have := bridge.{u} LMS.convolutionAPI
  obtain ⟨L⟩ := Volume.exists_output p.tails
  obtain ⟨R⟩ := Volume.exists_output p.op.tails
  exact ⟨p.recover L R, L.generates⟩

variable {P}

/-- Identity witness (lower side from `x` to `y`, upper from `y` to `x`) implies order. -/
public theorem Recovery.order_witness (r : P.Recovery) (p : P.Good)
    {A} {x y : H A} (h : P.Left x (aid _) y ∨ P.Right x (aid _) y) : r.map x ≤ r.map y := by
  apply r.order
  intro J hJ
  rw [Q, div_le_one A.dim_pos]
  rcases h with l | h
  · simpa [p.partner y hJ] using P.okLeft.mono .rfl .rfl l (aid _) y hJ
  · simpa [p.partner x hJ] using P.okRight.mono .rfl .rfl h (aid _) x hJ

public theorem Recovery.uniform (r : P.Recovery) (p : P.Good)
    {A} (x y : H A) (M : ℝ)
    (hx : P.Q x (H.origin A) (1/2) ≤ M ∧ P.Q (H.origin A) x (1/2) ≤ M)
    (hy : P.Q y (H.origin A) (1/2) ≤ M ∧ P.Q (H.origin A) y (1/2) ≤ M) :
    |rk (r.map x)| ≤ M ∧ dist (r.map x) (r.map y) ^ 2 ≤ 200 * (1 + 2*M) ∧
      ∀ J : ℝ, 2 ≤ J →
        |P.Q x y J - 1 - (rk (r.map x) - rk (r.map y))/J| ≤ 100 * (1 + 2*M) / J^2 := by
  have hi : (0:ℝ) < 1/2 := by norm_num
  have low (x y : H A) {J} (hJ : 0 < J) := (Real.add_one_le_exp _).trans (r.lower x y hJ)
  refine ⟨?_, ?_⟩
  · have h₁ := (low x _ hi).trans hx.1
    have h₂ := (low _ x hi).trans hx.2
    rw [r.map_origin, LMS.rk_zero] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith
  have u (x y : H A) (a : P.Q x (H.origin A) (1/2) ≤ M) (b : P.Q (H.origin A) y (1/2) ≤ M) :
      P.Q x y 1 ≤ M := by
    have := p.sew_lin .rfl .rfl x (aid _) (aid _) y hi hi
    rw [Q, div_le_iff₀ A.dim_pos] at a b ⊢
    norm_num at this
    linarith
  have up (J) (hJ : 2 ≤ J) := (r.upper x y hJ).trans (show _ ≤ 100 * (1 + 2*M) by
    linarith [u x y hx.1 hy.2, u y x hy.1 hx.2])
  constructor
  · have := le_of_tendsto (r.expansion x y) ((eventually_ge_atTop _).mono up)
    linarith
  · intro J hJ
    have hj : 0 < J := zero_lt_two.trans_le hJ
    rw [abs_of_nonneg (by linarith [low x y hj]), le_div_iff₀' (by positivity)]
    exact up J hJ

/-- Any partnering, even for two different chart indices, identifies the points. -/
public theorem Recovery.map_eq_of_partner (r : P.Recovery)
    {A} (x y : H A) (h : ∀ J : ℝ, 0 < J → P.Q x y J = 1) : r.map x = r.map y := by
  have t := (r.expansion x y).div_atTop tendsto_id
  have e := tendsto_nhds_unique t ((tendsto_const_nhds (x := -(rk (r.map x) - rk (r.map y)))).congr'
    (by
      filter_upwards [eventually_gt_atTop 0] with J hJ
      simp only [id_eq, h J hJ]
      field_simp
      ring))
  rw [eq_comm, neg_eq_zero, sub_eq_zero] at e
  exact eq_of_le_of_rk_ge (r.order x y fun J hJ => (h J hJ).le) e.ge

end OAI.NumberTheory.Langlands.Charts.Price
