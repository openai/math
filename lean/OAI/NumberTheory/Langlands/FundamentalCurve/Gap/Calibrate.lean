module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GapAPI
public import OAI.NumberTheory.Langlands.FlagSlice
public import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.CellReward
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SectorPay
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.GradePair
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Sector calibration and anomalous width bound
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
    {k : ℕ} {G : FlagChain (Sb (bipro X)) k}
    (hs : c.Sectors slope) (hg : c.Good G)

open Score

def pay (X : S → C) (q : S → ℝ) : ℝ :=
  ∑ s, q s ^ 2 * len C (X s)

omit [LengthComplete C] in
@[simp] theorem pay_neg (q : S → ℝ) : pay X (-q) = pay X q := by simp [pay]

def chip (X : S → C) (q : S → ℝ) : Score2 (Sb (bipro X)) :=
  ⟨charge X q, l2_charge X q⟩

private def μ (c : Chart (Sb (bipro X)) ι) (G : FlagChain (Sb (bipro X)) k)
    (t : Test ι) (i : Fin k) : ℝ := c.θ G i t

private theorem μ_add (t u : Test ι) :
    μ c G (t+u) = μ c G t + μ c G u :=
  funext fun _ => map_add ..

private theorem state_g (t : Test ι) :
    (c.state κ e G).g t t = G.normSq (μ c G t) := by
  change c.g G t t = _
  rw [Chart.g_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [μ,sq]; exact mul_comm ..


def residual (z : State (Test ι)) (t : Test ι) (x : ℝ) : ℝ :=
  z.r t + z.w t - x

include hs hg in
private theorem lower {t : Test ι} (ht : t ∈ tests ι)
    (q : S → ℝ) (hq : ∀ s, 0 < len C (X s) → slope s t = q s) :
    pay X q ≤ (c.state κ e G).w t ∧
      dist (gr G (chip X q)) (flat G (μ c G t)) ^ 2 ≤
        2 * residual (c.state κ e G) t (pay X q) := by
  obtain ⟨n,F,v,ha,here,hc,hr,hn⟩ := exists_pay hs q
  have he : F.reward (c.d t) v = pay X q := by
    rw [FlagChain.reward,hr,hn]
    have rd : ∑ s, q s * (slope s t * len C (X s)) = pay X q := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases ((len C).nonneg (X s)).eq_or_lt with e|e
      · rw [← e]; ring
      · rw [hq s e]; ring
    rw [rd,pay]; ring
  have hm (i : Fin k) : μ c G t i * (c.d t (G.hi i) - c.d t (G.lo i)) =
      μ c G t i ^ 2 * G.mass i := by
    simp only [μ,Chart.θ,LinearMap.smul_apply,smul_eq_mul, LinearMap.sub_apply,Chart.d]
    by_cases h : G.mass i = 0
    · simp [h]
    · field_simp
  rw [← he,residual,State.r,state_g,Chart.state_w _ _ _ _ ht]
  constructor
  · exact reward_le_grade _ _ (c.goodRaw ht) hc hg.reg ha (hg.finite t ht)
  · rw [show chip X q = F.point v from Score2.toScore_injective here.symm,
      Score2.dist_sq_eq_sum]
    apply (grade_bound _ _ (c.goodRaw ht) hc hg.reg ha (hg.finite t ht) _ hm).trans_eq
    unfold Chart.gW
    ring

include hs hg in
theorem calibration {t : Test ι} (ht : t ∈ tests ι) :
    (∑ s, slope s t ^ 2 * len C (X s)) ≤ (c.state κ e G).w t :=
  (lower hs hg ht (fun s => slope s t) (by intros; rfl)).1

def deficit (z : State (Test ι)) (t u : Test ι) (x : ℝ) : ℝ :=
  z.g (t+u) (t+u) + 2 * (z.r t + z.r u + z.w t + z.w u - 2 * x)

theorem nd_chip (a b : S → ℝ) :
    dist (chip X a) (chip X b) / √(len C (bipro X)) = chargeRms X (a-b) := by
  rw [← Sb.rk_top,Score2.dist_eq]
  change (charge X a).nd2 (charge X b) = _
  apply (sq_eq_sq₀ (nd2_nonneg ..) (chargeRms_nonneg ..)).mp
  rw [chargeRms_sq, nd2_sq (l2_charge ..) (l2_charge ..),
    charge_npair_charge,charge_npair_charge,charge_npair_charge,
    ← add_div, ← mul_div_assoc, ← sub_div]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [Pi.sub_apply]; ring

include hs hg

/-- Anomalous width estimate (all quantities normalized). -/
theorem width_bound (hx : 0 < len C (bipro X))
    {t u : Test ι} (ht : t ∈ tests ι) (hu : u ∈ tests ι)
    (q : S → ℝ)
    (htq : ∀ s, 0 < len C (X s) → slope s t = q s)
    (huq : ∀ s, 0 < len C (X s) → slope s u = -q s)
    (a b : Score2 (Sb (bipro X))) (h : G.Aligned b.toScore) (f : S → ℝ) :
    let v := deficit (c.state κ e G) t u (pay X q) / len C (bipro X)
    0 ≤ v ∧ b.width f - a.width f ≤
      a.nd2 b.toScore * (√(3 * v) + 2 * chargeRms X (f-q)) := by
  let B := deficit (c.state κ e G) t u (pay X q)
  have lt := (lower (κ:=κ) (e:=e) hs hg ht q htq).2
  have lu := (lower (κ:=κ) (e:=e) hs hg hu (-q) huq).2
  rw [pay_neg] at lu
  have hb : dist (gr G (chip X q)) (flat G (μ c G t)) ^ 2 +
      dist (gr G (chip X (-q))) (flat G (μ c G u)) ^ 2 +
      G.normSq (μ c G t + μ c G u) ≤ B := by
    apply (add_le_add (add_le_add lt lu) le_rfl).trans_eq
    rw [← μ_add]
    unfold B deficit residual
    rw [state_g]; ring
  have bn : 0 ≤ B := by
    rw [← dist_flat_zero] at hb
    exact le_trans (by positivity) hb
  refine ⟨div_nonneg bn hx.le, ?_⟩
  let normWidth (z : Score2 (Sb (bipro X))) :=
    pairing z (chip X f) + pairing z (chip X (-f))
  have nw z : z.toScore.width f = -(normWidth z / len C (bipro X)) := by
    unfold width npair normWidth
    rw [Sb.rk_top,Score2.pairing_eq,Score2.pairing_eq,add_div,neg_add,sub_eq_add_neg]
    rfl
  rw [nw,nw,neg_sub_neg, ← sub_div]
  apply (div_le_div_of_nonneg_right
    (grade_pair_pert G a b _ _ _ _ h _ _ hb) hx.le).trans_eq
  have fac (x y : ℝ) :
      x * y / len C (bipro X) =
        (x / √(len C (bipro X))) * (y / √(len C (bipro X))) := by
    rw [div_mul_div_comm,Real.mul_self_sqrt hx.le]
  rw [fac,add_div,add_div,nd_chip,nd_chip,neg_sub_neg, ← neg_sub f q,chargeRms_neg,
    add_assoc, ← two_mul, ← Real.sqrt_div (by positivity),mul_div_assoc,
    nd2,Sb.rk_top]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
