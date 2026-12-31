module

public import OAI.NumberTheory.Langlands.EN.GoodCost.CostHN
public import OAI.NumberTheory.Langlands.EN.CostMix
public import OAI.NumberTheory.Langlands.SunJ
import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.LinearCombination

/-!
# Costs with reference lists

The sum of losses satisfies a four-point bound
(`Wv:pressure:lip`). Each valid list yields a good cost and
an HN minimizer, with the weighted contraction estimate
(`Wv:pressure:HN`).
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open _root_.Filter Topology

variable {V X : Type} [MetricSpace X] [Zero X]
  {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]
  {wt : V → ℝ} (height : X → EReal) (R : ∀ p, SunMap X (Y p)) (S : RefSpec V)

section
variable
  (u v : ∀ i, Y (S.site i))

@[simp] lemma lossSum_zero (x : X) : lossSum R S (fun _ => 0) x = 0 := by simp [lossSum]

lemma augCost_zero : augCost height R S (fun _ => 0) = height := by
  funext; simp [augCost]

lemma augCost_change (x : X) :
    augCost height R S v x =
      augCost height R S u x + ↑(lossSum R S u x - lossSum R S v x) := by
  rw [augCost, augCost, sub_coe_eq_add, sub_coe_eq_add, add_coe_add]
  congr 2
  ring

variable [CAT0Cone X] [∀ p, CAT0 (Y p)] [∀ p, CompleteSpace (Y p)]

@[simp] lemma lossSum_at_zero : lossSum R S u 0 = 0 := by simp [lossSum]

lemma tendsto_lossSum {ι : Type*} {l : Filter ι}
    {z : ι → ∀ i, Y (S.site i)} {z₀ : ∀ i, Y (S.site i)} {x : ι → X} {x₀ : X}
    (hz : ∀ i, Tendsto (fun a => z a i) l (𝓝 (z₀ i))) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a => lossSum R S (z a) (x a)) l (𝓝 (lossSum R S z₀ x₀)) := by
  unfold lossSum
  apply tendsto_finsetSum
  intro i _
  apply tendsto_const_nhds.mul
  exact (R (S.site i)).tendsto_J_both hx (hz i)

lemma continuous_lossSum {ι : Type*} [TopologicalSpace ι]
    {z : ι → ∀ i, Y (S.site i)} {x : ι → X}
    (hz : ∀ i, Continuous (fun a => z a i)) (hx : Continuous x) :
    Continuous fun a => lossSum R S (z a) (x a) :=
  continuous_iff_continuousAt.mpr fun a =>
    tendsto_lossSum R S (fun i => (hz i).tendsto a) (hx.tendsto a)

lemma lossSum_dilate (x : X) {c : ℝ} (hc : 0 ≤ c) :
    lossSum R S u (dilate c x) = c * lossSum R S u x := by
  rw [lossSum, lossSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [SunMap.J_dilate _ _ _ hc, mul_left_comm]

lemma lossSum_cross (hs : S.Valid wt) (x y : X) :
    |lossSum R S u x - lossSum R S v x - (lossSum R S u y - lossSum R S v y)| ≤
      (∑ i, S.w i * dist (u i) (v i)) * dist x y := by
  simp only [lossSum, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hs.nonneg i), mul_assoc, mul_comm (dist (u i) _)]
  exact mul_le_mul_of_nonneg_left (SunMap.J_cross ..) (hs.nonneg i)

lemma abs_lossSum_sub (hs : S.Valid wt) (x : X) :
    |lossSum R S u x - lossSum R S v x| ≤
      (∑ i, S.w i * dist (u i) (v i)) * dist x 0 := by
  simpa using lossSum_cross R S u v hs x 0

lemma augCost_le (hs : S.Valid wt) (x : X) :
    augCost height R S v x ≤
      augCost height R S u x + ↑((∑ i, S.w i * dist (u i) (v i)) * dist x 0) := by
  rw [augCost_change _ _ _ u v]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    ((le_abs_self _).trans (abs_lossSum_sub R S u v hs x)))

end

namespace GoodHeight

variable [CAT0Cone X] [∀ p, CAT0 (Y p)] [∀ p, CompleteSpace (Y p)]
variable {height R S} (h : GoodHeight wt height R) (hs : S.Valid wt)
  (u v : ∀ i, Y (S.site i))
include h hs

lemma goodCost_aug : GoodCost (augCost height R S u) :=
  h.goodCost.sub_of_convex _ (continuous_lossSum R S (fun _ => continuous_const) continuous_id)
    (lossSum_at_zero R S u) (fun x _ hp => lossSum_dilate R S u x hp.le)
    (h.convex_augCost hs u)

omit hs in
lemma goodCost_base (s : Finset V) (z : ∀ v, Y (.loc v)) :
    GoodCost (baseCost wt height (fun v => R (.loc v)) s z) := by
  rw [← augCost_base wt height R]
  exact h.goodCost_aug (RefSpec.valid_base h.wt_nonneg s) _

variable [CompleteSpace X]

lemma isHN_aug : IsHN (augCost height R S u) (hn (augCost height R S u)) :=
  (h.goodCost_aug hs u).isHN

lemma dist_hn_aug :
    dist (hn (augCost height R S u)) (hn (augCost height R S v)) ≤
      ∑ i, S.w i * dist (u i) (v i) := by
  apply (h.isHN_aug hs u).dist_le (h.isHN_aug hs v) _ _ (augCost_change height R S u v)
  · intro x y
    exact (le_abs_self _).trans (lossSum_cross R S u v hs x y)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hs.nonneg i) dist_nonneg

omit hs [CAT0Cone X] [CompleteSpace X] [∀ p, CAT0 (Y p)] [∀ p, CompleteSpace (Y p)] in
lemma hn_height : hn height = 0 := (IsHN.zero h.nonneg h.zero).hn_eq

lemma norm_hn_aug : dist (hn (augCost height R S u)) 0 ≤ ∑ i, S.w i * dist (u i) 0 := by
  simpa only [augCost_zero, h.hn_height] using h.dist_hn_aug hs u (fun _ => 0)

lemma hn_aug_ne_top : height (hn (augCost height R S u)) ≠ ⊤ :=
  (augCost_ne_top ..).mp (h.isHN_aug hs u).ne_top

lemma height_hn_aug :
    height (hn (augCost height R S u)) =
      ↑(lossSum R S u (hn (augCost height R S u)) - dist (hn (augCost height R S u)) 0 ^ 2) := by
  set x := hn (augCost height R S u)
  obtain ⟨a,ha⟩ := h.goodCost.exists_real (h.hn_aug_ne_top hs u)
  have he : augCost height R S u x = _ := (h.isHN_aug hs u).value
  rw [augCost, ha, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at he
  rw [ha, EReal.coe_eq_coe_iff]
  linear_combination he

variable {ι : Type*} {l : Filter ι} {z : ι → ∀ i, Y (S.site i)} {z₀ : ∀ i, Y (S.site i)}

lemma tendsto_hn_aug (hz : ∀ i, Tendsto (fun a => z a i) l (𝓝 (z₀ i))) :
    Tendsto (fun a => hn (augCost height R S (z a))) l (𝓝 (hn (augCost height R S z₀))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun a => h.dist_hn_aug hs (z a) z₀)
  simpa using tendsto_finsetSum Finset.univ fun i _ =>
    ((hz i).dist (tendsto_const_nhds (x := z₀ i))).const_mul (S.w i)

lemma tendsto_height_hn_aug (hz : ∀ i, Tendsto (fun a => z a i) l (𝓝 (z₀ i))) :
    Tendsto (fun a => height (hn (augCost height R S (z a)))) l
      (𝓝 (height (hn (augCost height R S z₀)))) := by
  simp only [h.height_hn_aug hs]
  have hx := h.tendsto_hn_aug hs hz
  apply EReal.tendsto_coe.mpr
  exact (tendsto_lossSum R S hz hx).sub ((hx.dist tendsto_const_nhds).pow _)

lemma continuous_hn_aug [TopologicalSpace ι] (hz : ∀ i, Continuous (fun a => z a i)) :
    Continuous fun a => hn (augCost height R S (z a)) :=
  continuous_iff_continuousAt.mpr fun a => h.tendsto_hn_aug hs (fun i => (hz i).tendsto a)

omit hs in
lemma dist_hn_base (s : Finset V) (x y : ∀ v, Y (.loc v)) :
    dist (hn (baseCost wt height (fun v => R (.loc v)) s x))
        (hn (baseCost wt height (fun v => R (.loc v)) s y)) ≤
      ∑ v ∈ s, wt v * dist (x v) (y v) := by
  rw [← augCost_base wt height R, ← augCost_base wt height R]
  refine (h.dist_hn_aug (RefSpec.valid_base h.wt_nonneg s) _ _).trans_eq ?_
  simpa only [Finset.attach_eq_univ] using! s.sum_attach (fun v => wt v * dist (x v) (y v))

end GoodHeight
end OAI.NumberTheory.Langlands.EN
