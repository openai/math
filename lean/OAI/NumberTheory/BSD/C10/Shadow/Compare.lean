module

public import OAI.NumberTheory.BSD.C10.Shadow.Approx
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR Set Filter
open scoped Topology

variable {L : Type*} [RankLat L] {H V : ℝ → Penalty L → ℝ}
    {P Q a b C : L} {s : ℝ} {S T : Set L}

/-- `S` are the visible cuts, `T` are templates. -/
theorem ReadsDistance.compare
    (hh : ReadsDistance H a b s P)
    (hv : ReadsDistance V a b s Q)
    (ha : a ∈ closure T) (hb : b ∈ closure T)
    (hclamp : ∀ X ∈ S, (X ⊔ a) ⊓ b ∈ S)
    (hsh : ∀ x ∈ T, ∀ y ∈ T, ∀ t l R : ℝ, 0 < l → l < t → 0 < R →
      let p := Penalty.one R x + Penalty.one R y
      ∀ d, (∀ X ∈ S, d ≤ sh H len t l p X) →
        d ≤ sh H len t l p C + sh V len t l p C)
    {ε : ℝ} (he : 0 < ε) :
    ∃ X ∈ S, a ≤ X ∧ X ≤ b ∧ dist P X ≤ dist P C + dist Q C + ε := by
  -- Choose successively small l, large R, near templates.
  have he' : 0 < ε/4 := by positivity
  obtain ⟨l, ⟨hlh, hlv⟩, hl⟩ :=
    (((hh.approx he').and (hv.approx he')).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 0 < l at hl
  obtain ⟨R, ⟨hrh, hrv⟩, hRt, hR⟩ :=
    ((hlh.and hlv).and ((eventually_gt_atTop (l+s)).and (eventually_gt_atTop 0))).exists
  obtain ⟨⟨x,y⟩, ⟨h1,h2⟩, hx, hy⟩ :=
    mem_closure_iff_nhds.mp (show (a,b) ∈ closure (T ×ˢ T) by rw [closure_prod_eq]; exact ⟨ha,hb⟩)
      _ (hrh.and hrv)
  let p := Penalty.one R x + Penalty.one R y
  let t := -s + R
  let d := sh H len t l p C + sh V len t l p C + ε/4*l
  -- Obtain a visible cut with horizontal shadow below d.
  have : ¬ ∀ X ∈ S, d ≤ sh H len t l p X := by
    intro h
    have hd := hsh x hx y hy t l R hl (by unfold t; linarith only [hRt]) hR d h
    exact hd.not_gt (lt_add_of_pos_right _ (mul_pos he' hl))
  push Not at this
  obtain ⟨X,hX,hXd⟩ := this
  have hdist : dist P X ≤ dist P C + dist Q C + ε := by
    have hX' := (abs_sub_le_iff.mp (h1 X)).2
    have hh' := (abs_sub_le_iff.mp (h1 C)).1
    have hv' := (abs_sub_le_iff.mp (h2 C)).1
    unfold d p t at hXd
    apply (mul_le_mul_iff_right₀ hl).mp
    linear_combination hX' + hh' + hv' + hXd.le
  refine ⟨_, hclamp X hX, le_inf le_sup_right (hh.lo.trans hh.hi), inf_le_right,
    le_trans ?_ hdist⟩
  calc
    dist P ((X ⊔ a) ⊓ b) = dist ((P ⊔ a) ⊓ b) ((X ⊔ a) ⊓ b) := by
      rw [sup_eq_left.mpr hh.lo, inf_eq_left.mpr hh.hi]
    _ ≤ dist P X := (dist_inf_right_le ..).trans (dist_sup_right_le ..)

end OAI.NumberTheory.BSD.C10
