module
public import OAI.NumberTheory.BSD.C04.G.Planner.Policy
public import OAI.NumberTheory.BSD.C04.G.Planner.Realize

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}

open PlanAux

variable (r) in
/-- Geometry for scheduling and cost. -/
structure Regions : Prop where
  mass (i c) : 0 ≤ r.mass i c
  cell (i : Fin b.D) : Nonempty (r.Cell i)
  zone (j i) : Eligible (r.zone j i)
  zone_initial (j i) : r.zone j i ⊆ r.initial j i
  initial (j i) : Stem (r.initial j i)
  initial_core (j bin i) : Stem (r.initial j i ∪ r.core j bin i)
  disjoint (j bin i) : Disjoint (r.initial j i) (r.core j bin i)
  subset (j bin i) : r.initial j i ∪ r.core j bin i ⊆ r.full j i
  full (j i) : Eligible (r.full j i)
  nest (j j' : r.J) i : j i < j' i → r.full j i ⊆ r.zone j' i
  weigh_core (j bin i) : r.weigh i (r.core j bin i) ≤ r.v j i
  weigh_initial (j i) : r.weigh i (r.initial j i) ≤ 2 * r.eps * r.v j i
  weigh_full (j i) : r.weigh i (r.full j i) ≤ 2 * r.v j i
  raw (j m) : r.raw j m ∈ Set.Icc (0:ℝ) 1
  anti (j i m) : Antitone (fun c ↦ r.raw j (update m i c))
  score (j bin g m) : m ∈ r.hub j bin → r.score j bin g m = r.raw j m
  total (j bin) : r.mean j - 2*b.D*r.eps*r.vprod j ≤ ∑ m ∈ r.hub j bin, r.raw j m * r.vol m


namespace Credit

variable [r.Room] (w : r.Credit) (j : r.J) (bin : Fin r.n) (i : Fin b.D)

/-- Cost (above full billing) on the central cells through a depth. -/
def account (t : ℕ) : ℝ :=
  ∑ m ∈ r.hub j bin, r.raw j m * r.vol m * (w.avgRate j bin m t - 1)

/-- Charge for a single-axis increase. -/
def charge : ℝ :=
  max ((w.account j bin (i.val+1) - w.account j bin i.val) / r.vprod j) 0

lemma charge_nonneg : 0 ≤ w.charge j bin i := le_max_right ..

variable (geom : r.Regions)

include geom

lemma policy_fits (m) :
    (w.policy j i bin m).seq.Fits (r.zone j i) := by
  rw [policy_seq]
  exact Market.opt_fits _ (geom.zone ..)

lemma policy_good (m) : (w.policy j i bin m).Good where
  fits := by
    rw [policy_start]
    exact (w.policy_fits j bin i geom m).mono (geom.zone_initial ..)
  stem := by rw [policy_start]; exact geom.initial _ _
  stem_union := by rw [policy_start, policy_center]; exact geom.initial_core _ _ _
  disjoint := by rw [policy_start, policy_center]; exact geom.disjoint ..

omit geom

/-- Local allowance. -/
private def allowance (m : r.Cells) : ℝ :=
  2*r.eps + 2 * (w.board j i bin m).loss (r.zone j i) (r.full j i)

include geom

private lemma loss_nonneg (m) :
    0 ≤ (w.board j i bin m).loss (r.zone j i) (r.full j i) :=
  Market.loss_nonneg _ (geom.zone ..)
    ((geom.zone_initial j i).trans (subset_union_left.trans (geom.subset j bin i)))

private lemma allowance_nonneg (m) : 0 ≤ w.allowance j bin i m := by
  unfold allowance
  have := w.loss_nonneg j bin i geom m
  have := r.eps_pos
  positivity

variable (hw : w.Symmetric)
include hw

private lemma allowance_avg (m : r.Cells) (hm : ∀ a < i, m a ∈ r.core j bin a) :
    (𝔼 z, w.allowance (update j i z) bin i m) ≤ 20 / (r.k:ℝ) := by
  have hM (z) : w.board (update j i z) i bin m = w.board j i bin m :=
    w.board_congr i bin (fun _ ha ↦ update_of_ne ha.ne _ _) (fun _ _ ↦ rfl)
  have hf := w.board_fair j i bin m (fun a ↦ w.policy_good j bin a geom) hw hm
  simp only [allowance, hM]
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have h := hf.avg_loss_le
    (fun z ↦ r.zone (update j i z) i) (fun z ↦ r.full (update j i z) i)
    (fun _ ↦ geom.zone ..) (fun _ ↦ geom.full ..)
    (fun _ _ hz ↦ geom.nest _ _ _ (by simpa))
  money only [h]

end Credit

namespace Credit

variable (j : r.J) (bin : Fin r.n) (i : Fin b.D) (geom : r.Regions)

/-- Weights to sum over fibers. -/
private def weight (m : r.Cells) : ℝ :=
  ∏ a ∈ univ.erase i, (r.mass a (m a) / r.v j a)

private lemma split_vol (m : r.Cells) (c) :
    r.vol (update m i c) / r.vprod j = weight j i m * (r.mass i c / r.v j i) := by
  unfold vol vprod
  rw [← prod_div_distrib]
  exact PlanAux.prod_update i c (fun a x ↦ r.mass a x / r.v j a) m

private lemma weight_update (m : r.Cells) (z) :
    weight (update j i z) i m = weight j i m := by
  refine prod_congr rfl fun a ha ↦ ?_
  rw [v_congr_axis r (update_of_ne (mem_erase.mp ha).1 _ _)]

private lemma base_update (c : r.Cell i) (z) :
    piBase (r.core (update j i z) bin) i c = piBase (r.core j bin) i c :=
  piBase_congr fun _ ha ↦ core_congr r bin (update_of_ne ha _ _)

include geom

private lemma weight_nonneg (m : r.Cells) : 0 ≤ weight j i m :=
  prod_nonneg fun _ _ ↦ div_nonneg (geom.mass ..) (r.v_pos ..).le

private lemma weight_sum (c : r.Cell i) :
    ∑ m ∈ piBase (r.core j bin) i c, weight j i m ≤ 1 := by
  unfold weight
  rw [sum_piBase_prod _ _ _ (fun a x ↦ r.mass a x / r.v j a)]
  simp only [← sum_div]
  exact prod_le_one₀
    (fun _ _ ↦ div_nonneg (r.weigh_nonneg ..) (r.v_pos ..).le)
    (fun _ _ ↦ (div_le_one (r.v_pos ..)).mpr (geom.weigh_core ..))

end Credit

namespace Credit

variable [r.Room] (w : r.Credit) (j : r.J) (bin : Fin r.n) (i : Fin b.D)

private def jump (m : r.Cells) : ℝ :=
  w.avgRate j bin m (i.val + 1) - w.avgRate j bin m i.val

variable (geom : r.Regions) (hw : w.Symmetric)
include geom hw

private lemma fiber_allowance (m : r.Cells) (hm : ∀ a < i, m a ∈ r.core j bin a) :
    ∑ c ∈ r.core j bin i, r.raw j (update m i c) *
      (r.mass i c * w.jump j bin i (update m i c)) ≤
      w.allowance j bin i m * r.v j i := by
  refine (w.rate_incr_local j i bin m
    (fun a ↦ w.policy_good j bin a geom) hw
    (geom.zone ..) (geom.zone_initial _ _) (geom.subset _ _ _) hm _
    (fun _ ↦ geom.raw ..) (geom.anti ..)).trans ?_
  refine (add_le_add (geom.weigh_initial ..)
    (mul_le_mul_of_nonneg_right (geom.weigh_full ..) (w.loss_nonneg j bin i geom m))).trans ?_
  unfold allowance
  exact le_of_eq (by ring)

private lemma charge_le (c : r.Cell i) :
    w.charge j bin i ≤
    ∑ m ∈ piBase (r.core j bin) i c, weight j i m * w.allowance j bin i m := by
  refine max_le ?_ (sum_nonneg fun m _ ↦
    mul_nonneg (weight_nonneg j i geom m) (w.allowance_nonneg j bin i geom m))
  calc
    _ = ∑ m ∈ r.hub j bin, r.vol m / r.vprod j * (r.raw j m * w.jump j bin i m) := by
      unfold account jump
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
      rw [hub, sum_pi_fiber _ i c]
      apply sum_le_sum
      intro m hm
      calc
        _ = weight j i m * ((∑ d ∈ r.core j bin i, r.raw j (update m i d) *
            (r.mass i d * w.jump j bin i (update m i d))) / r.v j i) := by
          rw [sum_div, mul_sum]
          exact sum_congr rfl fun d _ ↦ by rw [split_vol]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (r.v_pos ..)).mpr
          (w.fiber_allowance j bin i geom hw m (fun a ha ↦
            (mem_piBase.mp hm).2 a ha.ne))) (weight_nonneg j i geom m)

lemma charge_avg : (𝔼 j, w.charge j bin i) ≤ 20 / (r.k:ℝ) := by
  obtain ⟨c⟩ := geom.cell i
  rw [expect_update (fun j ↦ w.charge j bin i) i]
  refine expect_le univ_nonempty fun j _ ↦ ?_
  refine (expect_le_expect fun z _ ↦ w.charge_le (update j i z) bin i geom hw c).trans ?_

  simp only [base_update, weight_update, expect_sum_comm, ← mul_expect]
  calc
    _ ≤ ∑ m ∈ piBase (r.core j bin) i c, weight j i m * (20 / (r.k:ℝ)) :=
      sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
        (w.allowance_avg j bin i geom hw m (fun a ha ↦ (mem_piBase.mp hm).2 a ha.ne))
        (weight_nonneg j i geom m)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (weight_sum j bin i geom c)

/-! ### Full cost -/

omit geom hw

/-- Debt measured relative to vprod. -/
def debt : ℝ :=
  2*b.D*r.eps + ∑ i, w.charge j bin i

lemma debt_nonneg : 0 ≤ w.debt j bin :=
  add_nonneg (by money) (sum_nonneg fun _ _ ↦ w.charge_nonneg ..)

include geom

lemma account_zero :
    w.account j bin 0 ≤
    r.mean j * (w.root - 1) + 2*b.D*r.eps*r.vprod j := by
  simp only [account, avgRate_zero, ← sum_mul]
  calc
    _ ≤ (r.mean j - 2*b.D*r.eps*r.vprod j) * (w.root - 1) :=
      mul_le_mul_of_nonpos_right (geom.total ..) (sub_nonpos.mpr w.root_mem.2)
    _ ≤ _ := by
      have h : 0 ≤ 2*b.D*r.eps*r.vprod j * w.root :=
        mul_nonneg (by money) w.root_mem.1
      linarith only [h]

lemma account_last :
    w.account j bin b.D ≤
    r.mean j * (w.root - 1) + w.debt j bin * r.vprod j := by
  have hd :
      w.account j bin b.D - w.account j bin 0 ≤
      (∑ i, w.charge j bin i) * r.vprod j := by
    have h := sum_fin_succ_diff (fun i : Fin (b.D+1) ↦ w.account j bin i.val)
    simp only [Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.val_castSucc] at h
    rw [← h, sum_mul]
    exact sum_le_sum fun _ _ ↦ (div_le_iff₀ (r.vprod_pos ..)).mp (le_max_left ..)
  unfold debt
  linarith only [hd, w.account_zero j bin geom]

omit geom

/-- Allowed error at each scale vector. -/
def planErr : ℝ :=
  (r.k:ℝ)^(-0.2:ℝ) + (r.k:ℝ)^(0.01:ℝ) * 𝔼 bin, w.debt j bin

include geom hw

lemma debt_avg : (𝔼 j, w.debt j bin) ≤ (r.k:ℝ)^(-0.9:ℝ) := by
  unfold debt
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  refine (add_le_add le_rfl (sum_le_sum fun i _ ↦ w.charge_avg bin i geom hw)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  money

lemma planErr_avg : (𝔼 j, w.planErr j) ≤ (r.k:ℝ)^(-0.1:ℝ) := by
  unfold planErr
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_comm]
  have h : (𝔼 bin, 𝔼 j, w.debt j bin) ≤ (r.k:ℝ)^(-0.9:ℝ) :=
    expect_le univ_nonempty fun bin _ ↦ w.debt_avg bin geom hw
  money

omit hw

lemma budget (mom : r.Moments j) :
    Course.Budget j (w.policy j) w (r.hub j) (w.planErr j) := by
  have hd : 0 ≤ 𝔼 bin, w.debt j bin := expect_nonneg fun _ _ ↦ w.debt_nonneg ..
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hd), ?_, ?_, ?_⟩
  · intro bin m hm a
    rw [policy_center]
    exact Fintype.mem_piFinset.mp hm a
  · exact fun hm g ↦ geom.score _ _ g _ hm
  · calc
      _ = 𝔼 bin, w.account j bin b.D := by
        simp only [expect_sum_comm, ← mul_expect, expect_sub_distrib, Fintype.expect_const]
        rfl
      _ ≤ 𝔼 bin, (r.mean j * (w.root - 1) + w.debt j bin * r.vprod j) :=
        expect_le_expect fun bin _ ↦ w.account_last j bin geom
      _ ≤ _ := by
        rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, mul_add]
        apply add_le_add le_rfl
        unfold planErr
        have hv : r.vprod j ≤ r.mean j * (r.k:ℝ)^(0.01:ℝ) := by money only [mom.1]
        calc
          _ ≤ (𝔼 bin, w.debt j bin) * (r.mean j * (r.k:ℝ)^(0.01:ℝ)) :=
            mul_le_mul_of_nonneg_left hv hd
          _ ≤ _ := by
            rw [mul_comm, mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by money)

end Credit

end OAI.NumberTheory.BSD.C04.G.Round
