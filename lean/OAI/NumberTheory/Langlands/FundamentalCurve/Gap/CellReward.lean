module

public import OAI.NumberTheory.Langlands.FlagChain.FuelReward
public import OAI.NumberTheory.Langlands.FlagSlice

/-!
# Grade error bound from scalar tests
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators


open FlagChain
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {n : ℕ} (F : FlagChain L n) {s : Fin n → ℝ}
  {p : L → Prop} {d : L → ℝ}

theorem cell_bound (hs : Antitone s) (hd : IsRaw p d)
    (hf : fuel p d ≠ ∞) (hc : ∀ i, p (F.cut i))
    (m : ℝ) (hm : m * d ⊤ = m^2 * rk (⊤ : L)) :
    (dist (F.point s) (Score2.constant m)) ^ 2 ≤
      2 * (2 * (fuel p d).toReal - m^2 * rk (⊤ : L) - F.reward d s) := by
  let t := fun _ : Fin n => m
  let u i := (s i + m) / 2
  have hu : Antitone u := fun _ _ le =>
    div_le_div_of_nonneg_right (add_le_add_left (hs le) _) (by norm_num)
  have rt : F.reward d t = m^2 * rk (⊤ : L) := by
    simp only [reward,t,normSq,← Finset.mul_sum,sum_mass,readout_const,hd.zero,sub_zero,hm]
    ring
  have eq (v : Fin n → ℝ) : F.reward d v =
      ∑ i, (2 * (v i * (d (F.hi i) - d (F.lo i))) - v i ^ 2 * F.mass i) := by
    rw [reward,normSq,readout, Finset.sum_sub_distrib, Finset.mul_sum]

  rw [← show F.point t = Score2.constant m from Score2.toScore_injective (F.point_const m),
    dist_sq_point _ hs (antitone_const), ← rt]
  have test : F.reward d u ≤ (fuel p d).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_ennreal_toReal hf]
    exact F.reward_le_fuel hd hc hu
  apply le_trans (b := 2 * (2 * F.reward d u - F.reward d t - F.reward d s)) _ (by gcongr)
  rw [eq, eq, eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => le_of_eq (by simp only [t,u]; ring))

variable {k : ℕ} (G : FlagChain L k)

/-- Testing in a cell by projection. -/
def project (i : Fin k) : FlagChain (G.Cell i) n where
  cut j := RankIcc.cut _ (F.cut j)
  mono _ _ h := RankIcc.cut_mono _ (F.mono h)
  cut_zero := RankIcc.val_injective (by simp [RankIcc.val_cut])
  cut_last := RankIcc.val_injective (by simp [RankIcc.val_cut,sup_eq_left.mpr (G.le i)])

theorem slice_project (i : Fin k) :
    (F.point s).slice2 (G.le i) = (project F G i).point s := by
  apply Score2.toScore_injective
  apply Score.ext
  funext z
  rw [Score2.toScore_slice2, Score.ge_slice, ge_point, ge_point]
  rfl

theorem reward_project (hd : GoodRaw p d) (hc : ∀ i, p (F.cut i))
    (hg : ∀ i, p (G.cut i)) (hs : Antitone s) :
    F.reward d s ≤ ∑ i, (project F G i).reward (cellD d (G.le i)) s := by
  simp only [reward,Finset.sum_sub_distrib, ← Finset.mul_sum]
  apply sub_le_sub
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    let d' x := ∑ i, cellD d (G.le i) (RankIcc.cut _ x)
    have db : d ⊥ = d' ⊥ := by simp [d',cellD,RankIcc.val_cut,hd.zero]
    have dt : d ⊤ = d' ⊤ := by
      simp [d',cellD,RankIcc.val_cut,sup_eq_left.mpr (G.le _)]
      rw [← Finset.sum_sub_distrib, G.sum_sub, hd.zero, sub_zero]
    refine (F.readout_mono hs db dt (fun j => G.le_sum_cellD hd hg (hc j))).trans_eq ?_
    simp_rw [readout_jump,d',Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [normSq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    simp only [mass, ← Finset.mul_sum, Finset.sum_sub_distrib,lo,hi,project]
    exact congrArg (_ * ·) (congrArg₂ (· - ·) (G.sum_rk_cut _) (G.sum_rk_cut _))

theorem grade_bound (hd : GoodRaw p d) (hc : ∀ i, p (F.cut i))
    (hg : ∀ i, p (G.cut i)) (hs : Antitone s) (hf : G.chainFuel p d ≠ ∞)
    (m : Fin k → ℝ)
    (hm : ∀ i, m i * (d (G.hi i) - d (G.lo i)) = m i ^ 2 * G.mass i) :
    ∑ i, (dist ((F.point s).slice2 (G.le i)) (Score2.constant (m i))) ^ 2 ≤
      2 * (2 * (G.chainFuel p d).toReal - G.normSq m - F.reward d s) := by
  have r := reward_project F G hd hc hg hs
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl r) (by norm_num))
  rw [chainFuel_eq] at hf ⊢
  rw [normSq, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf), Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [slice_project]
  apply cell_bound _ hs (G.goodRaw_cell hd hg i).toIsRaw (ENNReal.sum_ne_top.mp hf i hi)
  · intro j
    exact hd.sup (hd.inf (hc j) (hg _)) (hg _)
  · exact hm i

theorem reward_le_grade (hd : GoodRaw p d) (hc : ∀ i, p (F.cut i))
    (hg : ∀ i, p (G.cut i)) (hs : Antitone s) (hf : G.chainFuel p d ≠ ∞) :
    F.reward d s ≤ (G.chainFuel p d).toReal := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_ennreal_toReal hf]
  apply (F.reward_le_fuel hd.toIsRaw hc hs).trans
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (G.fuel_le_chainFuel hd hg)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
