module

public import OAI.CategoryTheory.Langlands.GenRedGap

public section
universe u
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open Filter Topology

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A : FB C} {ι : Type*} (s : Finset ι) (u : ι → Sb (gen C A))

lemma sup_genRed_le (d : ℝ) :
    s.sup (fun i => genRed d (u i)) ≤ genRed d (s.sup u) :=
  Finset.sup_le fun _ hi => genRed_mono d (Finset.le_sup hi)

lemma rk_sup_genRed_le {d : ℝ} (hd : 0 ≤ d) :
    rk (s.sup (fun i => genRed d (u i))) ≤ d * rk (s.sup u) := by
  simpa only [rk_genRed,max_eq_left hd] using rk_mono (sup_genRed_le s u d)

lemma tendsto_rk_sup_genRed :
    Tendsto (fun d => rk (s.sup (fun i => genRed d (u i))) / d)
      atTop (𝓝 (rk (s.sup u))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [rk_bot]
  | @insert i s _ ih =>
      have l := (tendsto_gap_genRed (u i) (s.sup u)).add ih
      rw [gap_eq _ _, sub_add_cancel, ← Finset.sup_insert] at l
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
        rw [← add_div, Finset.sup_insert]
        apply div_le_div_of_nonneg_right _ hd.le
        rw [← le_sub_iff_add_le, ← gap_eq]
        exact gap_anti_right (sup_genRed_le s u d) _
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
        rw [div_le_iff₀ hd, mul_comm _ d]
        exact rk_sup_genRed_le _ _ hd.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas
