module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum

/-!
# Box evaluation and uniqueness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.Germ.Impl
open Vol Filter Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

lemma summable_capped {f : ℕ → (X ⟶ Y)} {M : ℕ → ℝ}
    (h : ∀ n, 0 < M n) (hs : Summable M)
    (hf : ∀ n, ocost (f n) (Real.log (M n)) = 0) : Summable f :=
  summable_of_gauge_le (fun _ => (h _).le) hs fun n =>
    (CostCat.gauge_le _ (Real.log (M n))).trans (by simp [Real.exp_log (h n), hf])

lemma capped_tsum {f : ℕ → (X ⟶ Y)} {M : ℕ → ℝ}
    (h : ∀ n, 0 < M n) {m : ℝ} (hs : HasSum M m)
    (hf : ∀ n, ocost (f n) (Real.log (M n)) = 0) {t : ℝ} (ht : m < Real.exp t) :
    ocost (∑' n, f n) t = 0 := by
  obtain ⟨s,hs',hs''⟩ : ∃ s < t, m ≤ Real.exp s :=
    (eventually_mem_nhdsWithin.and
      ((Real.continuous_exp.continuousAt (x := t)).continuousWithinAt
        (s := Set.Iio t) |>.tendsto |>.eventually (le_mem_nhds ht))).exists
  refine nonpos_iff_eq_zero.mp (ocost_le_of_tendsto (summable_capped h hs.summable hf).hasSum
    hs' (Eventually.of_forall fun S => (ocost_sum S f (fun n => Real.log (M n)) ?_).trans (by simp [hf])))
  simp only [Real.exp_log (h _)]
  exact (sum_le_hasSum S (fun _ _ => (h _).le) hs).trans hs''

/-- Evaluate at a point of the open unit disk. -/
def boxEval (X : Ban ℂ S) (z : ℂ) : box X ⟶ X :=
  ∑' k : ℕ, z^k • coeff X k

variable {z : ℂ}

private lemma bounded (X : Ban ℂ S) {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) (k : ℕ) :
    ocost (z^k • coeff X k) (Real.log (r^k)) = 0 := by
  rw [← nonpos_iff_eq_zero, ← ocost_coeff X k]
  refine ocost_smul _ _ ?_
  rw [Real.exp_zero, mul_one, Real.exp_log (pow_pos hr _), norm_pow]
  gcongr

lemma hasSum_boxEval (X : Ban ℂ S) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^k • coeff X k) (boxEval X z) := by
  obtain ⟨r,h,hr⟩ := exists_between hz
  have hp : 0 < r := (norm_nonneg _).trans_lt h
  exact (summable_capped (fun k => pow_pos hp k) (summable_geometric_of_lt_one hp.le hr)
    (bounded X hp h.le)).hasSum

lemma hasSum_pre_boxEval (f : X ⟶ box Y) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^k • seq f k) (f ≫ boxEval Y z) :=
  ((hasSum_boxEval Y hz).pre f).congr_fun fun _ => (Linear.comp_smul ..).symm

@[reassoc] lemma unit_boxEval (X : Ban ℂ S) (hz : ‖z‖ < 1) (k : ℕ) :
    unit X k ≫ boxEval X z = z^k • 𝟙 X := by
  apply (hasSum_pre_boxEval (unit X k) hz).unique
  refine (hasSum_ite_eq' k _).congr_fun ?_
  intro n
  rw [seq,unit_coeff]
  split
  · subst n; rw [_root_.ite_eq_left rfl]
  · rw [smul_zero,_root_.ite_eq_right (Ne.symm ‹_›)]

@[reassoc] lemma shift_boxEval (X : Ban ℂ S) (hz : ‖z‖ < 1) (k : ℕ) :
    shift k X ≫ boxEval X z = z^k • boxEval X z := by
  apply unit_ext
  intro n
  rw [unit_shift_assoc, unit_boxEval _ hz, Linear.comp_smul, unit_boxEval _ hz,
    smul_smul, add_comm, pow_add]

lemma boxEval_eq (X : Ban ℂ S) (hz : ‖z‖ < 1) :
    boxEval X z = coeff X 0 + drop 1 X ≫ (z • boxEval X z) := by
  apply ((hasSum_boxEval X hz).unique)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,pow_zero,one_smul,add_sub_cancel_left,Linear.comp_smul]
  refine (((hasSum_boxEval X hz).pre (drop 1 X)).const_smul z).congr_fun fun n => ?_
  rw [Linear.comp_smul,drop_coeff,smul_smul,pow_succ']

lemma boxEval_tendsto (X : Ban ℂ S) :
    Tendsto (boxEval X) (𝓝 0) (𝓝 (coeff X 0)) := by
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < r :=
    (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (by simpa))
  have h : Tendsto (fun z : ℂ => z • boxEval X z) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_ocost]
    intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [small (1/2) (by norm_num), small (Real.exp t / Real.exp 1) (by positivity)]
      with z hz hz'
    have hi := hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have hb : ocost (boxEval X z) 1 = 0 :=
      capped_tsum (by intro; positivity) hi (bounded X (by norm_num) hz.le)
        (by norm_num; linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    exact (nonpos_iff_eq_zero.mp ((ocost_smul _ _
      ((lt_div_iff₀ (Real.exp_pos 1)).mp hz').le).trans hb.le)).symm
  have hh := (tendsto_cost_comp (tendsto_const_nhds (x := drop 1 X)) h).const_add (coeff X 0)
  rw [Limits.comp_zero,add_zero] at hh
  exact hh.congr' ((small 1 zero_lt_one).mono fun z hz => (boxEval_eq X hz).symm)

theorem boxEval_ext {f g : X ⟶ box Y}
    (h : ∀ z : ℂ, ‖z‖ < 1 → f ≫ boxEval Y z = g ≫ boxEval Y z) : f = g := by
  have he : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < 1 :=
    nhdsWithin_le_nhds ((continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simp)))
  replace h := he.mono h
  refine coeff_ext fun k => ?_
  have h0 {f g : X ⟶ box Y} (e : ∀ᶠ z in 𝓝[≠] 0, f ≫ boxEval Y z = g ≫ boxEval Y z) :
      f ≫ coeff Y 0 = g ≫ coeff Y 0 := by
    have hlim := (boxEval_tendsto Y).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_cost_comp tendsto_const_nhds hlim)
      (tendsto_cost_comp tendsto_const_nhds hlim) e
  induction k generalizing f g with
  | zero => exact h0 h
  | succ k ih =>
    rw [← drop_coeff,← Category.assoc,← Category.assoc]
    apply ih
    filter_upwards [h,he,self_mem_nhdsWithin] with z hz hlt hne
    rw [boxEval_eq Y hlt, Preadditive.comp_add, Preadditive.comp_add,
      h0 h,add_right_inj, ← Category.assoc, ← Category.assoc,
      Linear.comp_smul, Linear.comp_smul] at hz
    exact smul_right_injective _ (show z ≠ 0 from hne) hz

variable {P Q : Idx}

lemma Into.rel_lt (h : Into P Q) (hz : ‖z‖ < 1) :
    ‖P.relC Q + P.relR Q * z‖ < 1 := by
  rcases h with rfl|h
  · simpa
  have h' := Idx.rad_lt_one h
  rw [← Idx.rad_cast] at h'
  refine (norm_add_le ..).trans_lt (lt_of_le_of_lt ?_ h')
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hz.le)

@[reassoc] lemma move_boxEval (h : Into P Q) (X : Ban ℂ S) (hz : ‖z‖ < 1) :
    move P Q X ≫ boxEval X z = boxEval X (P.relC Q + P.relR Q * z) := by
  refine unit_ext fun k => ?_
  rw [unit_boxEval _ (h.rel_lt hz)]
  rw [← Category.assoc]
  have hs := hasSum_pre_boxEval (unit X k ≫ move P Q X) hz
  rw [seq_move h,seq_unit,recenter] at hs
  rw [hs.unique (((entire_mono k X).center _ _).hasSum_eval z),
    (entire_mono k X).eval_center]
  simp [Formal.eval,Formal.monomial_apply,smul_ite]

end BSD.P3.Germ.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
