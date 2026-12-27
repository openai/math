module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.TopCat


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology
open scoped ENNReal

universe v u

noncomputable section

namespace BSD.P3.Vol

variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C]
variable {X Y Z : C}

namespace CostCat

def gauge (f : X ⟶ Y) : ℝ≥0∞ :=
  ⨅ t, max (ENNReal.ofReal (Real.exp t)) (ocost f t)

theorem gauge_le (f : X ⟶ Y) (t : ℝ) :
    gauge f ≤ max (ENNReal.ofReal (Real.exp t)) (ocost f t) :=
  iInf_le _ t

theorem gauge_ge (f : X ⟶ Y) (t : ℝ) :
    min (ENNReal.ofReal (Real.exp t)) (ocost f t) ≤ gauge f := by
  refine le_iInf fun s => ?_
  rcases le_total t s with ht | hs
  · exact min_le_of_left_le (le_max_of_le_left (by gcongr))
  · exact min_le_of_right_le (le_max_of_le_right (ocost_mono f hs))

@[simp] theorem gauge_zero : gauge (0 : X ⟶ Y) = 0 := by
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto (x := atBot) ?_ (Eventually.of_forall (gauge_le (0 : X ⟶ Y))))
  simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_atBot

theorem gauge_separated {f : X ⟶ Y} (h : gauge f = 0) : f = 0 := by
  refine ocost_sep f fun t => nonpos_iff_eq_zero.mp ?_
  simpa [h, (Real.exp_pos _).not_ge] using gauge_ge f t

@[simp] theorem gauge_neg (f : X ⟶ Y) : gauge (-f) = gauge f := by simp [gauge]

theorem gauge_add (f g : X ⟶ Y) :
    gauge (f + g) ≤ gauge f + gauge g := by
  simp only [gauge, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun t => le_iInf fun s => ?_
  refine (gauge_le _ (Real.log (Real.exp s + Real.exp t))).trans (max_le ?_ ?_)
  · rw [Real.exp_log (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  · refine (ocost_add f g ?_).trans (add_le_add (le_max_right ..) (le_max_right ..))
    rw [Real.exp_log (by positivity)]

instance : EMetricSpace (X ⟶ Y) where
  edist f g := gauge (f - g)
  edist_self f := by simp
  edist_comm f g := by rw [← neg_sub, gauge_neg]
  edist_triangle f g h := by simpa using gauge_add (f - g) (g - h)
  eq_of_edist_eq_zero h := sub_eq_zero.mp (gauge_separated h)

instance : IsUniformAddGroup (X ⟶ Y) where
  uniformContinuous_sub := by
    refine EMetric.uniformContinuous_iff.mpr fun ε hε => ⟨ε / 2, ENNReal.half_pos hε.ne', ?_⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨ha, hb⟩ : gauge (a - c) < ε / 2 ∧ gauge (b - d) < ε / 2 := max_lt_iff.mp h
    change gauge (a - b - (c - d)) < ε
    rw [sub_sub_sub_comm, sub_eq_add_neg (a - c)]
    refine (gauge_add ..).trans_lt ?_
    rw [gauge_neg]
    simpa using ENNReal.add_lt_add ha hb

end CostCat

theorem tendsto_iff_ocost {ι : Type*} {l : Filter ι} {F : ι → (X ⟶ Y)} {f : X ⟶ Y} :
    Tendsto F l (𝓝 f) ↔ ∀ t, Tendsto (fun i => ocost (F i - f) t) l (𝓝 0) := by
  rw [EMetric.tendsto_nhds]
  constructor
  · intro h t
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [h (min (ENNReal.ofReal (Real.exp t)) ε) (lt_min (by positivity) hε)] with i hi
    have hlt := (CostCat.gauge_ge (F i - f) t).trans_lt hi
    exact ((min_lt_iff.mp hlt).resolve_left (not_lt_of_ge (min_le_left ..))).le.trans (min_le_right ..)
  · intro h ε hε
    obtain ⟨t, ht⟩ := ((ENNReal.tendsto_ofReal Real.tendsto_exp_atBot).eventually
      (gt_mem_nhds (by simpa using hε))).exists
    filter_upwards [(h t).eventually (gt_mem_nhds hε)] with i hi
    exact (CostCat.gauge_le (F i - f) t).trans_lt (max_lt ht hi)

instance : CompleteSpace (X ⟶ Y) := by
  refine EMetric.complete_of_convergent_controlled_sequences
    (fun n => ENNReal.ofReal (Real.exp (-↑n))) (fun n => by positivity) fun u hu => ?_
  have H (n : ℕ) := (CostCat.gauge_ge (u (n+1) - u n) (-↑n)).trans_lt
    (hu n (n+1) n (Nat.le_succ n) le_rfl)
  simpa only [tendsto_iff_ocost] using ocost_series u fun n =>
    ((min_lt_iff.mp (H n)).resolve_left (lt_irrefl _)).le

variable {ι : Type*} {l : Filter ι} {F : ι → (X ⟶ Y)} {f : X ⟶ Y}

theorem tendsto_zero_iff_ocost :
    Tendsto F l (𝓝 0) ↔ ∀ t, Tendsto (fun i => ocost (F i) t) l (𝓝 0) := by
  rw [tendsto_iff_ocost]
  simp only [sub_zero]

theorem eventually_ocost_lt {s t : ℝ} (hst : s < t)
    {a : ℝ≥0∞} (hF : Tendsto F l (𝓝 f)) (h : ocost f s < a) :
    ∀ᶠ i in l, ocost (F i) t < a := by
  let d := Real.log (Real.exp t - Real.exp s)
  have hd : Real.exp d + Real.exp s ≤ Real.exp t := by
    rw [Real.exp_log (sub_pos.mpr (Real.exp_lt_exp.mpr hst)), sub_add_cancel]
  filter_upwards [((tendsto_iff_ocost.mp hF d).add_const (ocost f s)).eventually
    (gt_mem_nhds (by simpa using h))] with i hi
  simpa only [sub_add_cancel] using (ocost_add (F i - f) f hd).trans_lt hi

/-- Uniform bounded-output cost on a neighborhood of a fixed map. -/
theorem exists_eventually_ocost_lt (hF : Tendsto F l (𝓝 f)) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ s, ∀ᶠ i in l, ocost (F i) s < a := by
  obtain ⟨s, hs⟩ := ((ocost_tendsto f).eventually (gt_mem_nhds ha)).exists
  exact ⟨s+1, eventually_ocost_lt (lt_add_one _) hF hs⟩

/-- A cost bound passes to cost limits with arbitrarily small slack. -/
theorem ocost_le_of_tendsto {s t : ℝ} {a : ℝ≥0∞} [l.NeBot] (hF : Tendsto F l (𝓝 f))
    (hst : s < t) (h : ∀ᶠ i in l, ocost (F i) s ≤ a) : ocost f t ≤ a := by
  let d := Real.log (Real.exp t - Real.exp s)
  have hd : Real.exp d + Real.exp s ≤ Real.exp t := by
    rw [Real.exp_log (sub_pos.mpr (Real.exp_lt_exp.mpr hst)), sub_add_cancel]
  rw [← zero_add a]
  refine ge_of_tendsto ((tendsto_iff_ocost.mp hF d).add_const a) ?_
  filter_upwards [h] with i hi
  have hc := ocost_add (f - F i) (F i) hd
  rw [sub_add_cancel, ← neg_sub (F i) f, ocost_neg] at hc
  exact hc.trans (add_le_add le_rfl hi)

theorem tendsto_cost_comp {G : ι → (Y ⟶ Z)} {g : Y ⟶ Z}
    (hF : Tendsto F l (𝓝 f)) (hG : Tendsto G l (𝓝 g)) :
    Tendsto (fun i => F i ≫ G i) l (𝓝 (f ≫ g)) := by
  have H1 : Tendsto (fun i => F i ≫ (G i - g)) l (𝓝 0) := by
    refine tendsto_zero_iff_ocost.mpr fun t => ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := exists_eventually_ocost_lt hF (ENNReal.half_pos hε.ne')
    filter_upwards [hs, ENNReal.tendsto_nhds_zero.mp (tendsto_iff_ocost.mp hG (t-s))
      (ε/2) (ENNReal.half_pos hε.ne')] with i hi hi'
    rw [← add_sub_cancel s t, ← ENNReal.add_halves ε]
    exact (ocost_comp ..).trans (add_le_add hi.le hi')
  have H2 : Tendsto (fun i => F i ≫ g) l (𝓝 (f ≫ g)) := by
    refine tendsto_iff_ocost.mpr fun t => ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := ((ocost_tendsto g).eventually
      (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (tendsto_iff_ocost.mp hF (t-s))
      (ε/2) (ENNReal.half_pos hε.ne')] with i hi
    rw [← Preadditive.sub_comp, ← sub_add_cancel t s, ← ENNReal.add_halves ε]
    exact (ocost_comp ..).trans (add_le_add hi hs.le)
  simpa only [Preadditive.comp_sub, sub_add_cancel, zero_add] using (H1.add H2)

@[fun_prop]
theorem continuous_cost_comp {J : Type*} [TopologicalSpace J]
    {f : J → (X ⟶ Y)} {g : J → (Y ⟶ Z)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun j => f j ≫ g j :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_cost_comp hf.continuousAt hg.continuousAt

instance : IsTopCat C where
  isAdd _ _ := inferInstance
  t2 _ _ := inferInstance
  continuous_pre _ := continuous_cost_comp continuous_const continuous_id
  continuous_post _ := continuous_cost_comp continuous_id continuous_const

instance : EMetricSpace (End X) :=
  (inferInstance : EMetricSpace (X ⟶ X))

instance : IsUniformAddGroup (End X) :=
  (inferInstance : IsUniformAddGroup (X ⟶ X))

instance : CompleteSpace (End X) :=
  (inferInstance : CompleteSpace (X ⟶ X))

instance : ContinuousMul (End X) where
  continuous_mul := by
    change Continuous fun p : (X ⟶ X) × (X ⟶ X) => p.2 ≫ p.1
    exact continuous_cost_comp continuous_snd continuous_fst

instance : IsTopologicalRing (End X) where

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

theorem continuous_cost_smul_id : Continuous fun a : 𝕜 => a • (𝟙 X) := by
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff_ocost.mpr fun t => ?_
  have h : Tendsto (fun b => ‖b - a‖) (𝓝 a) (𝓝 0) := by
    simpa using ((tendsto_id (α := 𝕜)).sub_const a).norm (l := 𝓝 a)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos t))] with b hb
  rw [← sub_smul]
  refine le_antisymm zero_le (le_trans (ocost_smul (s := 0) _ _ ?_) (ocost_id X le_rfl).le)
  simpa using hb.le

instance : ContinuousSMul 𝕜 (X ⟶ Y) where
  continuous_smul := by
    have h : Continuous fun p : 𝕜 × (X ⟶ Y) => (p.1 • (𝟙 X)) ≫ p.2 :=
      continuous_cost_comp (continuous_cost_smul_id.comp continuous_fst) continuous_snd
    simpa only [Linear.smul_comp, Category.id_comp] using h

instance : ContinuousSMul 𝕜 (End X) :=
  (inferInstance : ContinuousSMul 𝕜 (X ⟶ X))

end BSD.P3.Vol

end
end OAI.NumberTheory.BirchSwinnertonDyer
