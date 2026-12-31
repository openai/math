module

public import OAI.NumberTheory.Langlands.FlagDegree
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.Score2.IndicatorDense
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Elementary bounds for flag degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlagDegree

open _root_.Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (d : FlagDegree L)

theorem constant (t : ℝ) : d (.constant t) = ↑(t*d.total) := by
  have h : (0 : Score2 L).addConst t = .constant t := by
    refine Score2.toScore_injective (Score.ext (funext fun _ => ?_))
    simp [Score.zero_def]
  rw [← h, d.addConst, d.zero, zero_add]

theorem linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x, d x ≤ ↑(C*dist x 0) := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp (d.usc 0 1 (by simp))
  let C := (ε/2)⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have hx' := dist_pos.mpr hx
  let t := C * dist x 0
  have ht : 0 < t := mul_pos hC hx'
  have hdist : dist (x.scale t⁻¹) 0 < ε := by
    rw [← Score2.zero_scale (L := L) t⁻¹, Score2.dist_eq, Score2.toScore_scale,
      Score2.toScore_scale, Score.d2_scale _ _ (inv_nonneg.mpr ht.le)]
    rw [← Score2.dist_eq]
    have : t⁻¹ * dist x 0 = ε/2 := by unfold t C; field_simp
    rw [this]
    linarith
  have hs : d (x.scale t⁻¹) < 1 := h hdist
  have hmul := mul_le_mul_of_nonneg_left hs.le (EReal.coe_nonneg.mpr ht.le)
  rw [d.scale _ (inv_nonneg.mpr ht.le), ← mul_assoc, ← EReal.coe_mul,
    mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul, mul_one] at hmul
  exact hmul

private theorem ind_bottom : (Score2.ind ⊥ : Score2 L) = 0 := by
  refine Score2.toScore_injective (Score.ext (funext fun _ => ?_))
  simp [Score.zero_def]

private theorem ind_top : (Score2.ind ⊤ : Score2 L) = .constant 1 := by
  refine Score2.toScore_injective (Score.ext (funext fun _ => ?_))
  simp
  intro _ _
  exfalso; linarith

theorem degree_apply (x : L) : d.degree x = d (.ind x) := by
  apply degree_apply_of_exists
  let := Ranked.metricSpace L
  refine ⟨⟨_, ?_, ?_, ?_, ?_, d.usc.comp Score2.cont_ind⟩, fun _ => rfl⟩
  · simp [Function.comp, ind_bottom]
  · simp [Function.comp, ind_top, d.constant]
  · obtain ⟨C, hC, h⟩ := d.linear_bound
    refine ⟨C * √(rk (⊤ : L)), fun x => (h _).trans (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left ?_ hC.le))⟩
    apply Real.le_sqrt_of_sq_le
    rw [dist_comm, ← ind_bottom, Score2.ind_dist_sq_eq_rdist, rdist_of_le bot_le,
      rk_bot, sub_zero]
    exact rk_mono le_top
  · intro x y
    simp only [Function.comp_apply]
    have hs : Score2.ind (x ⊔ y) = Score2.ind x ⊔ Score2.ind y := by
      refine Score2.toScore_injective (Score.ext (funext fun _ => ?_))
      simp only [Score2.toScore_sup, Score.ge_sup, Score2.toScore_ind, Score.ge_ind]
      split_ifs <;> simp
    have hi : Score2.ind (x ⊓ y) = Score2.ind x ⊓ Score2.ind y := by
      refine Score2.toScore_injective (Score.ext (funext fun _ => ?_))
      simp only [Score2.toScore_inf, Score.ge_inf, Score2.toScore_ind, Score.ge_ind]
      split_ifs <;> simp
    rw [hs, hi]
    exact d.supermod ..

theorem degree_total : d.degree.total = d.total := by
  simp [Degree.total, d.degree_apply, ind_top, d.constant]

theorem le_split (x : Score2 L) (r : ℝ) :
    d x ≤ d (x ⊓ .constant r) + d ((x ⊔ .constant r).addConst (-r)) := by
  have h := d.supermod x (.constant r)
  rw [constant] at h
  rw [add_comm, d.addConst, add_right_comm, neg_mul, EReal.coe_neg,
    ← sub_eq_add_neg, EReal.le_sub_iff_add_le]
  · exact h
  · exact .inl (EReal.coe_ne_bot _)
  · exact .inl (EReal.coe_ne_top _)

theorem le_split' (x : Score2 L) (r : ℝ) :
    d x ≤ d (x ⊔ .constant r) + d ((x ⊓ .constant r).addConst (-r)) := by
  rw [d.addConst, ← add_assoc, add_comm (d _) (d _), add_assoc, ← d.addConst]
  exact d.le_split x r

open MeasureTheory

private theorem tail_bound (x : Score2 L) {a b : ℝ} (hab : a ≤ b) :
    dist (((x ⊓ .constant b) ⊓ .constant a).addConst (-a)) 0 ≤ dist (x.clip a b) x ∧
      dist ((x ⊔ .constant b).addConst (-b)) 0 ≤ dist (x.clip a b) x := by
  have r := x.realizes
  have ra := x.grid.realizes_constant a
  have rb := x.grid.realizes_constant b
  have rc := (r.inf rb).sup ra
  have bound (y : Score2 L) {f} (ry : x.grid.Realizes y f)
      (h : ∀ t, |f t| ≤ |max (min t b) a - t|) :
      dist y 0 ≤ dist (x.clip a b) x := by
    erw [Score2.dist_eq, Score2.dist_eq, ry.d2 x.grid.realizes_zero, rc.d2 r]
    exact Real.sqrt_le_sqrt <| integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (((rc.memLp (x.clip a b).l2).sub (r.memLp x.l2)).integrable_sq)
      (.of_forall fun t => sq_le_sq.mpr (by simpa using h t))
  refine ⟨bound _ (((r.inf rb).inf ra).addConst _) ?_,
      bound _ ((r.sup rb).addConst _) ?_⟩ <;>
    intro t <;> grind

theorem le_clip {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, d y ≤ ↑(C*dist y 0))
    (x : Score2 L) {a b : ℝ} (hab : a ≤ b) :
    d x ≤ d (x.clip a b) + ↑(2*C * dist (x.clip a b) x) := by
  let R := C * dist (x.clip a b) x
  have e : 2*C * dist (x.clip a b) x = R+R := by unfold R; ring
  have bound {y} (hy : dist y 0 ≤ dist (x.clip a b) x) : d y ≤ R :=
    (h y).trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hy hC))
  obtain ⟨l, u⟩ := tail_bound x hab
  rw [e, EReal.coe_add, ←add_assoc]
  exact (d.le_split x b).trans (add_le_add
    ((d.le_split' _ a).trans (add_le_add le_rfl (bound l))) (bound u))

theorem tendsto_clip (x : Score2 L) {ι : Type*} {a b : ι → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    Tendsto (fun i => d (x.clip (a i) (b i))) l (𝓝 (d x)) := by
  have lim := x.tendsto_clip ha hb
  obtain ⟨C, hC, h⟩ := d.linear_bound
  let r i := 2*C * dist (x.clip (a i) (b i)) x
  have hr : Tendsto r l (𝓝 0) := by
    simpa using (lim.dist tendsto_const_nhds (b := x)).const_mul (2*C)
  have hlo : Tendsto (fun i => d x - ↑(r i)) l (𝓝 (d x)) := by
    have t := (continuous_coe_real_ereal.neg.tendsto _).comp hr
    have s := Tendsto.comp (EReal.continuousAt_add (.inr (by simp)) (.inr (by simp)))
      ((tendsto_const_nhds (x := d x)).prodMk_nhds t)
    simpa using! s
  refine tendsto_order.2 ⟨fun _ hc => ?_, fun _ hc => lim.eventually (d.usc _ _ hc)⟩
  filter_upwards [hlo.eventually (lt_mem_nhds hc), ha.eventually (eventually_le_atBot 0),
    hb.eventually (eventually_ge_atTop 0)] with i hi l u
  exact hi.trans_le ((EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).mpr (d.le_clip hC.le h x (l.trans u)))

end OAI.NumberTheory.Langlands.FlagDegree
