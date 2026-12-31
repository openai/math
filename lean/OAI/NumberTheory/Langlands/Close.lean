module

public import OAI.NumberTheory.Langlands.Approach
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Sublinear closeness of window tracks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open Filter
open scoped Topology

lemma _root_.OAI.NumberTheory.Langlands.abs_gap_sub_le_dist_add_dist {α : Type*} [Lattice α] [Ranked α]
    [MetricSpace α] [RankMetric α] (x y x' y' : α) :
    |gap x y - gap x' y'| ≤ dist x x' + dist y y' := by
  have bound (x y x' y' : α) : gap x y - gap x' y' ≤ dist x x' + dist y' y := by
    rw [dist_eq_rdist, dist_eq_rdist]
    linarith only [gap_triangle x x' y, gap_triangle x' y' y,
      gap_le_rdist x x', gap_le_rdist y' y]
  exact abs_sub_le_iff.mpr ⟨by rw [dist_comm y]; exact bound ..,
    by rw [dist_comm x]; exact bound ..⟩

variable {C : Ac} [Abel C] [Measured C] {X Y : Win C} {x x' y y' : Track X}

lemma close_iff :
    Close x y ↔ Tendsto (fun t : ℝ => dist (x 0 t) (y 0 t) / t) atTop (𝓝 0) := by
  simp only [Sb.dist_eq, Close]

namespace Close

lemma tendsto (h : Close x y) :
    Tendsto (fun t : ℝ => dist (x 0 t) (y 0 t) / t) atTop (𝓝 0) :=
  close_iff.mp h

lemma refl (x : Track X) : Close x x := by
  rw [close_iff]
  simp only [dist_self, zero_div]
  exact tendsto_const_nhds

lemma symm (h : Close x y) : Close y x := by
  rw [close_iff]
  exact h.tendsto.congr fun _ => by rw [dist_comm]


lemma of_le {g : ℝ → ℝ} (h : Tendsto (fun t => g t / t) atTop (𝓝 0))
    (hg : ∀ᶠ t in atTop, dist (x 0 t) (y 0 t) ≤ g t) :
    Close x y := by
  rw [close_iff]
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun _ => div_nonneg dist_nonneg) ?_ h
  filter_upwards [hg, eventually_ge_atTop 0] with t ht ht'
  exact div_le_div_of_nonneg_right ht ht'

private lemma add (h : Close x x') (h' : Close y y') :
    Tendsto (fun t : ℝ => (dist (x 0 t) (x' 0 t) + dist (y 0 t) (y' 0 t)) / t) atTop (𝓝 0) := by
  simpa only [add_div, add_zero] using h.tendsto.add h'.tendsto

lemma trans (h : Close x y) (h' : Close y y') : Close x y' :=
  of_le (h.add h') (Eventually.of_forall fun _ => dist_triangle ..)

lemma sup (h : Close x x') (h' : Close y y') : Close (x ⊔ y) (x' ⊔ y') :=
  of_le (h.add h') (Eventually.of_forall fun _ =>
    (le_add_of_nonneg_right dist_nonneg).trans (dist_sup_add_dist_inf ..))

lemma inf (h : Close x x') (h' : Close y y') : Close (x ⊓ y) (x' ⊓ y') :=
  of_le (h.add h') (Eventually.of_forall fun _ =>
    (le_add_of_nonneg_left dist_nonneg).trans (dist_sup_add_dist_inf ..))

lemma push (h : Close x y) (f : Mor X Y) :
    Close (X := Y) (fun a b => (f.seg a b).push (x a b)) (fun a b => (f.seg a b).push (y a b)) :=
  of_le h.tendsto (Eventually.of_forall fun _ => Mor.dist_push_le ..)

lemma pull (h : Close x y) (f : Mor Y X) :
    Close (X := Y) (fun a b => (f.seg a b).pull (x a b)) (fun a b => (f.seg a b).pull (y a b)) :=
  of_le h.tendsto (Eventually.of_forall fun _ => Mor.dist_pull_le ..)

lemma tendsto_rk (h : Close x x') {r}
    (hr : Tendsto (fun t => rk (x 0 t) / t) atTop (𝓝 r)) :
    Tendsto (fun t => rk (x' 0 t) / t) atTop (𝓝 r) := by
  refine hr.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h.tendsto)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg ht]
  exact div_le_div_of_nonneg_right (abs_rk_sub_le_rdist ..) ht

lemma tendsto_gap (h : Close x x') (h' : Close y y') {r}
    (hr : Tendsto (fun t => gap (x 0 t) (y 0 t) / t) atTop (𝓝 r)) :
    Tendsto (fun t => gap (x' 0 t) (y' 0 t) / t) atTop (𝓝 r) := by
  refine hr.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (h.add h'))
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg ht]
  exact div_le_div_of_nonneg_right (abs_gap_sub_le_dist_add_dist ..) ht

end Close

lemma Strict.tendsto_rk {r} (hx : Strict X x r) :
    Tendsto (fun t => rk (x 0 t) / t) atTop (𝓝 r) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (eq_div_iff ht.ne').mpr <|
    (mul_comm ..).trans (by simpa only [sub_zero] using! (hx.len ht.le).symm)

end OAI.NumberTheory.Langlands.Win
