module

public import OAI.NumberTheory.Langlands.Digit.Geometry.RayBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Distances along regular rays

We also compute response along a regular ray (the estimate from
P4 "Two digit paths" with second path evaluated at time zero).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Digit.Geometry

open MeasureTheory Set

variable {A : Type} (g : Geometry A)

/-- Integrated directed gap. -/
def sweep (x y : A) : ℝ := ∫ u in Ioi (0:ℝ), g.gap (g.delta u x) y

variable [Lattice A] [g.Laws]
variable {x y z : A} {s t : ℝ}

lemma dSq_sweep (hx : g.valid x) (hy : g.valid y) :
    g.dSq x y = 2 * (g.sweep x y + g.sweep y x) :=
  g.dSq_split hx hy

lemma sweep_nonneg (hx : g.valid x) (hy : g.valid y) : 0 ≤ g.sweep x y :=
  integral_nonneg (fun _ => g.gap_nonneg (g.valid_delta _ hx) hy)

lemma sweep_zero (hx : g.valid x) (hy : g.valid y) (h : g.gap x y = 0) :
    g.sweep x y = 0 := by
  rw [sweep, setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)), integral_zero]
  intro u hu
  change 0 < u at hu
  have d := g.valid_delta u hx
  exact g.gap_zero_trans d hx hy
    (g.gap_of_le d hx ((g.delta_antitone _ hu.le).trans_eq (g.delta_zero _))) h

lemma dSq_sweep_std (hx : g.Window 0 t x) :
    g.dSq g.std x = 2 * g.sweep g.std x := by
  rw [g.dSq_sweep g.valid_std hx.valid, g.sweep_zero hx.valid g.valid_std hx.lo_std, add_zero]

lemma dSq_std_order (hx : g.Window 0 s x) (hy : g.Window 0 t y) (h : g.gap x y = 0) :
    g.dSq g.std y ≤ g.dSq g.std x := by
  rw [g.dSq_sweep_std hx, g.dSq_sweep_std hy]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (g.integrableOn_gap_delta g.valid_std hy.valid _)
      (g.integrableOn_gap_delta g.valid_std hx.valid _)
      (fun _ => g.gap_le_right (g.valid_delta _ g.valid_std) hx.valid hy.valid h))
    (by norm_num)

lemma sweep_interval (hx : g.Window 0 s x) (hy : g.Window 0 t y) :
    g.sweep x y = ∫ u in 0..t, g.gap (g.delta u x) y := by
  have h0 : (∫ u in Ioi t, g.gap (g.delta u x) y) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)), integral_zero]
    intro u hu
    exact hx.gap_delta_zero hy (by simpa only [sub_zero] using (mem_Ioi.mp hu).le)
  rw [sweep, ← intervalIntegral.integral_Ioi_sub_Ioi'
    (g.integrableOn_gap_delta hx.valid hy.valid 0)
    (g.integrableOn_gap_delta hx.valid hy.valid t), h0, sub_zero]

lemma sweep_from_join (hx : g.valid x) (hy : g.valid y) :
    g.sweep (x ⊔ y) y = g.sweep x y := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have vx := g.valid_delta u hx
  have vy := g.valid_delta u hy
  have v := g.valid_sup vx hy
  have h : g.delta u y ≤ g.delta u x ⊔ y :=
    le_trans ((g.delta_antitone _ (mem_Ioi.mp hu).le).trans_eq (g.delta_zero _)) le_sup_right
  change g.gap (g.delta u (x ⊔ y)) y = _
  rw [g.delta_sup, sup_comm, g.gap_via_sup vy vx hy, g.gap_of_le vy v h, add_zero]

lemma sweep_congr_left (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.rank x y = 0) : g.sweep x z = g.sweep y z := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  exact g.gap_congr_left (g.valid_delta u hx) (g.valid_delta u hy) hz
    (by rw [g.rank_delta_delta u hx hy, h])

lemma sweep_congr_right (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.rank y z = 0) : g.sweep x y = g.sweep x z :=
  setIntegral_congr_fun measurableSet_Ioi
    (fun u _ => g.gap_congr_right (g.valid_delta u hx) hy hz h)

namespace Ray

variable {g} {T r r' : ℝ} {X Y : ℝ → A} (hX : g.Ray T r X)
include hX

lemma sweep_to (ht : t ∈ Icc 0 T) (hy : g.Window 0 s y) :
    g.sweep y (X t) =
      t^2 / 2 * r - t * g.cost (X t ⊔ y) + g.sweep g.std (X t ⊔ y) := by
  have wx := hX.window ht
  have w := window_join wx hy
  calc
    _ = ∫ u in 0..t, g.gap (g.delta (t-u) y) (X t) := by
      rw [g.sweep_interval hy wx, intervalIntegral.integral_comp_sub_left
        (fun u => g.gap (g.delta u y) (X t)) t, sub_self, sub_zero]
    _ = ∫ u in 0..t, u * r - g.cost (X t ⊔ y) + g.gap (g.delta u g.std) (X t ⊔ y) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro u hu
      dsimp only
      have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      rw [hX.cut (sub_nonneg.mpr hu.2) (sub_le_self t hu.1) ht.2 hy.valid hy.lo_std,
        sub_sub_cancel, g.gap_via_cost_sup hy.valid (hX.window hu').valid,
        hX.cost hu', sup_comm y, hX.join_cost hu.1 hu.2 ht.2 hy.valid]
      ring
    _ = _ := by
      have h : IntervalIntegrable (fun u => u*r) volume 0 t :=
        (continuous_id'.mul continuous_const).intervalIntegrable ..
      rw [intervalIntegral.integral_add (h.sub intervalIntegrable_const)
        ((g.continuous_gap_delta g.valid_std w.valid).intervalIntegrable ..),
        intervalIntegral.integral_sub h intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id,
        g.sweep_interval g.window_std w, smul_eq_mul]
      ring

lemma dSq_std (ht : t ∈ Icc 0 T) : g.dSq g.std (X t) = t^2 * r := by
  have v := hX.window ht
  have w := window_join v g.window_std
  have h := g.gap_of_le g.valid_std w.valid le_sup_right
  have : g.cost (X t ⊔ g.std) = 0 := by rw [Geometry.cost, h, w.lo_std, sub_zero]
  rw [g.dSq_sweep_std v, hX.sweep_to ht g.window_std, this,
    g.sweep_zero g.valid_std w.valid h]
  ring

/-- Error bar on response, sharp from below if `y` has a large projection
on the ray. Useful inside a narrow interval around another ray. -/
lemma response (ht : t ∈ Icc 0 T) (hy : g.Window 0 s y) :
    g.dSq (X t) y - (t^2 * r - 2 * t * g.cost (X t ⊔ y)) ∈
      Icc (g.dSq g.std (X t ⊔ y)) (g.dSq g.std y) := by
  have wx := hX.window ht
  have w := window_join wx hy
  rw [g.dSq_sweep_std w, g.dSq_sweep_std hy, g.dSq_sweep wx.valid hy.valid, hX.sweep_to ht hy]
  constructor
  · linarith only [g.sweep_nonneg wx.valid hy.valid]
  · suffices h : g.sweep (X t) y + g.sweep g.std (X t ⊔ y) ≤ g.sweep g.std y by
      linarith only [h]
    unfold sweep
    have h := g.integrableOn_gap_delta wx.valid hy.valid 0
    have k := g.integrableOn_gap_delta g.valid_std w.valid 0
    rw [← integral_add h k]
    apply setIntegral_mono_on (h.add k)
      (g.integrableOn_gap_delta g.valid_std hy.valid 0) measurableSet_Ioi
    intro u hu
    have d := g.valid_delta u g.valid_std
    have v := g.valid_delta u wx.valid
    rw [g.gap_via_gap d v hy.valid (by
        rw [g.gap_delta_delta u wx.valid g.valid_std, wx.lo_std])]
    apply add_le_add le_rfl
    have m := g.valid_sup v hy.valid
    apply g.gap_le_right d m w.valid
    exact g.gap_of_le m w.valid (sup_le_sup
      ((g.delta_antitone _ (mem_Ioi.mp hu).le).trans_eq (g.delta_zero _)) le_rfl)

/-- Cost function on the diagonal is a shifted gap up to a constant. -/
lemma profile (hY : g.Ray s r' Y) (hst : s ≤ t) (ht : t ≤ T)
    {u : ℝ} (hu : u ∈ Icc 0 s) :
    g.cost (X u ⊔ Y u) =
      g.cost (X t ⊔ Y s) - g.gap (g.delta u g.std) (X t ⊔ Y s) := by
  have uT : u ∈ Icc 0 T := ⟨hu.1, (hu.2.trans hst).trans ht⟩
  rw [sup_comm, hY.join_cost_window hu.1 hu.2 le_rfl (hX.window uT), sup_comm,
    hX.join_cost hu.1 (hu.2.trans hst) ht (hY.window ⟨hu.1.trans hu.2, le_rfl⟩).valid]

lemma continuous_profile (hY : g.Ray T r' Y) (hT : 0 ≤ T) :
    ContinuousOn (fun u => g.cost (X u ⊔ Y u)) (Icc 0 T) := by
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have w := window_join (hX.window ht) (hY.window ht)
  exact (continuous_const.sub (g.continuous_gap_delta g.valid_std w.valid)).continuousOn.congr
    (fun _ => hX.profile hY le_rfl le_rfl)

/-- The overlap formula P5 (before observation), its left side the
quasilinearization at `g.std` (use `dSq_std`). -/
lemma overlap (hY : g.Ray s r' Y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (t^2 * r + s^2 * r' - g.dSq (X t) (Y s)) / 2 =
      (t-s) * g.cost (X s ⊔ Y s) + 2 * ∫ u in 0..s, g.cost (X u ⊔ Y u) := by
  have a : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have b : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  have vx := hX.window a
  have vy := hY.window b
  have w : g.Window 0 s (X t ⊔ Y s) := sup_comm (Y s) _ ▸ window_join vy vx
  have e : (∫ u in 0..s, g.cost (X u ⊔ Y u)) =
      ∫ u in 0..s, g.cost (X t ⊔ Y s) - g.gap (g.delta u g.std) (X t ⊔ Y s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun _ => hX.profile hY hst ht
  rw [g.dSq_sweep vx.valid vy.valid, hX.sweep_to a vy, hY.sweep_to b vx, sup_comm (Y s),
    hX.join_cost_window hs hst ht vy, e, intervalIntegral.integral_sub intervalIntegrable_const
      ((g.continuous_gap_delta g.valid_std w.valid).intervalIntegrable ..),
    g.sweep_interval g.window_std w, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma dSq_of_le (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    g.dSq (X t) (X s) = (t-s)^2 * r := by
  have h := hX.overlap (hX.mono (hst.trans ht)) hs hst ht
  have e : (∫ u in 0..s, g.cost (X u ⊔ X u)) = ∫ u in 0..s, u * r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro u hu
    simpa only [sup_idem] using hX.cost ⟨hu.1, (hu.2.trans hst).trans ht⟩
  rw [sup_idem, hX.cost ⟨hs, hst.trans ht⟩, e,
    intervalIntegral.integral_mul_const, integral_id] at h
  linarith only [h]

lemma dSq (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    g.dSq (X t) (X s) = (t-s)^2 * r := by
  rcases le_total s t with h | h
  · exact hX.dSq_of_le hs.1 h ht.2
  · rw [g.dSq_comm, hX.dSq_of_le ht.1 h hs.2]
    ring

/-- Beyond the window the response has become strictly quadratic-plus-linear. -/
lemma response_sub (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hy : g.Window 0 s y) :
    g.dSq (X t) y - g.dSq (X s) y =
      (t^2 - s^2) * r - 2 * (t-s) * g.cost (X s ⊔ y) := by
  have a : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have b : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have u := (hX.window a).valid
  have v := (hX.window b).valid
  have w := hy.valid
  have c := hX.join_cost_window hs hst ht hy
  have m := g.valid_sup v w
  have n := g.valid_sup u w
  have l : g.rank (X t ⊔ y) (X s ⊔ y) = 0 := by
    rw [g.rank_eq_cost_sub m n (le_antisymm ((g.gap_sup_le v u w).trans_eq (hX.gap hs hst ht))
      (g.gap_nonneg m n)), c, sub_self]
  rw [g.dSq_sweep v w, g.dSq_sweep u w, hX.sweep_to a hy, hX.sweep_to b hy,
    ← g.sweep_from_join u w, ← g.sweep_from_join v w, g.sweep_congr_left m n w l,
    g.sweep_congr_right g.valid_std m n l, c]
  ring

end Ray
end OAI.NumberTheory.Langlands.Digit.Geometry
