module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level

/-!
# Time weights on slabs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level

set_option autoImplicit false

public section

open SmoothBranching.Ultra Filter
open Gauge

lemma weight_same (l : Level) {s t : Hy ℝ} (hs : Ev (0 ≤ s)) (ht : Ev (0 ≤ t))
    (h : s - t ≲ 1) : l.weight s ≐ l.weight t := by
  obtain ⟨C,hC,h⟩ := h
  simp only [abs_one, mul_one, abs_le] at h
  have step {u v : Hy ℝ} (hu : Ev (0 ≤ u)) (hv : Ev (0 ≤ v)) (h : Ev (u-v ≤ C)) :
      l.weight u ≲ l.weight v := by
    refine .of_at ((1+C)^(l.expo/2)) ?_
    filter_upwards [hu,hv,h] with i hu hv h
    rw [abs_of_pos (l.weight_pos hu), abs_of_pos (l.weight_pos hv),
      weight, weight, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [h, mul_nonneg hC.le hv])
      (div_nonneg l.expo_nonneg zero_le_two)
  exact ⟨step hs ht h.right, step ht hs (h.left.mono fun he => by linarith only [he])⟩

lemma weight_tick (l : Level) {t : Hy ℝ} {k : Hy ℕ}
    (ht : Ev (t ∈ Set.Icc (tick k) (tick k + 32))) : l.weight (tick k) ≐ l.weight t := by
  refine l.weight_same (.of_forall (tick_nonneg _))
    (ht.mono fun ht => (tick_nonneg k).trans ht.1) (.of_at 32 ?_)
  filter_upwards [ht] with i ht
  rw [abs_of_nonpos (sub_nonpos.mpr ht.1), abs_one, mul_one]
  linarith only [ht.2]

lemma often (l : Level) (hl : 1 < l.expo) :
    Often fun k A => ∀ t : Hy ℝ, Ev (tick k ≤ t) → (l.weight t)⁻¹ ≲ A := by
  refine Major.mono (often_rpow (β := -(l.expo/2)) (by linarith)) ?_
  intro k A h t ht
  refine .trans (.of_le (ht.mono fun ht =>
    inv_nonneg.mpr (l.weight_pos ((tick_nonneg k).trans ht)).le) ?_) h
  filter_upwards [ht] with i ht
  rw [Real.rpow_neg (by positivity)]
  apply inv_anti₀ (by positivity)
  refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg l.expo_nonneg zero_le_two)
  -- k+1 ≤ t+1
  rw [add_comm (1:ℝ)]
  exact add_le_add_left ((le_mul_of_one_le_left (Nat.cast_nonneg k) (by norm_num)).trans ht) 1

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level
