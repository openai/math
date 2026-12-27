module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic

/-!
# The similarity kernel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2.Guard

variable {F : Level}

@[simp] lemma radius_none : radius (F := F) none = ⊤ := rfl
lemma radius_some (x : F.Time) : radius (some x) = ENNReal.ofReal x.R := rfl

lemma radius_pos (x : Point F) : 0 < radius x := by
  cases x <;> simp [radius, Real.exp_pos]

@[simp] lemma radius_ne_zero (x : Point F) : radius x ≠ 0 := (radius_pos x).ne'

@[simp] lemma radius_eq_top {x : Point F} : radius x = ⊤ ↔ x = none := by
  cases x <;> simp [radius]

variable (w : FPlace F)

lemma period_pos' : 0 < ENNReal.ofReal (period w) := ENNReal.ofReal_pos.mpr (period_pos w)

lemma index_pos' : 0 < (index w : ℝ≥0∞) := Nat.cast_pos.mpr (index_pos w)

lemma index_inv_pos : 0 < (index w : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)

@[simp] lemma indices_none (y) : indices w none y = ∅ := by cases y <;> rfl
@[simp] lemma indices_none' (x) : indices w x none = ∅ := by cases x <;> rfl

@[simp] lemma mem_indices_some {x y : F.Time} {u} :
    u ∈ indices w (some x) (some y) ↔
    0 < u ∧ x.t = y.t ∧ x.g⁻¹ * y.g ∈ w.upper ℚ u := Iff.rfl

@[simp] lemma indices_self (x : F.Time) : indices w (some x) (some x) = Ioi 0 :=
  ext fun _ => by simp

lemma indices_comm (x y) : indices w x y = indices w y x := by
  rcases x with _|x <;> rcases y with _|y <;> try rfl
  ext
  rw [mem_indices_some, mem_indices_some, eq_comm (a := x.t), ← Subgroup.inv_mem_iff]
  simp

lemma mem_indices_trans {x y z} {u} (h : u ∈ indices w x y) (k : u ∈ indices w y z) :
    u ∈ indices w x z := by
  rcases x with _|x
  · simp at h
  rcases y with _|y
  · simp at h
  rcases z with _|z
  · simp at k
  rw [mem_indices_some] at h k ⊢
  refine ⟨h.1,h.2.1.trans k.2.1, ?_⟩
  simpa [mul_assoc] using (w.upper ℚ u).mul_mem h.2.2 k.2.2

lemma indices_inter (x y z) :
    indices w x y ∩ indices w x z = indices w y x ∩ indices w y z := by
  rw [indices_comm w y x]
  refine ext fun u => ⟨fun h => ⟨h.1, mem_indices_trans w ?_ h.2⟩,
    fun h => ⟨h.1, mem_indices_trans w h.1 h.2⟩⟩
  rw [indices_comm]
  exact h.1

lemma indices_subset (x y) : indices w x y ⊆ Ioi 0 := by
  cases x <;> cases y <;> try simp
  exact fun _ h => h.1

lemma mem_indices_of_le {x y} {u v} (hv : v ∈ indices w x y) (hu : 0 < u) (h : u ≤ v) :
    u ∈ indices w x y := by
  cases x <;> cases y <;> simp at hv ⊢
  exact ⟨hu,hv.2.1,w.antitone_upper ℚ h hv.2.2⟩

lemma indices_nested (x y z a) : indices w x y ⊆ indices w z a ∨ indices w z a ⊆ indices w x y := by
  by_contra! h
  obtain ⟨u, hu, hu'⟩ := not_subset.mp h.1
  obtain ⟨v, hv, hv'⟩ := not_subset.mp h.2
  rcases le_total u v with huv|hvu
  · exact hu' (mem_indices_of_le w hv (indices_subset w x y hu) huv)
  · exact hv' (mem_indices_of_le w hu (indices_subset w z a hv) hvu)

lemma measurableSet_indices (x y) : MeasurableSet (indices w x y) := by
  have : (indices w x y).OrdConnected :=
    ⟨fun _ hu _ hv _ hr => mem_indices_of_le w hv
      (lt_of_lt_of_le (indices_subset w x y hu) hr.1) hr.2⟩
  exact this.measurableSet

lemma radius_eq_of_indices {x y} (h : (indices w x y).Nonempty) : radius x = radius y := by
  obtain ⟨u,hu⟩ := h
  cases x <;> cases y <;> simp at hu
  simp only [radius, hu.2.1]

lemma indices_subset_bound {x y} (h : x ≠ y) :
    indices w x y ⊆ Ioc 0 (w.breakBound ℚ) := by
  intro u hu
  cases x <;> cases y <;> simp at hu
  refine ⟨hu.1, le_of_not_gt (fun hlt => h ?_)⟩
  rw [FPlace.upper_eq_bot ℚ w hlt, Subgroup.mem_bot, inv_mul_eq_one] at hu
  exact congrArg some (TimeType.ext hu.2.1 hu.2.2)

@[fun_prop] lemma measurable_density : Measurable (density w) :=
  (w.isUpper ℚ).measurable (fun H => (Nat.card H : ℝ≥0∞)⁻¹)

lemma density_le_one (u) : density w u ≤ 1 := by
  rw [density, ENNReal.inv_le_one]
  exact_mod_cast (Nat.card_pos (α := w.upper ℚ u))

lemma density_eq_one {u} (hu : w.breakBound ℚ < u) : density w u = 1 := by
  simp [density, w.upper_eq_bot ℚ hu]

lemma lintegral_density_lt_top {x y} (h : x ≠ y) :
    (∫⁻ u in indices w x y, density w u) < ⊤ :=
  calc
    _ ≤ ∫⁻ u in Ioc 0 (w.breakBound ℚ), density w u :=
      lintegral_mono_set (indices_subset_bound w h)
    _ ≤ ∫⁻ _ in Ioc 0 (w.breakBound ℚ), 1 := lintegral_mono (density_le_one w)
    _ < ⊤ := by simp

lemma lintegral_density_Ioi : (∫⁻ u in Ioi 0, density w u) = ⊤ := by
  apply top_unique
  calc
    _ = ∫⁻ _ in Ioi (w.breakBound ℚ), 1 := by simp
    _ = ∫⁻ u in Ioi (w.breakBound ℚ), density w u :=
      setLIntegral_congr_fun measurableSet_Ioi (fun _ h => (density_eq_one w h).symm)
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi (w.breakBound_nonneg ℚ))

lemma M_pos (x y) : 0 < M w x y :=
  ENNReal.mul_pos
    (ENNReal.mul_pos (period_pos' w).ne' (lt_min (radius_pos x) (radius_pos y)).ne').ne'
    (lt_of_lt_of_le (index_inv_pos w) le_self_add).ne'

lemma M_comm (x y) : M w x y = M w y x := by
  rw [M, M, indices_comm, min_comm]

lemma M_none (y) :
    M w none y = ENNReal.ofReal (period w) * radius y * (index w : ℝ≥0∞)⁻¹ := by simp [M]

lemma M_none' (x) :
    M w x none = ENNReal.ofReal (period w) * radius x * (index w : ℝ≥0∞)⁻¹ := by simp [M]

@[simp] lemma M_self (x) : M w x x = ⊤ := by
  rcases x with _|x
  · rw [M_none, radius_none, ENNReal.mul_top (period_pos' w).ne',
      ENNReal.top_mul (index_inv_pos w).ne']
  · rw [M, indices_self, lintegral_density_Ioi, add_top, min_self,
      ENNReal.mul_top (mul_ne_zero (period_pos' w).ne' (radius_ne_zero _))]

lemma M_lt_top {x y} (h : x ≠ y) : M w x y < ⊤ := by
  rw [M]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    (ENNReal.add_lt_top.mpr ⟨?_,lintegral_density_lt_top w h⟩)
  · by_contra! htop
    rw [le_min_iff, top_le_iff, top_le_iff, radius_eq_top, radius_eq_top] at htop
    exact h (htop.1.trans htop.2.symm)
  · simp [index_pos]

@[simp] lemma M_eq_top {x y} : M w x y = ⊤ ↔ x = y :=
  ⟨fun he => by_contradiction fun h => (M_lt_top w h).ne he, fun h => h ▸ M_self w _⟩

private lemma min_M_aux {x y z} (h : indices w x y ⊆ indices w x z) :
    min (M w x y) (M w x z) =
      ENNReal.ofReal (period w) * min (radius x) (min (radius y) (radius z)) *
      ((index w : ℝ≥0∞)⁻¹ + ∫⁻ u in indices w x y ∩ indices w x z, density w u) := by
  rw [inter_eq_self_of_subset_left h, M, M]
  rcases (indices w x z).eq_empty_or_nonempty with hem|hne
  · have hem' : indices w x y = ∅ := subset_empty_iff.mp (hem ▸ h)
    rw [hem, hem', ← min_mul, ← mul_min]
    simp_rw [min_min_min_comm (radius x) (radius y) (radius x) (radius z), min_self]
  · rw [← radius_eq_of_indices w hne, min_self,
      min_comm (radius y), ← min_assoc, min_self, min_eq_left]
    exact mul_le_mul' (mul_le_mul' le_rfl (min_le_left ..))
      (add_le_add le_rfl (lintegral_mono_set h))

/-- Explicit cap formula: the radial cap uses the least of three radii;
the upper-group term integrates over the intersection. -/
lemma min_M (x y z) :
    min (M w x y) (M w x z) =
      ENNReal.ofReal (period w) * min (radius x) (min (radius y) (radius z)) *
      ((index w : ℝ≥0∞)⁻¹ + ∫⁻ u in indices w x y ∩ indices w x z, density w u) := by
  rcases indices_nested w x y x z with h|h
  · exact min_M_aux w h
  · rw [min_comm, min_M_aux w h, inter_comm, min_comm (radius z)]

lemma min_M_comm (x y z) :
    min (M w x y) (M w x z) = min (M w y x) (M w y z) := by
  rw [min_M, min_M, indices_inter, min_left_comm]

lemma min_M_le (x y z) : min (M w x y) (M w y z) ≤ M w x z := by
  rw [M_comm w x y, min_M_comm]
  exact min_le_right ..

lemma le_M_trans {x y z} {c} (h : c ≤ M w x y) (k : c ≤ M w y z) : c ≤ M w x z :=
  (le_min h k).trans (min_M_le w x y z)

lemma lt_M_trans {x y z} {c} (h : c < M w x y) (k : c < M w y z) : c < M w x z :=
  (lt_min h k).trans_le (min_M_le w x y z)

lemma indices_mul_left (c x y : F.Time) :
    indices w (some (c*x)) (some (c*y)) = indices w (some x) (some y) :=
  ext fun _ => by simp [mul_assoc]

lemma M_mul_left (c x y : F.Time) :
    M w (some (c*x)) (some (c*y)) = ENNReal.ofReal c.R * M w (some x) (some y) := by
  have hr (z : F.Time) : radius (some (c*z)) = ENNReal.ofReal c.R * radius (some z) := by
    simp [radius, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, TimeType.R]
  rw [M, M, indices_mul_left, hr, hr, ← mul_min]
  ac_rfl

lemma M_eq_radius_mul (x y : F.Time) :
    M w (some x) (some y) = ENNReal.ofReal x.R * M w (some 1) (some (x⁻¹*y)) := by
  rw [← M_mul_left]; simp

end BSD.P2.Guard

end OAI.NumberTheory.BirchSwinnertonDyer
