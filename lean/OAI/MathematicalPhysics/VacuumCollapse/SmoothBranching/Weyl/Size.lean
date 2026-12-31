module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Monotone seminorms on Schwartz space

`size k` controls derivatives and weights each through order `k`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def size (k : ℕ) : Seminorm ℝ 𝓢(E, F) :=
  (Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ E F)

theorem size_nonneg (k) (f : 𝓢(E, F)) : 0 ≤ size k f := apply_nonneg _ _

theorem size_mono {i j} (h : i ≤ j) : size (E := E) (F := F) i ≤ size j :=
  Finset.sup_mono (Finset.Iic_subset_Iic.mpr ⟨h, h⟩)

theorem seminorm_le_size {i j k} (hi : i ≤ k) (hj : j ≤ k) :
    SchwartzMap.seminorm ℝ i j ≤ size (E := E) (F := F) k :=
  Finset.le_sup (f := schwartzSeminormFamily ℝ E F) (b := (i, j)) (Finset.mem_Iic.mpr ⟨hi, hj⟩)

theorem le_size {i j k} (hi : i ≤ k) (hj : j ≤ k) (f : 𝓢(E, F)) (x) :
    ‖x‖^i * ‖iteratedFDeriv ℝ j f x‖ ≤ size k f :=
  (SchwartzMap.le_seminorm ℝ i j f x).trans (seminorm_le_size hi hj f)

theorem norm_le_size (k : ℕ) (f : 𝓢(E, F)) (x) : ‖f x‖ ≤ size k f :=
  (SchwartzMap.norm_le_seminorm ℝ f x).trans (seminorm_le_size k.zero_le k.zero_le f)

theorem one_add_le_size {i j k} (hi : i ≤ k) (hj : j ≤ k) (f : 𝓢(E, F)) (x) :
    (1+‖x‖) ^ i * ‖iteratedFDeriv ℝ j f x‖ ≤ 2 ^ k * size k f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, k)) hi hj f x

theorem size_le {k} {f : 𝓢(E, F)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ≤ k, ∀ j ≤ k, ∀ x, ‖x‖^i * ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    size k f ≤ M := by
  rw [size, Seminorm.finset_sup_apply]
  apply NNReal.coe_le_coe (r₂ := ⟨M, hM⟩) |>.mpr
  refine Finset.sup_le ?_
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := Finset.mem_Iic.mp hij
  exact SchwartzMap.seminorm_le_bound ℝ i j f hM (h i hi j hj)

@[simp] theorem size_eq_zero (k) (f : 𝓢(E, F)) : size k f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    exact norm_le_zero_iff.mp ((norm_le_size k f x).trans h.le)
  · rintro rfl
    exact map_zero _

variable (E F) in
theorem size_withSeminorms : WithSeminorms (size (E := E) (F := F)) := by
  refine (schwartz_withSeminorms ℝ E F).congr ?_ ?_
  · intro k
    exact ⟨Finset.Iic (k, k), 1, by rw [one_smul]; exact fun _ => le_rfl⟩
  · rintro ⟨i, j⟩
    refine ⟨{max i j}, 1, ?_⟩
    rw [one_smul, Finset.sup_singleton]
    exact seminorm_le_size (le_max_left ..) (le_max_right ..)

theorem size_continuous (k) : Continuous (size (E := E) (F := F) k) :=
  (size_withSeminorms E F).continuous_seminorm k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
