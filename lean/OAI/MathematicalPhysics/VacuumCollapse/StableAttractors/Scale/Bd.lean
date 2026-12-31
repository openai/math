module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Supremum and amplitude normalization

An upper power bound everywhere also holds on the sup.
A convenient amplitude to normalize by is one plus the sup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd

set_option autoImplicit false

public section

variable {K : Scale} {b : ℝ} {I E : Type*} [Nonempty I] [SeminormedAddCommGroup E] {f : ℋ (I → E)}

theorem iSup_norm (h : ∀ i : ℋ I, K.Bd b (f i)) :
    K.Bd b (⨆ i, ‖f i‖) ∧ Ev (∀ i, ‖f i‖ ≤ ⨆ j, ‖f j‖) := /-impl-/ by
  have H := Bd.uniform (p := fun _ => True) (fun i _ => h i)
  have low : Ev (∀ i, ‖f i‖ ≤ ⨆ j, ‖f j‖) := by
    obtain ⟨r, hr⟩ := exists_gt b
    evt [H r hr] with hr
    exact le_ciSup ⟨_, Set.forall_mem_range.mpr fun i => hr i trivial⟩
  refine ⟨fun r hr => ?_, low⟩
  evt [H r hr, low] with hr hlo
  rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hlo Classical.ofNonempty))]
  exact ciSup_le fun i => hr i trivial

/-- One plus the sup has an exact power size; we can replace an
initial growth bound by that exponent. -/
theorem breadth (h : ∀ i : ℋ I, K.Bd b (f i)) :
    ∃ s, 0 ≤ s ∧ s ≤ max 0 b ∧ K.Mag s (1 + ⨆ i, ‖f i‖) ∧ ∀ i : ℋ I, K.Bd s (f i) := /-impl-/ by
  obtain ⟨hb, hle⟩ := Bd.iSup_norm h
  have upper : K.Bd (max 0 b) (1 + ⨆ i, ‖f i‖) :=
    ((K.const_bd _).mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))
  have lower : K.Lo 0 (1 + ⨆ i, ‖f i‖) := by
    apply Lo.of_ge
    evt [hle]
    rw [Real.rpow_zero]
    exact (le_add_of_nonneg_right
      ((norm_nonneg _).trans (hle Classical.ofNonempty))).trans (le_abs_self _)
  obtain ⟨s, hs⟩ := upper.modt.mag lower.not_negl
  refine ⟨s, lower.le hs.bd, hs.lo.le upper, hs, fun i => hs.bd.mono_left ?_⟩
  evt [hle]
  exact (hle i).trans ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd
