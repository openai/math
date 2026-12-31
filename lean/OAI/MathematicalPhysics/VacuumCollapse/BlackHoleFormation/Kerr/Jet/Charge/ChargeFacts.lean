module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm

/-! Norm-growth facts used in Charge. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge

set_option autoImplicit false

public section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma linear (f : E → F) (h : Linear f) (x : Hy E) :
    ‖f x‖ ≲ ‖x‖ :=
  Rel.norm_map (b := false) (h.toContinuousLinearMap f) (Bound.refl _)

lemma joint (f : E → F → G) (h : Joint f) (x : Hy E) (y : Hy F) :
    ‖f x y‖ ≲ ‖x‖ + ‖y‖ :=
  (linear _ h (x, y)).trans (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))))

lemma bilinear (f : E → F → G) (h : Bilinear f) (x : Hy E) (y : Hy F) :
    ‖f x y‖ ≲ ‖x‖ * ‖y‖ :=
  Rel.norm_bilin (b := false) h.toContinuousLinearMap (Bound.refl _)

lemma smooth [ProperSpace E] (f : E → F) (h : ContDiff ℝ ∞ f) (x : Hy E) :
    (‖x‖ ≲ 1) → (‖f x‖ ≲ 1) := by
  simp only [bound_one_iff, abs_norm]
  rintro ⟨C, hC⟩
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) C).exists_bound_of_continuousOn
    h.continuous.continuousOn
  exact ⟨D, hC.mono fun g => hD x (mem_closedBall_zero_iff.mpr g)⟩

end

/-! For arrays, the growth rate can be read off a single component. -/

section

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E]

private theorem arg [Nonempty ι] (f : Hy (ι → E)) :
    ∃ i : ι, Ev (‖f‖ = ‖f i‖) := by
  by_contra! h
  have hall : Ev (∀ i, ‖f‖ ≠ ‖f i‖) :=
    Filter.eventually_all.mpr fun i => ev_not.mpr (h i)
  obtain ⟨w, hw⟩ := hall.exists_point
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
  apply hw i
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ j))) (norm_le_pi_norm f i)

/-- An index witnessing the maximum (standard, depending on the array). -/
noncomputable def idx [Nonempty ι] (f : Hy (ι → E)) : ι := (arg f).choose

lemma pi [Nonempty ι] (f : Hy (ι → E)) :
    Ev (‖f‖ = ‖f (idx f)‖) := (arg f).choose_spec

lemma empty [IsEmpty ι] (f : ι → E) : ‖f‖ = 0 :=
  norm_eq_zero.mpr (Subsingleton.elim ..)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Charge
