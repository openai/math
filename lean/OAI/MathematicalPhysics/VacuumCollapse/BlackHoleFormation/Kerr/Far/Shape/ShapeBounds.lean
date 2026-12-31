module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeProjection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Bounds and coercivity for a shape

At a hyperpoint, the two positive quadratic forms (time coefficient and
leading singular radial coefficient) are comparable to the squared norm
of respectively the full field value and the Q projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape

set_option autoImplicit false

public section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : Drum} (s : Shape E) (z : ∀ [UIdx], d.zone.Loc)
variable (u v : Hy E)

lemma pairing : s.g u v ≲ ‖u‖ * ‖v‖ := by
  refine Bound.of_at ‖s.g‖ (.of_forall ?_)
  intro
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_assoc]
  exact s.g.le_opNorm₂ u v

lemma pairing_op (L : Hy (End E)) : s.g u (L v) ≲ ‖u‖ * (‖L‖ * ‖v‖) :=
  (s.pairing u _).trans (Bound.mul .rfl
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm v))))

private lemma op_bound {F : V 3 → End E} (hc : Continuous F) :
    ‖F (ang z)‖ ≲ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_rad_eq 1).exists_bound_of_continuousOn hc.continuousOn
  exact (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (hC _ (rad_ang (d.good.x_lt z.property))))).trans (Bound.const C)

private lemma form_bound {F : V 3 → End E} (hc : Continuous F) :
    s.g u (F (ang z) v) ≲ ‖u‖ * ‖v‖ :=
  (s.pairing_op u v _).trans (by ugrow [op_bound z hc])

lemma form_P :
    s.g u (s.P (ang z) v) ≲ ‖u‖ * ‖v‖ :=
  s.form_bound z u v s.cdP.continuous

lemma form_T :
    s.g u (s.T (ang z) v) ≲ ‖u‖ * ‖v‖ :=
  s.form_bound z u v s.cdT.continuous

lemma bounded_P : ‖s.P (ang z)‖ ≲ 1 := op_bound z s.cdP.continuous

lemma bounded_Q : ‖s.Q (ang z)‖ ≲ 1 := op_bound z s.cdQ.continuous

lemma Q_bound : ‖s.Q (ang z) u‖ ≲ ‖u‖ :=
  (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((s.Q (ang z)).le_opNorm u))).trans (by ugrow [s.bounded_Q z])

variable [FiniteDimensional ℝ E]

private lemma positive_form {F : V 3 → End E} (hc : Continuous F)
    (hpos : ∀ n, rad n = 1 → ∀ v : E, v ≠ 0 → 0 < s.g v (F n v)) :
    s.g u (F (ang z) u) ≐ ‖u‖^2 ∧ Ev (0 ≤ s.g u (F (ang z) u)) := by
  have hc' : Continuous fun p : V 3 × E => s.g p.2 (F p.1 p.2) :=
    (s.g.continuous.comp continuous_snd).clm_apply
      ((hc.comp continuous_fst).clm_apply continuous_snd)
  obtain ⟨c, hc0, hc1⟩ :=
    ((isCompact_rad_eq 1).prod (isCompact_sphere (0:E) 1)).exists_forall_le'
      hc'.continuousOn (a := 0) fun p hp =>
        hpos _ hp.1 _ (ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hp.2]; simp))
  have hle : Ev (c * ‖u‖^2 ≤ s.g u (F (ang z) u)) := by
    apply Ev.of_forall
    intro
    by_cases hu : u = (0:E)
    · simp [hu]
    let v := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hu]
    have huv : ‖u‖ • v = (u:E) := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) _
    have hl := hc1 (ang z, v)
      ⟨rad_ang (d.good.x_lt z.property), mem_sphere_zero_iff_norm.mpr hv⟩
    clear_value v
    conv_rhs => rw [← huv]
    rw [map_smul, map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, mul_comm c]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  ugrow [hle, hc0, s.form_bound z u u hc]

namespace Good

variable {s}

omit [FiniteDimensional ℝ E] in
lemma form_A (hs : s.Good) :
    s.g u (s.A (ang z) v) ≲ ‖s.Q (ang z) u‖ * ‖s.Q (ang z) v‖ :=
  (Bound.of_ev_eq (.of_forall ((hs.loc z).g_A u v))).trans
    (s.form_bound z _ _ s.cdA.continuous)

lemma scale_T (hs : s.Good) :
    s.g u (s.T (ang z) u) ≐ ‖u‖^2 ∧ Ev (0 ≤ s.g u (s.T (ang z) u)) :=
  s.positive_form z u s.cdT.continuous (fun _ hn => (hs.sphere hn).posT)

lemma scale_A (hs : s.Good) :
    s.g u (s.A (ang z) u) ≐ ‖s.Q (ang z) u‖^2 ∧ Ev (0 ≤ s.g u (s.A (ang z) u)) := by
  let F (n : V 3) := s.A n + s.P n
  have hpos : ∀ n, rad n = 1 → ∀ v : E, v ≠ 0 → 0 < s.g v (F n v) := by
    intro n hn v hv
    simpa [F] using (hs.sphere hn).posAP v hv
  have he [UIdx] : s.g u (s.A (ang z) u) =
      s.g (s.Q (ang z) u) (F (ang z) (s.Q (ang z) u)) := by
    dsimp only [F]
    rw [add_apply, (hs.loc z).PQ, add_zero]
    exact (hs.loc z).g_A u u
  simp only [he]
  exact s.positive_form z _ (s.cdA.continuous.add s.cdP.continuous) hpos

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape
