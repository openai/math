module

public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import OAI.NumberTheory.Langlands.Tensor.TensorChange
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.Branching.Flatten

/-! Dilation homogenization via pointwise minimality. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Price

variable {D : Club} {X Y : Type} {p : Price X ℚ}

public theorem active_along {φ : Y → X} {x y : Y} (h : Activates D p (φ x) (φ y)) :
    Activates D (p.along φ) x y := by
  intro _ _ _ ok _ _ _ _ _ _ F _ _ _ _ plays
  rw [along_eval, along_eval, slot, Format.map_prod, Format.map_prod,
    Format.map_single, Format.map_single]
  exact h ok (F.map φ) _ _ plays

private theorem active_scale {x y : X} (h : Activates D p x y) {t : ℝ} (ht : 0 < t) :
    Activates D (p.scale t) x y := by
  intro _ _ _ ok _ _ _ _ _ _ F _ _ _ _ plays
  rw [scale_eval, scale_eval]
  exact mul_le_mul_of_nonneg_left (h ok F _ _ plays) (WithBot.coe_le_coe.mpr ht.le)

open Filter Branching

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [PlacementAPI]

public theorem homogenize (hp : p.MetricLaw .trivial) {y : X}
    (ha : ∀ t : ℝ, 0 < t → Activates D p 0 (t • y)) :
    ∃ q : Price X ℚ, q.MetricLaw .trivial ∧ q.Homogeneous ∧ Activates D q 0 y := by
  let S := {q : Price X ℚ | q.MetricLaw .trivial ∧
    ∀ t : ℝ, 0 < t → Activates D q 0 (t • y)}
  have cl : IsClosed S := by
    apply closed_limits
    intro l _ q tend h
    have ql := Law.limit tend (h.mono fun _ h => h.1.toLaw)
    refine ⟨⟨ql, fun x y => ?_⟩, ?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq
        (tendsto_gap tend ql.toWeakLaw _ _) tendsto_const_nhds
        (h.mono fun _ h => h.1.gap_eq x y)
    · intro t ht _ _ _ ok _ _ _ _ _ _ F _ _ _ _ plays
      exact le_of_tendsto_of_tendsto (tendsto_eval tend ..) (tendsto_eval tend ..)
        (h.mono fun _ h => h.2 t ht ok F _ _ plays)
  obtain ⟨q,-,⟨m,a⟩,mini⟩ := minimal_price cl ⟨hp, ha⟩
  refine ⟨q,m,?_, by simpa using a 1 zero_lt_one⟩
  have small (t : ℝ) (ht : 0 < t) (t1 : t ≤ 1) :
      (q.along (t • ·)).scale t⁻¹ = q := by
    have ti := inv_pos.mpr ht
    have mem : (q.along (t • ·)).scale t⁻¹ ∈ S := by
      refine ⟨⟨(m.along _).scale_trivial ti, fun x y => ?_⟩, fun u hu =>
        active_scale (active_along ?_) ti⟩
      · rw [scale_gap_trivial _ ti, along_gap, m.gap_eq, dist_smul₀,
          Real.norm_of_nonneg ht.le, inv_mul_cancel_left₀ ht.ne']
      · rw [smul_zero, ← mul_smul]
        exact a _ (mul_pos ht hu)
    suffices h : (q.along (t • ·)).scale t⁻¹ ≤ q from h.antisymm (mini mem h)
    refine (radial_le m.toLaw id _ 0 ⟨ht,t1⟩ ?_ ?_).trans_eq q.along_id
    · intro x
      simp [m.gap_eq, norm_smul, abs_of_pos ht]
    · intro x
      rw [m.gap_eq,m.gap_eq,id_eq,dist_zero_left,dist_comm,dist_eq_norm,
        show x - t • x = (1-t) • x by rw [sub_smul,one_smul],
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t1)]
  intro t ht
  rcases le_total t 1 with h|h
  · conv_rhs => rw [← small t ht h, scale_scale, mul_inv_cancel₀ ht.ne', scale_one]
  conv_lhs => rw [← small t⁻¹ (inv_pos.mpr ht) (inv_le_one_of_one_le₀ h)]
  rw [scale_along, along_along, inv_inv,
    show ((t⁻¹ • ·) ∘ (t • ·) : X → X) = id from funext fun x => inv_smul_smul₀ ht.ne' x,
    along_id]

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
