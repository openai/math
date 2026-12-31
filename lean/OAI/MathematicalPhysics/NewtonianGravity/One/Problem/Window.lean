module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
public import OAI.MathematicalPhysics.NewtonianGravity.One.Late

/-!
# Windows for power-precision prediction

When we do prediction here (the `Here` scenario), we can use the scale `a`
for moderateness, and width `w`, `t`, or any inverse power of `L`,
to apply derivative or inverse predictions from tame evaluations.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Filter
open NC (Late)

variable {P : Problem} {α : Type} {S : Late P.Outer α} {q : α → P.Query}

theorem subscale_L_neg (P : Problem) {x : ℝ} (hx : 0 < x) :
    Subscale P.queries Query.L (fun q => (q.L ^ (-x))⁻¹) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1 / x)
  refine moderate_iff.mpr ⟨n, Eventually.of_forall fun q => ?_⟩
  rw [Real.norm_of_nonneg q.L_pos.le, Real.rpow_neg q.L_pos.le, inv_inv]
  replace hn := (div_le_iff₀' hx).mp hn
  exact (Real.rpow_one _).symm.trans_le <|
    (Real.rpow_le_rpow_of_exponent_le q.one_le_L hn).trans <| by
      rw [Real.rpow_mul_natCast q.L_pos.le]
      exact pow_le_pow_left₀ (Real.rpow_nonneg q.L_pos.le _)
        ((le_abs_self _).trans (abs_le_scaleBar _)) _

theorem subscale_L_w (P : Problem) : Subscale P.queries Query.L (fun q => q.w⁻¹) :=
  P.subscale_L_neg P.margin.pos

theorem subscale_L_t (P : Problem) : Subscale P.queries Query.L (fun q => q.t⁻¹) := by
  growth [P.subscale_L_w, @Query.t_le P, @Query.t_pos P, P.tiny_w]

namespace Here

theorem window_rpow (h : Here S q) {x : ℝ} (hx : 0 < x) :
    PowerWindow S (fun i => (q i).a) (fun i => (q i).L ^ (-x)) := by
  refine ⟨(P.tiny_neg hx).comp_tendsto h.query, ?_,
    h.subscale_L'.trans ((P.subscale_L_neg hx).comp_tendsto h.query)⟩
  have hp (i) : 0 < (q i).L ^ (-x) := Real.rpow_pos_of_pos (q i).L_pos _
  growth [(P.unit_rpow (-x)).comp_tendsto h.query, hp, h.subscale_L]

theorem window_w (h : Here S q) :
    PowerWindow S (fun i => (q i).a) (fun i => (q i).w) :=
  h.window_rpow P.margin.pos

theorem window_t (h : Here S q) :
    PowerWindow S (fun i => (q i).a) (fun i => (q i).t) := by
  refine ⟨P.tiny_t.comp_tendsto h.query, ?_,
    h.subscale_L'.trans (P.subscale_L_t.comp_tendsto h.query)⟩
  growth [P.t_unit.comp_tendsto h.query, fun i => (q i).t_pos, h.subscale_L]

end Here
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
