module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.BridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Basic

/-!
# Allowing no cap in low and high arguments

Approximation in cap-supported spaces (keeping the bounds for all inputs wherever
the original contracts have them).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

public section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {α : ℝ} {p : ℕ}

theorem twistApprox_cap_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hα : IsCut α) (hp : 0 < p) (z : Circle) :
    TwistApprox p z (fun k => capG α (cdGauge (E := E) k)) := by
  rcases hα with h|hfull
  · exact twistApprox_cap h hp z
  refine ⟨fun k => capG_valid (cdGauge_valid k), ?_⟩
  intro k u _ hm ε he
  refine ⟨0, .zero, fun _ l => ⟨_, (capG_valid (cdGauge_valid l)).zero⟩, fun i => ?_⟩
  obtain ⟨_, hc, hi⟩ := hm i
  rw [hc.eq_zero_full hfull hi.isCd.at_zero, Pi.zero_apply, sub_self]
  exact (capG_valid (cdGauge_valid k)).zero_of_nonneg he.le

theorem twistApprox_ctrl_cut {c : Mode} (hα : IsCut c.α) (hp : 0 < p) (z : Circle) :
    TwistApprox p z (ctrlC c) :=
  (twistApprox_seed hp z c).prod ((twistApprox_cap_cut hα hp z).prod (twistApprox_cd hp z))

theorem twistApprox_force_cut {c : Mode} (hα : IsCut c.α) (hp : 0 < p) (z : Circle) :
    TwistApprox p z (forceC c) :=
  (twistApprox_cd hp z).prod (twistApprox_cap_cut hα hp z)

namespace Cap.HighAPI

theorem pipe_cut [HighAPI] (hα : IsCut α) : ∃ P, Pipe α P := by
  rcases hα with h|hfull
  · exact pipe h
  obtain ⟨P, h⟩ := pipe (α := 1/2) (by constructor <;> norm_num)
  refine ⟨P, { h with cap := ?_ }⟩
  intro f hf hc
  rw [hc.eq_zero_full hfull hf.at_zero, map_zero]
  exact .zero

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem buffer_cut [HighAPI] [FiniteDimensional ℝ E] (hα : IsCut α) :
    ∃ S, Buffer (E := E) α S := by
  rcases hα with h|hfull
  · exact buffer E h
  obtain ⟨S, h⟩ := buffer E (α := 1/2) (by constructor <;> norm_num)
  refine ⟨S, { h with cap := ?_ }⟩
  intro _ f hf hc
  rw [hc.eq_zero_full hfull hf.at_zero, map_zero]
  exact .zero

local notation:max "ℋ " s:max => loc (n := 4) (Micro.sob s)

theorem screen_cut [HighAPI] [FiniteDimensional ℝ E] (hα : IsCut α) (levels : Finset ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ d : Screen E, d.Good α ∧
      ∀ s ∈ levels, ∀ ⦃f : V 4 → E⦄ ⦃r⦄, Cap α f → ℋ s f r →
        ℋ s (d.filter f) (C * r) ∧ ℋ (s-1) (f - d.filter f) (ε * r) := by
  rcases hα with h|hfull
  · exact screen E (.inr h) levels
  refine ⟨1, one_pos, fun _ he => ⟨⟨0, 0, 0⟩, ?_, ?_⟩⟩
  · refine ⟨fun _ _ => rfl, fun _ _ => (map_zero _).symm,
      fun _ => ⟨0, ((loc_valid _).op (Gauge.pi_valid fun _ => Gauge.ofNorm_valid)).zero⟩,
      fun _ => ⟨0, ((Gauge.pi_valid fun _ => Gauge.ofNorm_valid).op (cdGauge_valid _)).zero⟩,
      fun _ => IsCd.zero, fun _ => Cap.zero, ⟨0, fun _ _ _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  · intro s _ f r hc hf
    rw [hc.eq_zero_full hfull hf.at_zero, map_zero, sub_self, one_mul]
    have hr := (loc_valid _).nonneg hf
    exact ⟨(loc_valid _).zero_of_nonneg hr,
      (loc_valid _).zero_of_nonneg (mul_nonneg he.le hr)⟩

end Cap.HighAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
