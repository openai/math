module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.SeparatedPeriods
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.DistantBalls
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Interior estimates can use distance to a periodic family of centers

At most one translated center can be within twice the cap of the observation
point. We charge the balls at every other center to a single integrable
kernel. On the complement we use the original one-center tail bound.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open Set
open scoped FastVector

open _root_.MeasureTheory Metric
open scoped Function

namespace Radius

variable (r : Radius) {Γ : AddSubgroup R3} (sep : Separated Γ (4 * r.cap))

namespace Repeated

/-- Center of a translated spike in the convolution variable. -/
def offset (x g : R3) := x - r.center - g

theorem offset_sub (x z g : R3) :
    offset r x g - z = (x - z - g) - r.center := by unfold offset; abel

include sep

theorem half_gap : Separated Γ (2 * r.cap) := sep.mono (by linarith [r.cap_pos])

theorem one_near (x) : ∃ g : Γ, ∀ k : Γ, k ≠ g → 2 * r.cap ≤ ‖offset r x k‖ := by
  by_cases h : ∃ g : Γ, ‖offset r x g‖ < 2 * r.cap
  · obtain ⟨g, hg⟩ := h
    refine ⟨g, fun k ne => le_of_not_gt fun lt => ne (sep.eq_of_near (x := x - r.center) ?_)⟩
    exact (add_lt_add lt hg).trans_eq (by ring)
  · exact ⟨0, fun k _ => le_of_not_gt (fun lt => h ⟨k, lt⟩)⟩

theorem spike_disjoint (x : R3) :
    Pairwise (Disjoint on fun g : Γ => ball (offset r x g) r.cap) := by
  intro g k ne
  apply Set.disjoint_left.mpr
  intro z hg hk
  rw [mem_ball', dist_eq_norm, offset, sub_right_comm (x - r.center)] at hg hk
  apply ne
  exact (half_gap r sep).eq_of_near ((add_lt_add hg hk).trans_eq (two_mul _).symm)

theorem spike_weight {x z : R3} (g : Γ) (h : z ∈ ball (offset r x g) r.cap) :
    ‖offset r x g - z‖ ≤ r.repeated Γ (x - z) := by
  rw [mem_ball', dist_eq_norm] at h
  rw [offset_sub] at h ⊢
  rw [← r.repeated_sub (half_gap r sep) (x - z) g]
  exact r.repeated_ge_dist (half_gap r sep) h.le

omit sep in
def others (x : R3) (g : Γ) :=
  ⋃ k : {k : Γ // k ≠ g}, ball (offset r x (k.val : R3)) r.cap

theorem outside {x z} {g : Γ} (h : z ∉ others r x g) :
    r.repeated Γ (x - z) = r (x - g - z) := by
  rw [sub_right_comm x (g : R3) z]
  refine le_antisymm (r.repeated_le (half_gap r sep) _ _) (r.le_repeated _ fun k => ?_)
  rcases eq_or_ne k g with rfl | ne
  · exact le_rfl
  apply (r.le_cap _).trans
  apply le_of_not_gt
  intro small
  apply h
  apply mem_iUnion.mpr
  refine ⟨⟨k, ne⟩, ?_⟩
  rw [mem_ball', dist_eq_norm, offset_sub]
  exact (r.norm_le_of_lt_cap small).trans_lt small

end Repeated

open Repeated

theorem repeated_tail (sep : Separated Γ (4 * r.cap)) : TailBound (r.repeated Γ) := by
  intro x E _ _ S B f hS hx hB h
  by_cases hf : Integrable f
  case neg =>
    rw [integral_undef hf, norm_zero]
    positivity [mass_pos]
  obtain ⟨g, hg⟩ := one_near r sep x
  let U := others r x g
  have hm : MeasurableSet U := (isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have hi : ‖∫ z in U, f z‖ ≤ 16384 * B * mass := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_density hS]
    exact DistantBalls.union_le ((spike_disjoint r sep x).comp_of_injective Subtype.val_injective)
      (fun _ => isOpen_ball) (fun _ => nonempty_ball.mpr r.cap_pos)
      hf.norm (integrable_density hS) (density_nonneg hS.le) (by positivity)
      (fun k => DistantBalls.compare r.cap_pos hS hB
        ⟨r.repeated_pos _ _, r.repeated_le_cap _ _⟩ (hg k.val k.property) hf.norm h
        (fun _ => spike_weight r sep k.val))
  have hc : ‖∫ z in Uᶜ, f z‖ ≤ 1024 * B * (2 * mass) := by
    rw [← integral_indicator hm.compl]
    have le := r.repeated_le (half_gap r sep) x g
    refine test_tail r (x - g) hS (hx.trans le) hB (fun z => ?_)
    by_cases hz : z ∈ Uᶜ
    · rw [indicator_of_mem hz, ← outside r sep hz]
      exact (h z).trans (by gcongr <;> positivity [r.repeated_pos Γ x, r.repeated_pos Γ (x - z)])
    · rw [indicator_of_notMem hz, norm_zero]
      positivity
  rw [← integral_add_compl hm hf]
  exact (norm_add_le _ _).trans ((add_le_add hi hc).trans (by pay [hB, mass_pos]))

/-- The periodic radius has the same analytic properties as the original radius. -/
def repeatedWeight (sep : Separated Γ (4 * r.cap)) : SpatialWeight where
  toFun := r.repeated Γ
  center := r.center
  cap := r.cap
  pos := r.repeated_pos _
  center_le := r.repeated_center_le (half_gap r sep)
  le_cap := r.repeated_le_cap _
  triangle := r.repeated_triangle (half_gap r sep)
  tail := r.repeated_tail sep

end Radius

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
