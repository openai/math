module

public import OAI.NumberTheory.BSD.C08.Core.Defs
public import OAI.NumberTheory.BSD.C08.Ext.Shadow
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Rot
open Filter Topology AC Bundle

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {G : PhaseGroup} (R : Rot V G)
variable {I : Type} {C X X' : I → A.Bundle}

structure Run (u : Ultrafilter I) (c : I → ℝ) (t : ℝ)
    (P : ∀ i, (C i).Pose (X i)) (P' : ∀ i, (C i).Pose (X' i)) : Prop where
  esc : Tendsto c u atTop
  lo (i : I) : R.Code (C i) (P i).lo
  hi (i : I) : R.Code (C i) (P i).hi
  shadow : Pose.Shadow u P P'
  law : Tendsto (fun i => (X i).law.shift (c i)) u (𝓝 (Law.dirac t))
  put : Tendsto (fun i => ((C i).D.lawOn (P i).lo).put (- c i + t)) u (𝓝 0)

namespace Run
variable {R} {u : Ultrafilter I} {c : I → ℝ} {t : ℝ}
variable {P : ∀ i, (C i).Pose (X i)} {P' : ∀ i, (C i).Pose (X' i)}
variable (h : R.Run u c t P P')
include h

theorem eventually_nonneg : ∀ᶠ i in (u : Filter I), 0 ≤ c i :=
  h.esc.eventually (eventually_ge_atTop 0)

theorem center : R.Run u (fun i => c i - t) 0 P P' where
  esc := by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-t) h.esc
  lo := h.lo
  hi := h.hi
  shadow := h.shadow
  law := by
    have l := (Law.continuous_shift.tendsto _).comp
      (h.law.prodMk_nhds (tendsto_const_nhds (x := -t)))
    simpa only [Function.comp_def, Law.shift, mul_assoc, ← Law.dirac_add,
      add_neg_cancel, ← sub_eq_add_neg] using l
  put := by simpa only [add_zero, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm t] using h.put

theorem tendsto_rank : Tendsto (fun i => (X i).rank) u (𝓝 1) := by
  have m (B : A.Bundle) : B.law.mass = B.rank := B.closed_D.mass_law
  simpa only [Law.mass_shift, m, Law.mass_dirac] using h.law.law_mass

theorem tendsto_mass :
    Tendsto (fun i => (X i).mass + (X i).rank * c i) u (𝓝 t) := by
  have m (B : A.Bundle) : B.law.mass = B.rank := B.closed_D.mass_law
  have d (B : A.Bundle) : B.law.mean = B.mass :=
    B.closed_D.mean_law.trans B.price_top
  simpa only [Law.mean_shift, m, d, Law.mean_dirac] using h.law.law_mean

open HeckeWeil.AR in
theorem tendsto_shadow_rank : Tendsto (fun i => (X' i).rank) u (𝓝 1) := by
  have sub {x y : ∀ i, (C i).Cut} (d : Tendsto (fun i => dist (x i) (y i)) u (𝓝 0)) :
      Tendsto (fun i => len (x i) - len (y i)) u (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun i => ?_) d
    rw [Real.norm_eq_abs, dist_eq_d1]
    exact abs_sub_le_d1 ..
  have t := ((sub h.shadow.hi).sub (sub h.shadow.lo)).add h.tendsto_rank
  rw [sub_zero, zero_add] at t
  refine t.congr (fun i => ?_)
  rw [Pose.len_hi, Pose.len_hi, add_sub_add_comm, add_sub_cancel_right, sub_add_cancel]

end Run
end OAI.NumberTheory.BSD.Rot
