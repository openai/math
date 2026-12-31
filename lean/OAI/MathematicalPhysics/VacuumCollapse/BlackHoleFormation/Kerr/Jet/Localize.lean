module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus

/-!
# Localizing a smooth formula

`f.localize g` is composition of a field with an arbitrary formula `g`
in finite-dimensional variables. It agrees locally with the naive
pointwise formula at any point where `f` has a standard limit and `g`
is smooth on a neighborhood of that limit. This can be useful, for instance,
to decouple defining a globally smooth test field from proving smoothness
of its formula on the region of interest.

Construction: multiply by a smooth exhaustion of the open smooth locus,
evaluated at an infinite index.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

open Filter SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exhaust (g : E → F) :
    ∃ G : Hy (E → F), (∀ [UIdx], ContDiff ℝ ∞ G) ∧
      ∀ (p : E) (y : Hy E), (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ g x) →
        Near (𝓝 p) y → Ev (G =ᶠ[𝓝 y] g) := by
  let s := {x | ContDiffAt ℝ ∞ g x}
  obtain ⟨h, hh, hc, hr⟩ := (isOpen_interior (s := s)).exists_contDiff_support_eq (n := ⊤)
  let b : Hy (E → ℝ) := fun x => UIdx.index * h x - 1
  have hb : ∀ [UIdx], ContDiff ℝ ∞ b := fun [_] =>
    (contDiff_const.mul hc).sub contDiff_const
  refine ⟨fun x => Real.smoothTransition (b x) • g x, ?_, ?_⟩
  · intro i
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : h x = 0
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      have hx' : b x < 0 := by simp [b, hx]
      filter_upwards [hb.continuous.continuousAt.eventually (gt_mem_nhds hx')] with y hy
      rw [Real.smoothTransition.zero_of_nonpos hy.le, zero_smul]
    have hx' : x ∈ interior s := hh ▸ hx
    exact (Real.smoothTransition.contDiff.comp hb).contDiffAt.smul (interior_subset hx')
  · intro p y hp hy
    have hm : p ∈ interior s := mem_interior_iff_mem_nhds.mpr hp
    have hp' : 0 < h p :=
      lt_of_le_of_ne (hr ⟨p,rfl⟩).1 (Ne.symm (show p ∈ h.support from hh.symm ▸ hm))
    have ht : Tendsto (fun i : UIdx => @UIdx.index i * h (@y i)) uf atTop :=
      (tendsto_natCast_atTop_atTop.comp (near_atTop.mpr ev_index).tendsto).atTop_mul_pos hp'
        (hy.map hc.continuous.continuousAt).tendsto
    filter_upwards [ht.eventually (eventually_gt_atTop 2)] with i hi
    have hb' : 1 < b y := lt_sub_iff_add_lt.mpr (by rw [one_add_one_eq_two]; exact hi)
    filter_upwards [hb.continuous.continuousAt.eventually (lt_mem_nhds hb')] with x hx
    rw [Real.smoothTransition.one_of_one_le hx.le, one_smul]

public section

variable {z : Zone} (f : Jet z E) (g : E → F)

/-- Composition with localization; arbitrary where the formula lacks regularity. -/
def localize : Jet z F :=
  f.post (exhaust g).choose fun _ => (exhaust g).choose_spec.1.contDiffAt

/-- Local agreement when `g` is smooth near the limit of `f`. -/
theorem localize_eq {p : E} {x : ∀ [UIdx], z.Loc}
    (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (hx : Near (𝓝 p) (f x)) :
    Ev (∀ᶠ y in 𝓝 x, f.localize g y = g (f y)) := by
  filter_upwards [(exhaust g).choose_spec.2 _ _ hg hx] with i hi
  have hc : ContinuousAt f.run x := by
    have h := f.continuousOn.domRestrict.continuousAt (x := x)
    exact h.congr (Eventually.of_forall fun y => f.out_val y)
  exact hc.eventually hi

/-- Chain rule at a regular point. -/
theorem localize_jac {p : E} {x : ∀ [UIdx], z.Loc}
    (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y)
    (hx : Near (𝓝 p) (f x)) :
    Ev ((f.localize g).jac x = (fderiv ℝ g (f x)).comp (f.jac x)) := by
  filter_upwards [(exhaust g).choose_spec.2 _ _ hg hx] with i hi
  let G : E → F := (exhaust g).choose
  have hc : ContDiff ℝ ∞ G := (exhaust g).choose_spec.1
  have hr : Zone.Represents (f.localize g).run (G ∘ f.rep) :=
    ⟨fun y => hc.contDiffAt.comp _ (f.cd y), fun y => congrArg G (f.rep_val y)⟩
  rw [hr.eq_jac, fderiv_comp _ (hc.differentiable (by simp) _)
    ((f.cd x).differentiableAt (by simp)), f.rep_val,
    show fderiv ℝ G (f x) = fderiv ℝ g (f x) from hi.fderiv_eq]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
