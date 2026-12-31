module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RobustSingular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec.Bound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Core bound in aligned coordinates

[V] L1. Provides value and distance-weighted derivative bounds on
the monad of a vertex, for eventual use in `MetricContrast`. Use the
K1.4 expansions (via `Spec.bound`) in axis coordinates, then pull
back through `localize`; the axis-coordinate radius controls
distance to the spine.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

open scoped Accelerate

open scoped Dominance

open ER Robust Corner Filter Topology

theorem path_dom {ax : Axis} {G} {t : ℝ} (ha : ax.GoodAt G t)
    {x : ℋ Pt} (ht : Cv (x 0) t) :
    ordinary.Dom (X.tail x - ax.path (x 0)) (rad (ax.localize x)) := /-impl-/ by
  have htail : ordinary.Dom (X.tail (ax.localize x)) (rad (ax.localize x)) := by
    have h : Ev (‖X.tail (ax.localize x)‖ ≤ rad (ax.localize x)) := Ev.all (norm_le_len _)
    dominance only [h]
  have hmv := (ht.post ha.frame_reg.continuousAt).dom.mv htail
  simp only [one_mul] at hmv
  refine hmv.congr ?_
  evt [ht.ev ha.near] with ha
  have h := congrArg X.tail ha.lab_localize
  rw [Axis.lab, X.tail_cons] at h
  exact eq_sub_of_add_eq' h

theorem Spec.core_bound
    {K : Scale} {U : Set Pt} {ax : Axis} {base : TenF} {g : ℋ TenF} {F : ℋ Series}
    {beam : ScalF → CTenF → Pt → Prop} {t : ℝ}
    (hs : Spec K U ax base g F beam)
    (hx : X.cons t 0 ∈ interior U) (ha : ax.GoodAt (tensor base) t)
    {x : ℋ Pt} (h : Cv x (ax.pos t)) :
    K.Bd (-1/4) (g x - base x) ∧
    K.Bd (-1/4) (wrad K.val ax.path x • (fderiv ℝ g x - fderiv ℝ base x)) := /-impl-/ by
  have ha' : ax.GoodAt (tensor base) (ax.pos t 0) := ha
  let y : ℋ Pt := ax.localize x
  have hu := ha'.localize_reg
  have hy : Cv y (X.cons t 0) := by rw [← ax.localize_pos]; exact h.post hu.continuousAt
  have hyU := hy.ev (isOpen_interior.mem_nhds hx)
  have ht : Cv (x 0) t := tendsto_pi_nhds.mp h 0
  have hev := ht.ev ha.near
  have he : Ev (ax.lab y = x) := hev.mono fun ha => ha.lab_localize
  have hr : ordinary.Dom (rad y) 1 :=
    (hy.post (continuous_len.comp X.continuous_tail).continuousAt).dom
  have hr0 : Ev (0 ≤ rad y) := Ev.all (len_nonneg _)
  obtain ⟨hs₀, hs₁⟩ := hs.bound y hyU hr
  constructor
  · apply Scale.Bd.congr (x := ((g - base) ∘ ax.lab) y)
    · have := hs₀.val
      unfold a at this
      dominance only [this, hr0]
    · exact he.mono fun e => congrArg (g - base) e
  -- Derivative estimate: compose back through localize.
  let b : ℋ TenF := (g - base) ∘ ax.lab
  let m : ℋ ℝ := a K.val / (rad y + K.val⁻¹)
  have hd : K.g.Dom (fderiv ℝ g x - fderiv ℝ base x) m := by
    have hb : K.g.Dom (fderiv ℝ b y) m := .fderiv_of_pd fun i => (hs₁ i).val
    have hcomp := hb.clm_comp (.of_ordinary (h.post (hu.continuousAt_fderiv (by simp))).dom)
    simp only [mul_one] at hcomp
    refine hcomp.congr ?_
    evt [hev, he, hs.metric y (hyU.mono (fun hx => interior_subset hx)), hs₀.uc 1 le_top]
      with ha he hg hs
    rw [he] at hg
    have hg := hg.diff le_top
    have hb : DifferentiableAt ℝ b (ax.localize x) := hs.diff le_rfl
    have hu := ha.localize_reg.diff le_top
    have e : b ∘ ax.localize =ᶠ[𝓝 x] g - base := by
      filter_upwards [((continuous_apply 0).continuousAt (x := x)).eventually ha.near] with z hz
      exact congrArg (g - base) hz.lab_localize
    have hf : DifferentiableAt ℝ base x := by
      simpa using hg.sub ((hb.comp x hu).congr_of_eventuallyEq e.symm)
    exact (fderiv_comp x hb hu).symm.trans (e.fderiv_eq.trans (fderiv_sub hg hf))
  -- The soft distance is controlled by the axis-coordinate radius plus k⁻¹.
  have hw : ordinary.Dom (wrad K.val ax.path x) (rad y + K.val⁻¹) := by
    change ordinary.Dom (K.val⁻¹ + ‖X.tail x - ax.path (x 0)‖) _
    have hr₁ : ordinary.Dom (X.tail x - ax.path (x 0)) (rad y) := path_dom ha ht
    dominance only [hr₁, hr0]
  unfold m a at hd
  dominance only [hd, hw]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
