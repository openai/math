module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Differentiating integrals on discs

Disc-wise versions of the arc results. Like for arcs,
integrability can be checked pointwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

variable [Zoom]

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {x : X} {D : Set X}

theorem NearZ.line_arc (hx : NearZ x D) (v : X) :
    ∃ (g : K → X) (r : K), Arc g ∧ Set.MapsTo g delta D ∧
      ∀ t : K, g (t*r) = x + t • v := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := exists_price v
  let c := mon (p-q)
  have hc : Price p (c • v) := by
    simpa only [sub_add_cancel] using (Price.mon (p-q)).smul hq
  refine ⟨fun t => x + t • c • v, c⁻¹, .add (.const _) (.smul .id (.const _)), ?_, ?_⟩
  · intro t ht
    apply hp
    rw [mem_disc, add_sub_cancel_left]
    simpa only [zero_add] using (mem_delta.mp ht).smul_price hc
  · intro t
    simp only [mul_smul, inv_smul_smul₀ (show c ≠ 0 from (mon_pos _).ne')]

variable [IntegrationTheory] {α R : Type} [Reps α R]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {μ : MeasureZ α} {f : X → α → B}

theorem hasDifZ_integralZ_hol [μ.Local] [μ.Exhaust]
    (hf : ∀ a ∈ μ.set, Hol (fun y => f y a) D)
    (hi : ∀ y ∈ D, IntegrableZ (f y) μ) (hx : NearZ x D) (v : X) :
    HasDifZ (fun y => integralZ μ (f y)) x v (∫ᶻ a, difZ (fun y => f y a) x v ∂μ) := by
  obtain ⟨g,r,hg,hm,he⟩ := hx.line_arc v
  have h := hasDifZ_integralZ_arc (f := fun t => f (g t)) r
    (fun a ha => hf a ha hg hm) (fun t ht => hi _ (hm ht)) zero_mem_delta
  refine (h.congr_line (Filter.Eventually.of_forall ?_)).congr_value (integralZ_congr' ?_)
  · simp only [zero_add, smul_eq_mul, he, implies_true]
  · intro a _
    refine difZ_congr_line (Filter.Eventually.of_forall ?_)
    simp only [zero_add, smul_eq_mul, he, implies_true]

theorem integrableZ_difZ_hol [μ.Exhaust]
    (hf : ∀ a ∈ μ.set, Hol (fun y => f y a) D)
    (hi : ∀ y ∈ D, IntegrableZ (f y) μ) (hx : NearZ x D) (v : X) :
    IntegrableZ (fun a => difZ (fun y => f y a) x v) μ := by
  obtain ⟨g,r,hg,hm,he⟩ := hx.line_arc v
  exact (integrableZ_difZ_arc (f := fun t => f (g t)) r
    (fun a ha => hf a ha hg hm) (fun t ht => hi _ (hm ht)) zero_mem_delta).congr
      (fun _ _ => difZ_congr_line (Filter.Eventually.of_forall (by simp [he])))

theorem hasDifZ_integralZ_finite_hol [μ.Finite]
    (hf : ∀ a ∈ μ.set, Hol (fun y => f y a) D)
    (hi : ∀ y ∈ D, LiftsOn (f y) μ.set) (hx : NearZ x D) (v : X) :
    HasDifZ (fun y => integralZ μ (f y)) x v (∫ᶻ a, difZ (fun y => f y a) x v ∂μ) :=
  hasDifZ_integralZ_hol hf (fun y hy => (hi y hy).integrableZ) hx v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
