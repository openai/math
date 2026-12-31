module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.Formulation
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.SobolevTrajectory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement

/-!
# First singularities in physical variables

The H³ solution is pointwise equal to the smooth representative
of the mild solution up to its first singular time. Bounds and
blow-up in backward neighborhoods transfer along this restriction.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Analysis.Fourier.RealSobolev Analysis.Fourier.WeightedSobolev Analysis.VectorCalculus
open Set BoundedMild

variable {u v : ℝ → Space → Space} {ν C : ℝ} {e : Event}

theorem IsSingularSite.congr {T : ℝ} {z : Space} (h : IsSingularSite u T z)
    (eq : EqOn u v (Ioo 0 T)) : IsSingularSite v T z := by
  intro r hr B
  obtain ⟨t, ht, hr, x, hx, hb⟩ := h r hr B
  exact ⟨t, ht, hr, x, hx, eq ht ▸ hb⟩

theorem IsFirstSingularity.congr (h : IsFirstSingularity C u e)
    (eq : EqOn u v (Ioo 0 e.1)) : IsFirstSingularity C v e where
  time := h.time
  site := h.site
  unique x :=
    Iff.trans ⟨fun hz => hz.congr eq.symm, fun hz => hz.congr eq⟩ (h.unique x)
  speed t ht x := eq ht ▸ h.speed t ht x

theorem physical_singularity {T : EReal} (h : StableCascade.FirstSingularity C T u e) :
    IsFirstSingularity C u e :=
  ⟨⟨h.envelope.lower, h.envelope.upper⟩, h.envelope.loc, h.unique, h.envelope.speed⟩

theorem mild_breakdown (hν : 0 < ν) {a : BoundedVelocity} (ha : DivergenceFree a)
    (h : StableCascade.FirstSingularity C (lifespan ν a) (velocity ν a) e) :
    MildBreakdown ν C a e := by
  refine ⟨solution ν a, velocity ν a, ?_, physical_singularity h⟩
  rw [← h.lifespan]
  exact maximal_evolution hν ha

theorem strong_breakdown (hν : 0 < ν) {a : Sobolev 3 Space} (ha : Solenoidal a)
    (h : StableCascade.FirstSingularity C (SobolevSolution.lifespan ν 1 a)
      (fun t => SobolevSolution.solution ν 1 a t) e) :
    StrongBreakdown ν C (physicalIsometry 3 3 a) e := by
  have hw := cubicWeight_good
  have he := (lifespan_toLp hw hν a).trans h.lifespan
  refine ⟨a.toLp ⊤, physical_bounded_agreement a, solution ν (a.toLp ⊤),
    velocity ν (a.toLp ⊤), ?_, ?_, (physical_singularity h).congr ?_⟩
  · rw [← he]
    apply maximal_evolution hν
    exact ((divergenceFree_iff _).mpr ha).congr (HartleySpace.toLp_ae hw.1 le_top _).symm
  · rw [← he]
    exact strong_trajectory hν a
  · intro t ht
    have ht' : t < SobolevSolution.lifespan ν 1 a := by
      rw [h.lifespan]
      exact EReal.coe_lt_coe_iff.mpr ht.2
    exact (velocity_toLp hw hν ht.1.le ht').symm

theorem global_strong_solution (hν : 0 < ν) {a : Sobolev 3 Space} (ha : Solenoidal a)
    (h : SobolevSolution.lifespan ν 1 a = ⊤) :
    GlobalStrongSolution ν (physicalIsometry 3 3 a) := by
  have hw := cubicWeight_good
  have m := maximal_evolution (f := a.toLp ⊤) hν
    (((divergenceFree_iff _).mpr ha).congr (HartleySpace.toLp_ae hw.1 le_top _).symm)
  have hc := strong_trajectory hν a
  rw [lifespan_toLp hw hν, h] at m hc
  exact ⟨_, physical_bounded_agreement a, _, _, m, hc⟩

theorem mem_h3Ball_iff {a f : Sobolev 3 Space} {r : ℝ} :
    physicalIsometry 3 3 f ∈ h3Ball (physicalIsometry 3 3 a) r ↔
    Solenoidal f ∧ ‖f - a‖ < r := by
  simp only [h3Ball, mem_ofPred, (physicalIsometry 3 3).dist_eq, dist_eq_norm,
    ← divergenceFree_iff]
  exact and_congr_left' ⟨fun h => h.congr (physicalIsometry_ae f),
    fun h => h.congr (physicalIsometry_ae f).symm⟩

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
