module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.Formulation
import OAI.Analysis.Fourier.RealSobolev.UniformDistance
import OAI.MathematicalPhysics.NavierStokes.WholeSpace.CriticalKernel
import OAI.MathematicalPhysics.NavierStokes.WholeSpace.SobolevSingularity
import OAI.MathematicalPhysics.NavierStokes.StableCascade.StableFirstSingularities

/-!
# Stable first singularities at any positive viscosity

This includes the critical-space corollary with the same center as the
H³ and L∞ balls. The support and moment conditions are imposed only
on the center.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Set _root_.MeasureTheory Analysis.Fourier.RealSobolev
open scoped ContDiff

/-- Full solenoidal balls in H³, L∞ and L³ with a common smooth center.
The singular event is Hölder continuous on each ball, in uniform
distance on the first two and in L³ distance on the third. -/
theorem stable_first_singularities (ν : ℝ) (hν : 0 < ν) (N : ℕ) :
    ∃ (a : Space → Space) (a₃ : H3) (aSup : BoundedVelocity) (aCrit : CriticalVelocity),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree a ∧
      VanishingMoments N a ∧ a₃.1 =ᵐ[volume] a ∧ aSup =ᵐ[volume] a ∧ aCrit =ᵐ[volume] a ∧
      ∃ C > (0 : ℝ),
        (∃ r > 0, ∃ event : H3 → Event, (∀ f ∈ h3Ball a₃ r, StrongBreakdown ν C f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ h3Ball a₃ r, ∀ g ∈ h3Ball a₃ r,
            dist (event f) (event g) ≤
              L * (eLpNorm (fun x => f.1 x - g.1 x) ⊤ volume).toReal ^ α) ∧
        (∃ r > 0, ∃ event : BoundedVelocity → Event,
          (∀ f ∈ supBall aSup r, MildBreakdown ν C f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ supBall aSup r, ∀ g ∈ supBall aSup r,
            dist (event f) (event g) ≤ L * dist f g ^ α) ∧
        ∃ C' > (0 : ℝ), ∃ r > 0, ∃ event : CriticalVelocity → Event,
          (∀ f ∈ criticalBall aCrit r, CriticalBreakdown ν C' f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ criticalBall aCrit r, ∀ g ∈ criticalBall aCrit r,
            dist (event f) (event g) ≤ L * dist f g ^ α := by
  obtain ⟨a, b, c, da, sa, ca, ma, ab, ac, C, hC, h₃, hs, hc⟩ :=
    StableCascade.stable_first_singularities ν hν N
  let i := physicalIsometry 3 3
  refine ⟨a, i a, b, c, sa, ca, (divergenceFree_iff _).mpr da, ma,
    physicalIsometry_ae _, ab, ac, C, hC, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, e, he, α, hα, L, hL, hh⟩ := h₃
    refine ⟨r, hr, fun f => e (i.symm f), ?_, α, hα, L, hL, ?_⟩
    · intro f hf
      obtain ⟨f, rfl⟩ := i.surjective f
      obtain ⟨df, nf⟩ := mem_h3Ball_iff.mp hf
      simpa only [i.symm_apply_apply] using strong_breakdown hν df (he f df nf)
    · intro f hf g hg
      obtain ⟨f, rfl⟩ := i.surjective f
      obtain ⟨g, rfl⟩ := i.surjective g
      obtain ⟨df, nf⟩ := mem_h3Ball_iff.mp hf
      obtain ⟨dg, ng⟩ := mem_h3Ball_iff.mp hg
      simp only [i.symm_apply_apply]
      change _ ≤ L * uniformDistance 3 3 (i f) (i g) ^ α
      rw [uniformDistance_isometry (k := 3) (by decide)]
      exact hh f g df dg nf ng
  · obtain ⟨r, hr, e, he, α, hα, L, hL, hh⟩ := hs
    refine ⟨r, hr, e, ?_, α, hα, L, hL, ?_⟩
    · exact fun f hf => mild_breakdown hν hf.1
        (he _ ((divergenceFree_iff _).mp hf.1) (dist_eq_norm f b ▸ hf.2))
    · intro f hf g hg
      rw [dist_eq_norm f g]
      exact hh f g ((divergenceFree_iff _).mp hf.1) ((divergenceFree_iff _).mp hg.1)
        (dist_eq_norm f b ▸ hf.2) (dist_eq_norm g b ▸ hg.2)
  · obtain ⟨C', hC', r, hr, e, he, α, hα, L, hL, hh⟩ := hc
    refine ⟨C', hC', r, hr, e, ?_, α, hα, L, hL, ?_⟩
    · intro f hf
      obtain ⟨hl, hu, ht, hz, hv⟩ :=
        he f ((divergenceFree_iff _).mp hf.1) (dist_eq_norm f c ▸ hf.2)
      exact ⟨_, _, hl ▸ maximal_critical_evolution hν hf.1, ht, hz, hu, hv⟩
    · intro f hf g hg
      rw [dist_eq_norm f g]
      exact hh f g ((divergenceFree_iff _).mp hf.1) ((divergenceFree_iff _).mp hg.1)
        (dist_eq_norm f c ▸ hf.2) (dist_eq_norm g c ▸ hg.2)

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
