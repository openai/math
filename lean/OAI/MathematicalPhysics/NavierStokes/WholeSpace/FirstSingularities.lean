module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.Formulation
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.StableFirstSingularities
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.JointFirstSingularities
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.ViscosityPreparation
import OAI.MathematicalPhysics.NavierStokes.WholeSpace.SobolevSingularity
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Spectrum

/-!
# Open sets and prescription of first singularities

The events are pairs in physical space-time. The balls range over
all weakly divergence-free data in the indicated spaces. The bounded
and strong solutions are maximal for the pointwise Duhamel equation.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Set _root_.MeasureTheory
open Analysis.VectorCalculus Analysis.Fourier.RealSobolev Analysis.Fourier.WeightedSobolev
open scoped ContDiff ENNReal

/-- At each positive viscosity there are full solenoidal balls in H³ and
L∞ with the same smooth compactly supported center. Every datum in
either ball has a unique first singular site and obeys the same Type I
bound. On the L∞ ball the time and site are Hölder functions of the datum. -/
theorem open_sets_of_first_singularities (ν : ℝ) (hν : 0 < ν) (N : ℕ) :
    ∃ (a : Space → Space) (a₃ : H3) (aSup : BoundedVelocity),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree a ∧
      VanishingMoments N a ∧ a₃.1 =ᵐ[volume] a ∧ aSup =ᵐ[volume] a ∧
      ∃ C > (0 : ℝ),
        (∃ r > 0, ∀ f ∈ h3Ball a₃ r, ∃ e, StrongBreakdown ν C f e) ∧
        ∃ r > 0, ∃ event : BoundedVelocity → Event,
          (∀ f ∈ supBall aSup r, MildBreakdown ν C f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ supBall aSup r, ∀ g ∈ supBall aSup r,
            dist (event f) (event g) ≤ L * dist f g ^ α := by
  obtain ⟨a, a₃, aSup, _, sa, ca, da, ma, h₃, hSup, _, C, hC,
    ⟨r, hr, e, he, _⟩, bSup, _⟩ := stable_first_singularities ν hν N
  exact ⟨a, a₃, aSup, sa, ca, da, ma, h₃, hSup, C, hC,
    ⟨r, hr, fun f hf => ⟨e f, he f hf⟩⟩, bSup⟩

/-- One full ball works across K and G. At viscosities in K the first
singular events vary jointly continuously and approximate the prescribed
events. The center hits the finite list exactly. At viscosities in G every
datum in the same ball evolves globally. -/
theorem prescribe_first_singularities
    {K : Set ℝ} (hc : IsCompact K) (hne : K.Nonempty) (hpos : K ⊆ Ioi 0)
    (F : Finset K) (target : C(K, Event)) (ht : ∀ ν, 0 < (target ν).1)
    {G : Set ℝ} (hG : IsClosed G) (haway : ∃ g > 0, G ⊆ Ici g) (hd : Disjoint G K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Space → Space) (a₃ : H3), ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      DivergenceFree a ∧ a₃.1 =ᵐ[volume] a ∧
      ∃ r > 0, ∃ event : H3 × K → Event,
        ContinuousOn event (h3Ball a₃ r ×ˢ univ) ∧
        (∃ C > 0, ∀ f ∈ h3Ball a₃ r, ∀ ν : K, StrongBreakdown ν C f (event (f, ν))) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ ν : K,
          Real.sqrt |(event (f, ν)).1 - (target ν).1| +
            ‖(event (f, ν)).2 - (target ν).2‖ < ε) ∧
        (∀ ν ∈ F, event (a₃, ν) = target ν) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ ν ∈ G, GlobalStrongSolution ν f) := by
  let _ := isCompact_iff_compactSpace.mp hc
  obtain ⟨χ⟩ := ViscosityControl.Dyadic.inhabited
  obtain ⟨a, a₃, ha, hc', da, _, ea, r, hr, event, _, _, cont, first, closeEvents, hits, _, evolves⟩ :=
    prescribe_first_singularities_holder hne hpos F target ht hG haway hd hε
      0 ⟨χ.symbol, χ.smooth, χ.annular, χ.partition⟩ ⊤ (by simp) 1 zero_lt_one 0 0
  exact ⟨a, a₃, ha, hc', da, ea, r, hr, fun x => event x.1 x.2, cont, first, closeEvents, hits, evolves⟩

/-- A single ray through a nonzero test field hits the prescribed singular
events at the amplitudes in B. Breakdown at those amplitudes and global
existence at the amplitudes in G persist throughout a neighborhood of
the test field. Both assertions concern the unforced equation at viscosity one. -/
theorem alternate_on_ray
    (B G : Set ℝ) (hB : B.Finite) (hG : G.Finite)
    (hp : B ⊆ Ioi 0) (hp' : G ⊆ Ioi 0) (hd : Disjoint G B)
    (target : B → Event) (ht : ∀ α, 0 < (target α).1) :
    ∃ (a : Space → Space) (a₃ : H3), a₃.1 ≠ 0 ∧
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree a ∧ a₃.1 =ᵐ[volume] a ∧
      ∃ r > 0, ∃ C > 0,
        (∀ α : B,
          ∃ u : H3, u.1 = α.val • a₃.1 ∧ StrongBreakdown 1 C u (target α)) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ α ∈ B,
          ∃ u : H3, u.1 = α • f.1 ∧ ∃ e, StrongBreakdown 1 C u e) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ α ∈ G,
          ∃ u : H3, u.1 = α • f.1 ∧ GlobalStrongSolution 1 u) := by
  obtain ⟨a, hn, ha, r, hr, C, hC, hit, breakdown, evolves⟩ :=
    ViscosityControl.ray_alternation B G hB hG hp hp' hd target ht
  let i := physicalIsometry 3 3
  have scaled {f : Sobolev 3 Space} (hf : Solenoidal f) (α : ℝ) :
      Solenoidal (α • f : Sobolev 3 Space) :=
    (hf.smul α).congr (Filter.Eventually.of_forall fun x =>
      (HartleySpace.smul_apply (w := .polynomial 3) (show 2 ≤ 3 by decide) α f x).symm)
  have scale (α : ℝ) (f : Sobolev 3 Space) : (i (α • f)).1 = α • (i f).1 :=
    map_smul HartleySpace.toL2 _ _
  refine ⟨a, i a, (physicalIsometry_val_eq_zero a).not.mpr hn, ha.smooth, ha.compact,
    (divergenceFree_iff _).mpr ha.solenoidal, physicalIsometry_ae _, r, hr, C, hC, ?_, ?_, ?_⟩
  · intro α
    refine ⟨_, scale α.val a, ?_⟩
    have h := hit α
    exact strong_breakdown one_pos (scaled ha.solenoidal _)
      ⟨h.life, h.singular_iff, h.toEnvelope⟩
  · intro f hf α hα
    obtain ⟨e, h⟩ := breakdown _ (mem_sigmaBall hf) α hα
    rw [← i.apply_symm_apply f]
    refine ⟨_, scale α (i.symm f), e, ?_⟩
    exact strong_breakdown one_pos (scaled (mem_sigmaBall hf).1 _)
      ⟨h.life, h.singular_iff, h.toEnvelope⟩
  · intro f hf α hα
    rw [← i.apply_symm_apply f]
    refine ⟨_, scale α (i.symm f), ?_⟩
    exact global_strong_solution one_pos (scaled (mem_sigmaBall hf).1 _) (evolves _ (mem_sigmaBall hf) α hα)

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
