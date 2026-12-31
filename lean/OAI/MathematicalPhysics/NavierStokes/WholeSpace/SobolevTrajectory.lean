module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.KernelEquation
public import OAI.Analysis.Fourier.RealSobolev.Isometry
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison

/-!
# The physical Sobolev trajectory of a mild solution

The Fourier-space and kernel solutions continue together up to their
common maximal time. In physical variables this gives continuity at
zero in the H³ metric and agreement almost everywhere in space at
each time. Weak incompressibility is independent of the representative.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Analysis.VectorCalculus Analysis.Fourier.WeightedSobolev Analysis.Fourier.RealSobolev
open Analysis.NormEstimates BoundedMild
open _root_.MeasureTheory

theorem DivergenceFree.congr {a b : Space → Space} (ha : DivergenceFree a)
    (h : a =ᵐ[volume] b) : DivergenceFree b := by
  refine ⟨ha.1.congr h, fun φ hd hc => Eq.trans ?_ (ha.2 φ hd hc)⟩
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem cubicWeight_good : SobolevSolution.Good (.polynomial 3) :=
  SobolevSolution.good_polynomial (by decide)

theorem physical_bounded_agreement (a : Sobolev 3 Space) :
    (physicalIsometry 3 3 a).1 =ᵐ[volume] a.toLp ⊤ :=
  (physicalIsometry_ae a).trans (HartleySpace.toLp_ae cubicWeight_good.1 le_top _).symm

theorem strong_trajectory {ν : ℝ} (hν : 0 < ν) (a : Sobolev 3 Space) :
    HasStrongTrajectory (physicalIsometry 3 3 a) (lifespan ν (a.toLp ⊤))
      (solution ν (a.toLp ⊤)) := by
  have hw := cubicWeight_good
  rw [lifespan_toLp hw hν]
  have h := SobolevSolution.lwp ℝ hw.1 hν 1
  refine ⟨fun t => physicalIsometry 3 3 (SobolevSolution.solution ν 1 a t), ?_,
    fun b hb => (physicalIsometry 3 3).continuous.comp_continuousOn (h.continuous hb), ?_⟩
  · exact congrArg (physicalIsometry 3 3) (h.solution_zero a)
  · intro t ht hl
    rw [solution_toLp hw hν ht hl]
    exact physical_bounded_agreement _

theorem divergenceFree_physical_iff {k : ℕ} (a : Sobolev k Space) :
    DivergenceFree (physicalIsometry k 3 a).1 ↔ Solenoidal a := by
  rw [← divergenceFree_iff]
  exact ⟨fun h => h.congr (physicalIsometry_ae a),
    fun h => h.congr (physicalIsometry_ae a).symm⟩

/-- Read the endpoint of an Hᵏ evolution in physical variables.
Solenoidality and k ≥ 2 suffice for agreement of the bounded mild and
Sobolev solutions throughout the regular lifespan. -/
theorem reaches_iff {ν b : ℝ} (hν : 0 < ν) (hb : 0 ≤ b)
    {k : ℕ} (hk : 2 ≤ k) {a : Sobolev k Space} (ha : Solenoidal a)
    (y : SobolevVelocity k) :
    Reaches ν b (physicalIsometry k 3 a) y ↔
      b < SobolevSolution.lifespan ν 1 a ∧
      physicalIsometry k 3 (SobolevSolution.solution ν 1 a b) = y := by
  have hw := SobolevSolution.good_polynomial hk
  have agrees (z : Sobolev k Space) :
      (physicalIsometry k 3 z).1 =ᵐ[volume] z.toLp ⊤ :=
    (physicalIsometry_ae z).trans (HartleySpace.toLp_ae hw.1 le_top _).symm
  have hf : DivergenceFree (a.toLp ⊤) :=
    ((divergenceFree_iff _).mpr ha).congr (HartleySpace.toLp_ae hw.1 le_top _).symm
  have m := maximal_evolution hν hf
  constructor
  · rintro ⟨f, T, v, u, ht, e, h, w, _, _, rfl, rep⟩
    have e₀ : f = a.toLp ⊤ := Lp.ext (e.symm.trans (agrees a))
    subst f
    obtain ⟨hlt, eq⟩ := m.maximal b hb v (h.solves b hb ht)
    rw [lifespan_toLp hw hν] at hlt
    refine ⟨hlt, Subtype.ext (Lp.ext ?_)⟩
    have e := rep b ⟨hb, le_rfl⟩
    rw [eq (show b ∈ Set.Icc 0 b from ⟨hb, le_rfl⟩), solution_toLp hw hν hb hlt] at e
    exact (agrees _).trans e.symm
  · rintro ⟨ht, rfl⟩
    have lwp := SobolevSolution.lwp ℝ hw.1 hν 1
    refine ⟨a.toLp ⊤, _, _, _, (lifespan_toLp hw hν a).symm ▸ ht, agrees a, m,
      fun t => physicalIsometry k 3 (SobolevSolution.solution ν 1 a t),
      (physicalIsometry k 3).continuous.comp_continuousOn (lwp.continuous ht),
      congrArg (physicalIsometry k 3) (lwp.solution_zero a), rfl, ?_⟩
    intro t h
    rw [solution_toLp hw hν h.1 ((EReal.coe_le_coe h.2).trans_lt ht)]
    exact agrees _

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
