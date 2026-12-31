module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

-- internal

/-!
# Jet convergence for integrals

Convergence in smooth jets, integrated over compact auxiliary parameters.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory Function

variable {E P F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {S : Set P}

/-- Jet convergence integrated with respect to a fixed compactly supported
measure. It suffices to have joint jet convergence on the compact set `S`. -/
theorem cvJet_integral_compact {κ : Type} [Axes P κ] {μ : Measure P} [IsFiniteMeasure μ]
    {f : ℋ (E → P → F)} {f₀ : E → P → F} {x : ℋ E} {x₀ : E}
    (hs : IsCompact S) (hμ : ∀ᵐ p ∂μ, p ∈ S)
    (h : ∀ p₀ ∈ S, ∀ p : ℋ P, Ev (p ∈ S) → Cv p p₀ →
      CvJet k (uncurry f) (x, p) (uncurry f₀) (x₀, p₀)) :
    Ev (Integrable (f x) μ) ∧
    CvJet k (fun y => ∫ p, f y p ∂μ) x (fun y => ∫ p, f₀ y p ∂μ) x₀ := /-impl-/ by
  have reg : ∀ p₀ ∈ S, CAt k (uncurry f₀) (x₀, p₀) :=
    fun p₀ hp => (h p₀ hp p₀ (Ev.all hp) cv_const).reg
  have j := intJet_compact_measure hs hμ reg
  have jets (n : ℕ) (hn : n ≤ k) : Ev (IntJet n μ f x) := by
    have a : Ev (∀ p ∈ S, CAt n (uncurry f) (x, p)) := by
      refine Ev.forall_imp.mpr fun p hp => ?_
      obtain ⟨p₀, u, e⟩ := exists_cv_mem hs hp
      exact (h p₀ u p hp e).uc n hn
    exact a.mono fun u => intJet_compact_measure hs hμ u
  refine ⟨(jets 0 bot_le).mono fun j => j.int [] le_rfl,
    fun n hn => (jets n hn).mono IntJet.reg, j.reg, fun w le => ?_⟩
  rw [j.pds w le]
  refine Cv.congr_ev ?_ ((jets _ le).mono fun j => (j.pds w le_rfl).symm)
  refine cv_integral_finite_of_close hμ ((jets _ le).mono fun j => j.int w le_rfl)
    (j.int w le) fun p hp => ?_
  obtain ⟨p₀, u, e⟩ := exists_cv_mem hs hp
  have a := h p₀ u p hp e
  have b := CvJet.fixed (reg p₀ u) (cv_const.prodMk_nhds e)
  let v : List (ι ⊕ κ) := w.map Sum.inl
  have lv : v.length ≤ k := by simpa [v]
  rw [← sub_self (pds v (uncurry f₀) (x₀, p₀))]
  refine Cv.congr_ev ((a.cv v lv).sub (b.cv v lv)) ?_
  evt [a.uc _ le, b.uc _ le] with a b
  exact congrArg₂ (· - ·) (pds_left w a).symm (pds_left w b).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
