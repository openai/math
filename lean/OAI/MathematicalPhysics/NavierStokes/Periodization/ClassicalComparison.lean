module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.ClassicalProblem
public import OAI.MathematicalPhysics.NavierStokes.Periodization.Statement
import OAI.MathematicalPhysics.NavierStokes.Periodization.TimeDerivative
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.ClassicalComparison

/-! # Comparison on a lattice with compact representatives -/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open _root_.MeasureTheory OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel
open OAI.Analysis.Fourier.WeightedSobolev
open StableCascade PhysicalRecovery BoundedMild
open scoped ContDiff FastLp FastSob

open KernelOperators

variable {Γ : AddSubgroup R3} {ν T T₀ b : ℝ} {a : R3 → R3}
  {u : ℝ → R3 → R3} {p : ℝ → R3 → ℝ}

namespace SolvesPeriodically

variable (h : SolvesPeriodically Γ ν T a u p) (K : CompactCell Γ)
include h K

private lemma rep {t} (ht : t ∈ Icc 0 T) : asLp ⊤ (u t) =ᵐ[volume] u t :=
  K.asLp_rep h.periodic h.cont ht

private lemma path : ClassicalPath ν T (fun t => asLp ⊤ (u t)) := by
  have smooth (t) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (p t) := by
    have c : ContDiff ℝ ∞ (fun x : R3 => (t, x)) := contDiff_const.prodMk contDiff_id
    have mem x : (t, x) ∈ Ioo 0 T ×ˢ (univ : Set R3) := ⟨ht, trivial⟩
    exact ⟨h.smooth.comp_contDiff c mem, h.smooth_p.comp_contDiff c mem⟩
  have per (t) (ht : t ∈ Ioo 0 T) := h.periodic t (Ioo_subset_Icc_self ht)
  refine ⟨K.continuousOn_asLp h.periodic h.cont, fun t ht => ?_, fun t ht => ?_⟩
  · have div : Solenoidal (u t) :=
      (solenoidal_iff_coordDivergence ((smooth t ht).1.of_le (by simp))).mpr
        (funext (h.solenoidal t ht))
    exact div.congr (h.rep K (Ioo_subset_Icc_self ht)).symm
  obtain ⟨d, ae⟩ := K.deriv_asLp per isOpen_Ioo (h.smooth.of_le (by simp)) h.equation ht
  refine ⟨u t, K.bc (per t ht) ((smooth t ht).1.of_le (by simp)), h.rep K (Ioo_subset_Icc_self ht),
    p t, K.bc (h.periodic_p t ht) ((smooth t ht).2.of_le (by simp)), _, d, ae.mono fun x hx => ?_⟩
  have hd := (smooth t ht).1.differentiable (by simp) x
  simp only [hx, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, sub_add_eq_sub_sub]
  rw [← matrixDivergence_outer_zero hd hd (h.solenoidal t ht x)]; rfl

/-- Any classical solution continuous through T lies strictly inside
the maximal mild lifespan and agrees with the mild velocity. -/
theorem compare (hν : 0 < ν) (hT : 0 ≤ T) {f : Leb ⊤ R3} (ae : a =ᵐ[volume] f) :
    T < lifespan ν f ∧ ∀ t ∈ Icc 0 T, u t = velocity ν f t := by
  have start : asLp ⊤ (u 0) = f := Lp.ext ((h.rep K ⟨le_rfl, hT⟩).trans (by rwa [h.init]))
  have both := maximal hν ((h.path K).solves hν)
  rw [start] at both
  refine ⟨both.1, fun t ht => ?_⟩
  have eq := h.rep K ht
  rw [show asLp ⊤ (u t) = _ from both.2 ht] at eq
  exact (coe_contRep_eq eq (h.cont.comp_continuous (continuous_const.prodMk continuous_id')
    fun _ => ⟨ht, trivial⟩)).symm

end SolvesPeriodically

/-- The velocity of a classical periodic solution cannot extend continuously
through the blowup deadline. -/
theorem PeriodicBlowup.excludes (h : PeriodicBlowup Γ ν T₀ b a)
    (K : CompactCell Γ) (hν : 0 < ν) (late : T₀ ≤ T) (u p) :
    ¬ SolvesPeriodically Γ ν T a u p := by
  obtain ⟨f, ae, t, pos, bd, eq, _⟩ := h.evolution
  have le := bd.trans late
  intro c
  have ht := (c.compare K hν (pos.le.trans le) ae).1
  rw [eq, EReal.coe_lt_coe_iff] at ht
  exact ht.not_ge le

end OAI.MathematicalPhysics.NavierStokes.Periodization
