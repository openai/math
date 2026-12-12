module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalTangent
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.Analysis.Nash.ClosestRoot
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Local parameters on root chart

Adaptations of the algebraic graph extension proof, ReturnBounds.Heights.CoordsProof,
ReturnBounds.Turning.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter OAI.NumberTheory.Transcendence PeriodBounds ReturnBounds MvPolynomial

theorem analytic_poly {ι R : Type} [Fintype ι] [CommSemiring R] [Algebra R ℂ]
    (p : MvPolynomial ι R) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y => aeval y p) x :=
  .aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _

namespace Root
variable {ι : Type}
variable (r : Root ι)

def paramL : (ι → ℂ) →L[ℂ] (r.σ → ℂ) :=
  .pi fun j => .proj (r.idx j)

theorem continuous_param : Continuous r.param := r.paramL.continuous

variable [Fintype ι] {x : ι → ℂ}

theorem solves (hx : x ∈ r.base) : r.e.Solves (r.param x) x := hx

theorem param_tendsto : Tendsto r.param (𝓝[r.base] x) (𝓝 (r.param x)) :=
  r.continuous_param.continuousAt.continuousWithinAt

theorem good_near {a} (ha : r.e.Good (R := ℂ) a) : ∀ᶠ t in 𝓝 a, r.e.Good t := by
  simp only [Equations.Good, isUnit_iff_ne_zero] at ha ⊢
  exact (analytic_poly ..).continuousAt.eventually_ne ha

private theorem scalar (hx : x ∈ r.base) (i : ι) :
    ∃ f, AnalyticAt ℂ f (r.param x) ∧ f (r.param x) = x i ∧
      (∀ᶠ t in 𝓝 (r.param x), r.e.value i t (f t) = 0) ∧
      (∀ᶠ y in 𝓝[r.base] x, f (r.param y) = y i) := by
  let a := r.param x
  let F (p : (r.σ → ℂ) × ℂ) := r.e.value i p.1 p.2
  have analytic : AnalyticAt ℂ F (a,x i) := by
    apply AnalyticAt.aeval_mvPolynomial
    rintro (_|j)
    · exact analyticAt_snd
    · exact analyticAt_pi_iff.mp (show AnalyticAt ℂ Prod.fst (a,x i) from analyticAt_fst) j
  have deriv : HasDerivAt (fun z => F (a,z)) ((r.e.poly i a).derivative.eval (x i)) (x i) := by
    simpa only [Equations.eval_poly] using (r.e.poly i a).hasDerivAt (x i)
  have hs := r.solves hx
  have ne : (r.e.poly i a).derivative.eval (x i) ≠ 0 :=
    (hs.good.separable i).eval₂_derivative_ne_zero (RingHom.id _)
      ((r.e.eval_poly i a (x i)).trans (hs.value i))
  obtain ⟨an, eq, ev, un⟩ := OAI.Analysis.Nash.ClosestRoot.analytic_implicit_scalar analytic
    continuousAt_const (hs.value i) deriv ne
  refine ⟨_, an, eq, ev, ?_⟩
  have c := r.continuous_param.prodMk (continuous_apply i)
  filter_upwards [self_mem_nhdsWithin,
    (c.continuousAt.eventually un).filter_mono nhdsWithin_le_nhds] with y hy h
  exact h.mp ((r.solves hy).value i)

private theorem implicitStem (hx : x ∈ r.base) :
    ∃ g, r.Stem x g ∧ (∀ᶠ y in 𝓝[r.base] x, g (r.param y) = y) := by
  choose f an eq ev un using r.scalar hx
  let g t i := f i t
  have sol : ∀ᶠ t in 𝓝 (r.param x), r.e.Solves t (g t) := by
    filter_upwards [r.good_near (r.solves hx).good, eventually_all.mpr ev]
      with t good h using ⟨good,h⟩
  refine ⟨g, ⟨analyticAt_pi_iff.mpr an, funext eq, ?_, sol.mono fun _ h => h.coord⟩,
    (eventually_all.mpr un).mono fun _ => funext⟩
  filter_upwards [sol] with t ht
  change r.e.Solves (g t ∘ r.idx) (g t)
  rwa [ht.coord]

theorem exists_stem (hx : x ∈ r.base) : ∃ g, r.Stem x g :=
  (r.implicitStem hx).imp fun _ => And.left

namespace Stem

variable {r} {g : (r.σ → ℂ) → (ι → ℂ)} (h : r.Stem x g)
include h

theorem base_mem : x ∈ r.base := h.center ▸ h.mem.self_of_nhds

theorem tends : Tendsto g (𝓝 (r.param x)) (𝓝 x) := by
  simpa only [ContinuousAt, h.center] using h.analytic.continuousAt

theorem tendsto : Tendsto g (𝓝 (r.param x)) (𝓝[r.base] x) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.tends,h.mem⟩

theorem left : ∀ᶠ y in 𝓝[r.base] x, g (r.param y) = y := by
  obtain ⟨f, -, left⟩ := r.implicitStem h.base_mem
  filter_upwards [left, r.param_tendsto.eventually h.right,
    r.param_tendsto.eventually (h.tendsto.eventually left)] with y hy hright hfg
  rwa [← hfg, hright]

theorem eventually_stem : ∀ᶠ y in 𝓝[r.base] x, r.Stem y g := by
  filter_upwards [h.left, r.param_tendsto.eventually h.analytic.eventually_analyticAt,
    r.param_tendsto.eventually h.mem.eventually_nhds,
    r.param_tendsto.eventually h.right.eventually_nhds]
    with y eq an ev right using ⟨an, eq, ev, right⟩

theorem unique {f : (r.σ → ℂ) → (ι → ℂ)}
    (ht : Tendsto f (𝓝 (r.param x)) (𝓝[r.base] x))
    (hr : ∀ᶠ t in 𝓝 (r.param x), r.param (f t) = t) :
    g =ᶠ[𝓝 (r.param x)] f := by
  filter_upwards [ht.eventually h.left, hr] with t hl he
  rwa [he] at hl

end Stem
end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
