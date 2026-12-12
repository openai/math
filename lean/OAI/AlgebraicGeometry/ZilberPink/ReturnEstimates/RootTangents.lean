module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalParameters
public import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootDerivatives
import OAI.NumberTheory.Transcendence.LocalEstimates.Scalars.Line
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Tangents on the root chart

Including explicit lift formula. See `ReturnBounds.Turning`,
`LocalEstimates.Ink.Line`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter Set OAI.NumberTheory.Transcendence PeriodBounds MvPolynomial
open OAI.NumberTheory.Transcendence.LocalEstimates

universe u

theorem df {ι : Type} [Fintype ι] {R : Type u} [CommSemiring R] [Algebra R ℂ]
    (p : MvPolynomial ι R) (x v : ι → ℂ) :
    fderiv ℂ (fun y => aeval y p) x v = ∑ i, aeval x (pderiv i p) * v i :=
  Ink.Line.df ..

namespace Root
variable {ι : Type}
variable (r : Root ι)

/-- The partials of the defining polynomials, renamed to ambient variables. -/
def partialP (i : ι) (j : Option r.σ) : MvPolynomial ι ℤ :=
  rename (fun j ↦ Option.elim j i r.idx) (pderiv j (r.e.P i))

variable [Fintype ι] {x : ι → ℂ}

theorem partialP_ne (hx : x ∈ r.base) (i : ι) :
    aeval x (r.partialP i none) ≠ 0 := by
  have e : x ∘ (fun j ↦ Option.elim j i r.idx) =
      Arith.Elim.snoc (r.param x) (x i) := by funext j; cases j <;> rfl
  rw [partialP, aeval_rename, e]
  have h := r.solves hx
  exact h.good.ne_pderiv (h.value i)

omit [Fintype ι] in
theorem mem_tan {v : ι → ℂ} :
    v ∈ r.tan x ↔ ∀ i, fderiv ℂ (fun y => aeval y (r.raw i)) x v = 0 := by
  rw [tan, Submodule.mem_iInf]
  rfl

theorem df_raw (i : ι) (x v : ι → ℂ) :
    fderiv ℂ (fun y => aeval y (r.raw i)) x v =
      aeval x (r.partialP i none) * v i +
      ∑ j, aeval x (r.partialP i (some j)) * r.param v j := by
  let L : (ι → ℂ) →L[ℂ] (Option r.σ → ℂ) :=
    .pi fun j => .proj (Option.elim j i r.idx)
  simp only [raw, partialP, aeval_rename]
  change fderiv ℂ (fun y => aeval (L y) (r.e.P i)) _ _ = _
  rw [fderiv_fun_comp x (analytic_poly ..).differentiableAt L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, df, Fintype.sum_option]
  rfl

theorem param_injOn (hx : x ∈ r.base) : InjOn r.param (r.tan x) := by
  intro v hv w hw h
  funext i
  apply mul_left_cancel₀ (r.partialP_ne hx i)
  have eqv := r.mem_tan.mp hv i
  have eqw := r.mem_tan.mp hw i
  rw [r.df_raw, h] at eqv
  rw [r.df_raw] at eqw
  exact add_right_cancel (eqv.trans eqw.symm)

namespace Stem

variable {r} {g : (r.σ → ℂ) → (ι → ℂ)} (h : r.Stem x g)
include h

theorem param_fderiv (v : r.σ → ℂ) :
    r.param (fderiv ℂ g (r.param x) v) = v := by
  have e : (fun y => r.paramL (g y)) =ᶠ[𝓝 (r.param x)] id := h.right
  have eq := e.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_comp _ r.paramL.differentiableAt h.analytic.differentiableAt,
    r.paramL.fderiv, fderiv_id] at eq
  exact DFunLike.congr_fun eq v

theorem injective_fderiv : Function.Injective (fderiv ℂ g (r.param x)) :=
  Function.LeftInverse.injective h.param_fderiv

/-- All polynomials vanishing on the germ have vanishing derivative in
these directions. -/
theorem annihilate {R : Type} [CommSemiring R] [Algebra R ℂ]
    (p : MvPolynomial ι R) (hp : ∀ᶠ y in 𝓝[r.base] x, aeval y p = 0) (v : r.σ → ℂ) :
    fderiv ℂ (fun y => aeval y p) x (fderiv ℂ g (r.param x) v) = 0 := by
  have e : (fun t => aeval (g t) p) =ᶠ[𝓝 (r.param x)] (fun _ => 0) :=
    h.tendsto.eventually hp
  have eq := e.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_comp _ (analytic_poly ..).differentiableAt h.analytic.differentiableAt,
    h.center, fderiv_fun_const] at eq
  exact DFunLike.congr_fun eq v

theorem fderiv_mem (v : r.σ → ℂ) : fderiv ℂ g (r.param x) v ∈ r.tan x := by
  refine r.mem_tan.mpr fun i => h.annihilate _ ?_ _
  filter_upwards [self_mem_nhdsWithin] with y hy using (r.mem_base.mp hy).1 i

theorem fderiv_param {v : ι → ℂ} (hv : v ∈ r.tan x) :
    fderiv ℂ g (r.param x) (r.param v) = v :=
  r.param_injOn h.base_mem (h.fderiv_mem _) hv (h.param_fderiv _)

theorem range_fderiv : (fderiv ℂ g (r.param x)).range = r.tan x := by
  ext v
  constructor
  · rintro ⟨_,rfl⟩
    exact h.fderiv_mem _
  · exact fun hv => ⟨_,h.fderiv_param hv⟩

theorem fderiv_formula (v : r.σ → ℂ) (i : ι) :
    aeval x (r.partialP i none) * fderiv ℂ g (r.param x) v i =
      -(∑ j, aeval x (r.partialP i (some j)) * v j) := by
  have e := r.mem_tan.mp (h.fderiv_mem v) i
  rw [r.df_raw, h.param_fderiv] at e
  exact eq_neg_of_add_eq_zero_left e
end Stem

theorem annihilate (hx : x ∈ r.base) {R : Type} [CommSemiring R] [Algebra R ℂ]
    (p : MvPolynomial ι R) (hp : ∀ᶠ y in 𝓝[r.base] x, aeval y p = 0)
    {v : ι → ℂ} (hv : v ∈ r.tan x) :
    fderiv ℂ (fun y => aeval y p) x v = 0 := by
  obtain ⟨g,h⟩ := r.exists_stem hx
  rw [← h.fderiv_param hv]
  exact h.annihilate p hp _

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
