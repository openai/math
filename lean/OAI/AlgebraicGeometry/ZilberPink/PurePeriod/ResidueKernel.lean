module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LogConnection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Covectors killed by residues
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

variable {n : Type} [Fintype n]

def pullRow (ℓ : (n → ℂ) →L[ℂ] ℂ) (M : Mat n) : (n → ℂ) →L[ℂ] ℂ :=
  ℓ.comp (LinearMap.toContinuousLinearMap M.mulVecLin)

variable [DecidableEq n] {I : Type} [Fintype I]

lemma pullRow_ne {ℓ : (n → ℂ) →L[ℂ] ℂ} {M} (h : ℓ ≠ 0) (hu : IsUnit M) :
    pullRow ℓ M ≠ 0 := by
  intro e
  apply h
  ext v
  obtain ⟨w,rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu v
  exact DFunLike.congr_fun e w

lemma fixedRow {N : I → Mat n}
    (nil : ∀ i, IsNilpotent (N i)) (comm : ∀ i j, Commute (N i) (N j))
    {W : Submodule ℂ (n → ℂ)}
    (stab : ∀ i, ∀ v ∈ W, N i *ᵥ v ∈ W)
    (h : W ≠ ⊤) :
    ∃ ℓ : (n → ℂ) →L[ℂ] ℂ, ℓ ≠ 0 ∧ (∀ v ∈ W, ℓ v = 0) ∧ ∀ i v, ℓ (N i *ᵥ v) = 0 := by
  classical
  let P (s : Finset I) (ℓ : (n → ℂ) →L[ℂ] ℂ) :=
    ℓ ≠ 0 ∧ (∀ v ∈ W, ℓ v = 0) ∧ ∀ i ∈ s, ∀ v, ℓ (N i *ᵥ v) = 0
  suffices ∀ s, ∃ ℓ, P s ℓ by simpa [P] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf,hfW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top h.lt_top inferInstance
    refine ⟨LinearMap.toContinuousLinearMap f, (map_ne_zero_iff _
      LinearMap.toContinuousLinearMap.injective).mpr hf, ?_, by simp⟩
    intro v hv
    have : f v ∈ W.map f := ⟨v,hv,rfl⟩
    rwa [hfW,Submodule.mem_bot] at this
  | @insert i s _ ih =>
    by_contra e
    have step ℓ (hℓ : P s ℓ) : P s (pullRow ℓ (N i)) := by
      refine ⟨fun eq => e ⟨ℓ,hℓ.1,hℓ.2.1,?_⟩, fun _ hv => hℓ.2.1 _ (stab _ _ hv),?_⟩
      · simpa using And.intro (show ∀ v, ℓ (N i *ᵥ v) = 0 from DFunLike.congr_fun eq) hℓ.2.2
      · intro j hj v
        change ℓ (_ *ᵥ _ *ᵥ _) = 0
        rw [mulVec_mulVec,(comm i j).eq,← mulVec_mulVec]
        exact hℓ.2.2 j hj _
    obtain ⟨ℓ,hℓ⟩ := ih
    have pow (r : ℕ) : P s (pullRow ℓ (N i ^ r)) := by
      induction r with
      | zero =>
        rw [pow_zero, show pullRow ℓ 1 = ℓ by ext; exact congrArg ℓ (one_mulVec _)]
        exact hℓ
      | succ r hr =>
        convert step _ hr using 1
        ext v; rw [pow_succ]; exact congrArg ℓ (mulVec_mulVec ..).symm
    obtain ⟨r,hr⟩ := nil i
    apply (pow r).1
    rw [hr]
    ext v
    change ℓ (0 *ᵥ v) = 0
    rw [zero_mulVec,map_zero]

namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} [DecidableEq I]
  {z : C.T → I → ℂ} {b : Finset I} {p : s.D}
  {e : C.T → Mat s.n} {N : I → Mat s.n}

/-- A fixed row for residues is constant in marking. -/
lemma Del.flatRow (D : C.Del z b e N (C.p p)) {ℓ : (s.n → ℂ) →L[ℂ] ℂ}
    (hℓ : ∀ i v, ℓ (N i *ᵥ v) = 0) :
    ∀ᶠ q in 𝓝 p, pullRow ℓ (C.mark e q)⁻¹ = pullRow ℓ (C.mark e p)⁻¹ := by
  have hu := D.frame.boundaryFrame.unit.filter_mono (C.nhds_le p)
  have he := C.self_above D.frame.boundaryFrame.hol
  suffices ∀ v, ∀ᶠ q in 𝓝 p,
      ℓ ((C.mark e q)⁻¹ *ᵥ v) = ℓ ((C.mark e p)⁻¹ *ᵥ v) by
    let B := Pi.basisFun ℂ s.n
    filter_upwards [eventually_all.mpr fun j => this (B j)] with q h
    exact ContinuousLinearMap.coe_injective (B.ext h)
  intro v
  let u q := (C.mark e q)⁻¹ *ᵥ v
  have h : HolAt u p := (he.lit_matInv hu.self_of_nhds).lit_mulVec regAt_const
  apply const_of_ax D.sncChart.isoD (h.lit_clm ℓ)
  filter_upwards [he.eventually,h.eventually,hu.eventually_nhds,
    C.continuous.continuousAt.eventually D.eventually] with q heq hq uq Dq i
  have hz := Dq.sncChart.isoD
  have eq : (fun q => C.mark e q *ᵥ u q) =ᶠ[𝓝 q] fun _ => v :=
    uq.mono fun _ ht => miv ht _
  have d := wheel_congr hz eq b i
  rw [wheel_mulVec hz heq hq,C.self_above Dq.wheel_eq,
    ← mulVec_mulVec, ← mulVec_add, wheel_eq (f := fun _ => v),chart_const,
    ← mulVec_zero (C.mark e q)] at d
  have e' := congrArg ℓ (mulVec_injective_iff_isUnit.mpr uq.self_of_nhds d)
  rw [map_add,map_zero,hℓ,zero_add, ← wheel_clm hz hq ℓ,wheel] at e'
  exact (smul_eq_zero.mp e').resolve_left (Dq.sncChart.spoke_ne (C.p_mem q) i)

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
