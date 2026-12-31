module

public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
public import OAI.NumberTheory.Langlands.ArchRS.Tools
import OAI.NumberTheory.Langlands.Mellin
import OAI.Analysis.Langlands.AutoContinuity
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.Analysis.Langlands.SchwartzComplete

/-!
# The integral functional equation in case of overlap

Use automatic continuity and density of the test spaces.
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter _root_.MeasureTheory
open scoped Topology SchwartzMap
set_option autoImplicit false

/-- Glue with a transition factor. -/
lemma Mer.exists_glue_factor {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ∪ V = Set.univ)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    {γ : Mer} (hγ : γ ≠ 0) (he : ∀ s ∈ U, s ∈ V → γ s ≠ 0 → g s = γ s * f s) :
    ∃ I : Mer, (∀ s ∈ U, I ∈ Mer.Reg s ∧ I s = f s) ∧
      (∀ s ∈ V, γ * I ∈ Mer.Reg s ∧ (γ * I) s = g s) := by
  classical
  let F := U.piecewise f (fun s => g s / γ s)
  have l (s) (hs : s ∈ U) : F =ᶠ[𝓝[≠] s] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs)] with t ht
    simp [F, ht]
  have r (s) (hs : s ∈ V) : F =ᶠ[𝓝[≠] s] fun t => g t / γ t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hs), eventually_ne_zero hγ s]
      with t ht hn
    by_cases hu : t ∈ U
    · simp [F, hu, he _ hu ht hn, hn]
    · simp [F, hu]
  have hm : Meromorphic F := by
    intro s
    rcases show s ∈ U ∪ V from h.symm ▸ Set.mem_univ s with hs|hs
    · exact (hf s hs).meromorphicAt.congr (l s hs).symm
    · exact ((hg s hs).meromorphicAt.div (γ.meromorphic s)).congr (r s hs).symm
  refine ⟨Mer.of F hm, ?_, ?_⟩
  · intro s hs
    have e := (eventuallyEq_of _ hm s).trans (l s hs)
    exact ⟨analyticAt_congr_of_eq e (hf s hs), apply_eq e (hf s hs).meromorphicNFAt⟩
  intro s hs
  have e : γ * Mer.of F hm =ᶠ[𝓝[≠] s] g := by
    filter_upwards [eventuallyEq_mul γ (Mer.of F hm) s, (eventuallyEq_of _ hm s).trans (r s hs),
      eventually_ne_zero hγ s] with t ht hi hn
    rw [ht, hi, mul_comm, div_mul_cancel₀ _ hn]
  exact ⟨analyticAt_congr_of_eq e (hg s hs), apply_eq e (hg s hs).meromorphicNFAt⟩

namespace RS

variable {K : Type} [CommRing K] [TopologicalSpace K] [UnitVol K]
  {m : ℕ} [MeasurableSpace (MGL m K)]
  {b : Balanced} {μ : Measure (MGL m K)}
  {W : MGL (b.rank m) K → ℂ} {W' : MGL m K → ℂ}
  {Φ Φhat : (Fin m → K) → ℂ}

lemma hasFE_iff_strip {γ : Mer} (hγ : γ ≠ 0) {r : ℝ} (hr : r < 1/2)
    (hi : ∀ s : ℂ, r < s.re → Integrable (bFn b W W' Φ s) μ)
    (hj : ∀ s : ℂ, r < s.re → Integrable (bFn b (tilde W) (tilde W') Φhat s) μ) :
    HasFE b μ W W' Φ Φhat γ ↔ ∀ s : ℂ, r < s.re → r < (1-s).re → γ s ≠ 0 →
      bIntegral b μ (tilde W) (tilde W') Φhat (1-s) = γ s * bIntegral b μ W W' Φ s := by
  constructor
  · rintro ⟨I, hI, hJ⟩ s hs ht hn
    rw [← (hJ.agrees hj ht).2, Mer.reflect_apply, sub_sub_cancel,
      ← (hI.agrees hi hs).2, Mer.mul_apply_reg (Mer.mem_Reg_of_ne_zero hn) (hI.agrees hi hs).1]
  intro he
  let U := {s : ℂ | r < s.re}
  let V := {s : ℂ | r < (1-s).re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := hU.preimage (continuous_const.sub continuous_id')
  have huv : U ∪ V = Set.univ := by
    refine Set.eq_univ_of_forall (fun s => ?_)
    simp [U, V]
    by_cases hs : r < s.re
    · exact Or.inl hs
    · right; linarith
  obtain ⟨I, hI, hJ⟩ := Mer.exists_glue_factor hU hV huv
    (analyticOnNhd_bIntegral hi)
    (fun s hs => (analyticOnNhd_bIntegral hj _ hs).comp (analyticAt_const.sub analyticAt_id))
    hγ he
  have ev : ∀ᶠ s in comap Complex.re atTop, r < s.re :=
    tendsto_comap.eventually (eventually_gt_atTop r)
  refine ⟨I, ev.mono (fun s hs => ⟨hi s hs, hI s hs⟩), ?_⟩
  filter_upwards [ev] with s hs
  refine ⟨hj s hs, ?_⟩
  have ht : 1-s ∈ V := by simpa [V] using hs
  simpa [-map_mul] using hJ (1-s) ht

end RS

namespace ArchRS

open Analysis.Langlands

open Arch MGL RS
open scoped Toolkit
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K]
  {b : Balanced} {m : ℕ} {μ : Measure (MGL m K)}

-- Separate continuity via automatic continuity.
private structure Separate {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y → Z → ℂ) : Prop where
  l (y z) : Continuous (f · y z)
  r (x z) : Continuous (f x · z)
  row (x y) : Continuous (f x y)

private lemma Separate.extend {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f g : X → Y → Z → ℂ}
    (hf : Separate f) (hg : Separate g)
    {s : Set X} {t : Set Y} {u : Set Z} (hs : Dense s) (ht : Dense t) (hu : Dense u)
    {c : ℂ} (h : ∀ x ∈ s, ∀ y ∈ t, ∀ z ∈ u, g x y z = c * f x y z)
    (x y z) : g x y z = c * f x y z := by
  refine closure_minimal ?_ (isClosed_eq (hg.l y z) (continuous_const.mul (hf.l y z))) (hs x)
  intro x hx
  refine closure_minimal ?_ (isClosed_eq (hg.r x z) (continuous_const.mul (hf.r x z))) (ht y)
  intro y hy
  exact closure_minimal (fun _ => h x hx y hy _)
    (isClosed_eq (hg.row x y) (continuous_const.mul (hf.row x y))) (hu z)

variable {π : HilbRep (MGL (b.rank m) K)} {σ : HilbRep (MGL m K)}

private lemma separate
    (L : MGL (b.rank m) K → π.Smooth →L[ℂ] ℂ)
    (R : MGL m K → σ.Smooth →L[ℂ] ℂ)
    (F : 𝓢(Fin m → K, ℂ) →L[ℂ] 𝓢(Fin m → K, ℂ)) (s : ℂ)
    (hi : ∀ x y z, Integrable (bFn b (fun g => L g x) (fun g => R g y) (F z) s) μ) :
    Separate (fun x y z => bIntegral b μ (fun g => L g x) (fun g => R g y) (F z) s) := by
  constructor
  · intro y z
    apply continuous_integral_barrelled ℂ _ _ _ (fun x => hi x y z)
    · cases b <;> simp [bFn, ieqFn, iadjFn, add_mul]
    · cases b <;> simp [bFn, ieqFn, iadjFn, mul_assoc]
    · apply Eventually.of_forall
      intro g
      cases b <;> unfold bFn <;> dsimp [ieqFn, iadjFn] <;> fun_prop
  · intro x z
    apply continuous_integral_barrelled ℂ _ _ _ (fun y => hi x y z)
    · cases b <;> simp [bFn, ieqFn, iadjFn, mul_add, add_mul]
    · cases b <;> simp [bFn, ieqFn, iadjFn] <;> intros <;> ring
    · apply Eventually.of_forall
      intro g
      cases b <;> unfold bFn <;> dsimp [ieqFn, iadjFn] <;> fun_prop
  · intro x y
    cases b with
    | adj =>
      simp only [bIntegral, bFn]
      exact continuous_const
    | equal =>
      have : (uniformity 𝓢(Fin m → K, ℂ)).IsCountablyGenerated :=
        IsUniformAddGroup.uniformity_countably_generated
      have : ContinuousEval 𝓢(Fin m → K, ℂ) (Fin m → K) ℂ := schwartz_continuousEval
      apply continuous_integral_barrelled ℂ _ _ _ (hi x y)
      · simp [bFn, ieqFn, mul_add, add_mul]
      · simp [bFn, ieqFn]; intros; ring
      · apply Eventually.of_forall
        intro g
        unfold bFn
        dsimp [ieqFn]
        fun_prop

end

theorem overlapOfIntegral [Toolkit] [IntegralFE] : OverlapFE := by
  constructor
  intro K _ _ _ _ _ b m π σ χ τ hχ hτ T hT S hS r hr hi x y z
  have : KTools K := inferInstance
  have : GaussTools K := inferInstance
  have : GJ.TriAux K := inferInstance
  let F : 𝓢(Fin m → K, ℂ) →L[ℂ] _ := vecFT (stdCharacter K)
  have hγ : factor χ τ ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (pow_ne_zero _ (Units.ne_zero _))) (MerUnits.val_ne_zero _)
  have hF (z) : ⇑(F z) = (stdCharacter K).fourierVec z := coe_vecFT GJ.TriAux.std _
  have he := fun x y z => hasFE_iff_strip hγ hr
    (fun s hs => (hi x y z s hs).1)
    (fun s hs => (hi x y (F z) s hs).2)
  rw [← hF z, he x y z]
  intro s hs ht hn
  have hf := separate (b := b) (μ := unipLocalQ m K)
    (GJ.shift T) (GJ.shift S) (ContinuousLinearMap.id _ _) s
    (fun x y z => (hi x y z s hs).1)
  have hg := separate (b := b) (μ := unipLocalQ m K)
    (fun g => GJ.shift T (long _ K * contragredient g))
    (fun g => GJ.shift S (long _ K * contragredient g)) F (1-s)
    (fun x y z => (hi x y (F z) _ ht).2)
  refine hf.extend hg (dense_kSpace π) (dense_kSpace σ) (dense_vecGauss m)
    (c := factor χ τ s) ?_ x y z
  intro v hv w hw φ hφ
  refine (he v w φ).mp ?_ s hs ht hn
  rw [hF]
  exact IntegralFE.hasFE b hχ hτ (coeff_mem_K hT v (mem_kSpace.mp hv))
    (coeff_mem_K hS w (mem_kSpace.mp hw)) hφ

end ArchRS
end OAI.NumberTheory.Langlands
