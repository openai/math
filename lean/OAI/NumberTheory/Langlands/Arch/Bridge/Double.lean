module

public import OAI.NumberTheory.Langlands.Arch.Bridge.Slow
public import OAI.LieTheory.Langlands.FiniteDM
import OAI.NumberTheory.Langlands.HilbRepIntegral
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.NumberTheory.Langlands.SmoothOrder
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decomposing functionals with controlled growth

Given an `L¹` estimate averaged in both maximal compact factors, we show
every continuous functional on smooth vectors is a sum of Hilbert functionals
composed with derived actions, where the Hilbert functionals have the property
`Good` of uniform slow growth against smooth vectors.

First, an `L¹` bound averaged over both compact factors implies one over arbitrary compact sets
of left and right translates, uniformly.
-/

namespace OAI.NumberTheory.Langlands.Arch
namespace Bridge

open LieTheory.Langlands MeasureTheory.Langlands

open MGL _root_.MeasureTheory

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

private lemma via_average
    {X A : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space A] [CompactSpace A]
    (μ : Measure X) [SFinite μ] [IsLocallyFiniteMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    {s u : Set X} (hs : MeasurableSet s) (hu : IsCompact u)
    (f : X → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (g : A → X → X) (hg : Continuous (Function.uncurry g))
    (mp : ∀ a, MeasurePreserving (g a) μ μ)
    (hu' : ∀ a, g a ⁻¹' s ⊆ u)
    {B : ℝ} (hB : ∀ x ∈ u, (∫ a, f (g a x) ∂ν) ≤ B) :
    (∫ x in s, f x ∂μ) ≤ μ.real u * B := by
  have hi : Integrable (Function.uncurry fun a x => f (g a x)) (ν.prod (μ.restrict u)) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
    exact (hf.comp hg).continuousOn.integrableOn_compact (isCompact_univ.prod hu)
  calc
    _ = ∫ _a : A, (∫ x in s, f x ∂μ) ∂ν := by simp
    _ ≤ ∫ a, ∫ x in u, f (g a x) ∂μ ∂ν := by
      refine integral_mono (integrable_const _) hi.integral_prod_left (fun a => ?_)
      change (∫ x in s, f x ∂μ) ≤ ∫ x in u, f (g a x) ∂μ
      rw [← ((mp a).restrict_preimage hs).map_eq,
        integral_map (mp a).measurable.aemeasurable hf.aestronglyMeasurable]
      have hc : Continuous (fun x => f (g a x)) :=
        hf.comp (hg.comp (continuous_const.prodMk continuous_id))
      exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact hu)
        (Filter.Eventually.of_forall fun _ => hf₀ _) (Filter.Eventually.of_forall (hu' a))
    _ = ∫ x in u, ∫ a, f (g a x) ∂ν ∂μ := integral_integral_swap hi
    _ ≤ ∫ _x in u, B ∂μ :=
      setIntegral_mono_on hi.integral_prod_right (continuousOn_const.integrableOn_compact hu)
        hu.measurableSet hB
    _ = _ := setIntegral_const _

variable [MeasurableSpace K] [BorelSpace K] {π : HilbRep (MGL n K)}

local notation "dx" => localHaar n K
open scoped Pointwise

private lemma double {c : ℝ} (hav : AvgCoeff c π) {S T H : Set (MGL n K)}
    (hS : IsCompact S) (hT : IsCompact T) (hH : IsCompact H) (ℓ : π →L[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ H, ∀ (a : Fin n → Kˣ) (v : π),
      (∫ y in T, ∫ x in S, ‖ℓ (π.ρ (x * h * diag a * y) v)‖ ∂dx ∂dx) ≤
      C * majorant c a * ‖v‖ := by
  obtain ⟨C,hC,hav⟩ := hav
  let L := S * H * (maxK n K : Set (MGL n K))
  let R := (maxK n K : Set (MGL n K)) * T
  have hL : IsCompact L := (hS.mul hH).mul (isCompact_maxK n K)
  have hR : IsCompact R := (isCompact_maxK n K).mul hT
  obtain ⟨A,b⟩ := π.bound_of_isCompact ((hL.union hR).insert 1)
  have hA : 0 ≤ A := (norm_nonneg _).trans (b 1 (Set.mem_insert ..))
  refine ⟨(Measure.prod dx dx).real (R ×ˢ L) * C * (‖ℓ‖ * A) * A, by positivity, ?_⟩
  intro h hh a v
  let f (p : (MGL n K) × (MGL n K)) := ‖ℓ (π.ρ (p.2 * h * diag a * p.1) v)‖
  have hf : Continuous f :=
    (ℓ.continuous.comp (π.continuous_ρ_apply (by fun_prop) continuous_const)).norm
  have hi : Integrable f (((dx).restrict T).prod ((dx).restrict S)) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hT.prod hS)
  change (∫ y in T, ∫ x in S, f (y,x) ∂dx ∂dx) ≤ _
  rw [← integral_prod f hi, Measure.prod_restrict]
  apply le_trans (via_average (Measure.prod dx dx) (haarProb _)
    (hT.prod hS).measurableSet (hR.prod hL)
    f hf (fun _ => norm_nonneg _)
    (fun k : maxK n K × maxK n K => fun p => (k.2.val * p.1, p.2 * (k.1.val * h⁻¹))) (by
      unfold Function.uncurry
      fun_prop) ?_ ?_ (B := C * majorant c a * (‖ℓ‖ * A) * (A * ‖v‖)) ?_)
  · exact le_of_eq (by ring)
  · intro k
    have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dx
    have := Unimodular.right dx
    exact (measurePreserving_mul_left dx k.2.val).prod
      (measurePreserving_mul_right dx (k.1.val * h⁻¹))
  · rintro ⟨u,z⟩ ⟨y,x⟩ ⟨hy,hx⟩
    change z.val * y ∈ T at hy
    change x * (u.val * h⁻¹) ∈ S at hx
    refine ⟨⟨_,(z⁻¹).prop,_,hy,inv_mul_cancel_left _ _⟩, ?_⟩
    exact ⟨_,⟨_, hx, h, hh, rfl⟩, _, (u⁻¹).prop, by simp [mul_assoc]⟩
  · rintro ⟨y,x⟩ ⟨hy,hx⟩
    have b₁ : ‖ℓ.comp (π.ρ x)‖ ≤ ‖ℓ‖ * A :=
      (ℓ.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (b x (.inr (.inl hx))) (norm_nonneg _))
    have b₂ : ‖π.ρ y v‖ ≤ A * ‖v‖ := (π.ρ y).le_of_opNorm_le (b y (.inr (.inr hy))) v
    have := hav a (ℓ.comp (π.ρ x)) (π.ρ y v)
    simp only [f, π.ρ_inv_ρ, π.ρ_mul,
      ContinuousLinearMap.comp_apply] at this ⊢
    apply this.trans
    have := majorant_pos c a
    gcongr

private lemma integral_le {β : MGL n K → ℂ} {C : ℝ} (hC : ∀ x, ‖β x‖ ≤ C)
    (f : MGL n K → ℂ) (b : MGL n K → ℝ) (hb : ∀ x, ‖f x‖ ≤ b x)
    (hi : IntegrableOn b (tsupport β) dx) :
    ‖∫ x, β x * f x ∂dx‖ ≤ C * (∫ x in tsupport β, b x ∂dx) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport β)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul (hC x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

private lemma double_kernel {c : ℝ} (hav : AvgCoeff c π) {α β : MGL n K → ℂ}
    (hα : Continuous α) (sα : HasCompactSupport α)
    (hβ : Continuous β) (sβ : HasCompactSupport β)
    {H : Set (MGL n K)} (hH : IsCompact H) (ℓ : π →L[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ H, ∀ (a : Fin n → Kˣ) (v : π),
      ‖∫ y, β y * (∫ x, α x * ℓ (π.ρ (x * h * diag a * y) v) ∂dx) ∂dx‖ ≤
      C * majorant c a * ‖v‖ := by
  obtain ⟨A,hA⟩ := sα.exists_bound_of_continuous hα
  obtain ⟨B,hB⟩ := sβ.exists_bound_of_continuous hβ
  have : 0 ≤ A := (norm_nonneg _).trans (hA 1)
  have : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  obtain ⟨C,hC,bd⟩ := double hav sα sβ hH ℓ
  refine ⟨B * A * C, by positivity, ?_⟩
  intro h hh a v
  let f (p : (MGL n K) × (MGL n K)) := ‖ℓ (π.ρ (p.2 * h * diag a * p.1) v)‖
  have hf : Continuous f :=
    (ℓ.continuous.comp (π.continuous_ρ_apply (by fun_prop) continuous_const)).norm
  apply le_trans (integral_le hB _ (fun y => A * (∫ x in tsupport α, f (y,x) ∂dx)) ?_ ?_)
  · rw [integral_const_mul, ← mul_assoc, mul_assoc (B*A) C, mul_assoc (B*A)]
    exact mul_le_mul_of_nonneg_left (bd h hh a v) (by positivity)
  · intro y
    exact integral_le hA _ _ (fun _ => le_rfl)
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact sα)
  · have hi : Integrable f (((dx).restrict (tsupport β)).prod ((dx).restrict (tsupport α))) := by
      rw [Measure.prod_restrict]
      exact hf.continuousOn.integrableOn_compact (IsCompact.prod sβ sα)
    exact hi.integral_prod_left.const_mul _

/-! ## DM smoothing -/

variable [IsArch K]

local notation "𝔤" => LieAlg (MGL n K)

public lemma expand [FiniteDM.{0}] :
    ∃ (r : ℕ) (β : Fin r → MGL n K → ℂ) (xs : Fin r → List 𝔤),
      (∀ i, Continuous (β i) ∧ HasCompactSupport (β i)) ∧
      ∀ (L : π →L[ℂ] ℂ) (v : π.Smooth),
        L v = ∑ i, ∫ y, β i y * L (π.ρ y (π.dρs (xs i) v)) ∂dx := by
  obtain ⟨r,β,xs,hβ,ex⟩ := FiniteDM.expand dx 0 Filter.univ_mem
  refine ⟨r,β,xs,fun i => ⟨(hβ i).1.continuous, (hβ i).2.1⟩, fun L v => ?_⟩
  have h := ex _ (π.orbit_clm_smooth (L.comp π.sVal) v)
  simp only [HilbRep.leftItr_orbit_clm, map_one] at h
  exact h

public lemma smoothed [FiniteDM.{0}] {c : ℝ} (hav : AvgCoeff c π)
    {α : MGL n K → ℂ} (hα : Continuous α) (sα : HasCompactSupport α) (ℓ : π →L[ℂ] ℂ) :
    ∃ f : π →L[ℂ] ℂ, Good c f ∧
      ∀ v, f v = ∫ x, α x * ℓ (π.ρ x v) ∂dx := by
  let f : π →L[ℂ] ℂ := pointInt dx (fun x => α x • ℓ.comp (π.ρ x))
  have ef (v) : f v = ∫ x, α x * ℓ (π.ρ x v) ∂dx := by
    refine pointInt_apply (T := fun x => α x • ℓ.comp (π.ρ x)) (fun w => ?_) v
    exact (hα.mul (ℓ.continuous.comp (π.continuous_ρ_apply continuous_id
      continuous_const))).integrable_of_hasCompactSupport (sα.mul_right)
  refine ⟨f, ?_, ef⟩
  obtain ⟨r,β,xs,hβ,ex⟩ := expand (π := π)
  intro H hH
  have ev (h : H) (a : Fin n → Kˣ) (v : π.Smooth) :
      f (π.ρ (h.val * diag a) v) = ∑ i, ∫ y, β i y * (∫ x, α x *
        ℓ (π.ρ (x * h.val * diag a * y) (π.dρs (xs i) v)) ∂dx) ∂dx := by
    refine (ex (f.comp (π.ρ (h.val * diag a))) v).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ef, π.ρ_mul]
  simp only [ev]
  apply Bound.sum
  intro i
  obtain ⟨C,hC,bd⟩ := double_kernel hav hα sα (hβ i).1 (hβ i).2 hH ℓ
  let D := ((xs i).map norm).prod
  have hD : 0 ≤ D := List.prod_nonneg (by simp)
  refine ⟨0, (xs i).length, C*D, mul_nonneg hC hD, fun h a v => ?_⟩
  calc
    _ ≤ C * majorant c a * (D * π.semi (xs i).length v) :=
      (bd h h.2 a _).trans (mul_le_mul_of_nonneg_left (π.norm_dρs_le ..)
        (mul_nonneg hC (majorant_pos c a).le))
    _ = _ := by ring

public lemma decompose [FiniteDM.{0}] {c : ℝ} (hav : AvgCoeff c π) (T : π.Smooth →L[ℂ] ℂ) :
    ∃ (ι : Type) (s : Finset ι) (xs : ι → List 𝔤) (f : ι → (π →L[ℂ] ℂ)),
      (∀ i, Good c (f i)) ∧
      ∀ v, T v = ∑ i ∈ s, f i (π.dρs (xs i) v) := by
  obtain ⟨s,L,e⟩ := π.exists_eq_sum_dρs T
  obtain ⟨r,β,xs,hβ,ex⟩ := expand (π := π)
  choose f hf ef using fun i : List 𝔤 × Fin r => smoothed hav (hβ i.2).1 (hβ i.2).2 (L i.1)
  refine ⟨_, s ×ˢ Finset.univ, fun i => xs i.2 ++ i.1, f, hf, fun v => ?_⟩
  rw [e, Finset.sum_product]
  refine Finset.sum_congr rfl fun ys _ => (ex (L ys) (π.dρs ys v)).trans ?_
  simp only [ef, π.dρs_append]

end Bridge
end OAI.NumberTheory.Langlands.Arch
