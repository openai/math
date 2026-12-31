module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension

/-! # Positive extension as a Radon measure -/

public section

open MeasureTheory

namespace OAI.MeasureTheory.Langlands

variable {E X : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

open CompactlySupportedContinuousMap

theorem extend_radon (L : E →ₗ[ℝ] C(X, ℝ)) (v : E →ₗ[ℝ] ℝ)
    (hp : ∀ x, 0 ≤ L x → 0 ≤ v x) (h1 : 1 ∈ L.range) :
    ∃ μ : Measure X, μ.Regular ∧ IsFiniteMeasure μ ∧
      ∀ e, ∫ x, L e x ∂μ = v e := by
  have hm {a b} (h : L a ≤ L b) : v a ≤ v b := by
    rw [←sub_nonneg, ←map_sub]
    exact hp _ (by rw [map_sub]; exact fun x ↦ sub_nonneg.mpr (h x))
  obtain ⟨i, hi⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have hi' (x) : L (i x) = x := congrArg Subtype.val (LinearMap.congr_fun hi x)
  let S : PointedCone ℝ C(X, ℝ) :=
    { carrier := {f | 0 ≤ f}
      add_mem' := fun h k x ↦ add_nonneg (h x) (k x)
      zero_mem' := fun _ ↦ le_refl (0 : ℝ)
      smul_mem' := fun r f h x ↦ mul_nonneg r.property (h x) }
  obtain ⟨g, he, hg⟩ := riesz_extension S
    ⟨L.range, v ∘ₗ i⟩ (fun x hx ↦ hp _ (by rw [hi']; exact hx)) (fun f ↦ by
      refine ⟨⟨_, L.range.smul_mem ‖f‖ h1⟩, fun x ↦ ?_⟩
      change 0 ≤ ‖f‖ * 1 + f x
      rw [mul_one, ←neg_le_iff_add_nonneg]
      exact (neg_le_abs _).trans (f.norm_coe_le_norm x))
  let m : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] C(X, ℝ) :=
    ⟨⟨CompactlySupportedContinuousMap.toContinuousMap, by intros; rfl⟩, by intros; rfl⟩
  let P : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    ⟨g ∘ₗ m, fun {x y} h ↦ show g (m x) ≤ g (m y) by
      rw [←sub_nonneg, ←map_sub]
      exact hg _ (fun x ↦ sub_nonneg.mpr (h x))⟩
  refine ⟨RealRMK.rieszMeasure P, inferInstance, inferInstance, fun e ↦ ?_⟩
  refine (RealRMK.integral_rieszMeasure P (continuousMapEquiv (L e))).trans ?_
  refine (he (L.rangeRestrict e)).trans ?_
  have t : L (i (L.rangeRestrict e)) = L e := hi' _
  exact le_antisymm (hm t.le) (hm t.ge)

open Set

theorem extend_law (L : E →ₗ[ℝ] C(X, ℝ)) (v : E →ₗ[ℝ] ℝ) {e} (h1 : L e = 1) (hv : v e = 1)
    {R : Set X} (cl : IsClosed R) (hp : ∀ d, (∀ x ∈ R, 0 ≤ L d x) → 0 ≤ v d) :
    ∃ S ⊆ R, IsClosed S ∧ ∃ μ : Measure S,
      μ.Regular ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ d, ∫ x : S, L d x ∂μ = v d := by
  let P := {S | IsClosed S ∧ ∀ d, (∀ x ∈ S, 0 < L d x) → 0 ≤ v d}
  have hR : R ∈ P := ⟨cl, fun d h ↦ hp d (fun x hx ↦ (h x hx).le)⟩
  have chain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ S ∈ P, ∀ s ∈ c, S ⊆ s := by
    intro c hc conn ne
    have := ne.to_subtype
    let s : c → Set X := Subtype.val
    have cls (i) : IsClosed (s i) := (hc i.property).1
    have conn' : IsChain (· ⊇ ·) c := conn.symm
    refine ⟨_, ⟨isClosed_iInter cls, fun d h ↦ ?_⟩, fun a ha ↦ iInter_subset s ⟨a, ha⟩⟩
    have k : IsCompact {x | L d x ≤ 0} := (isClosed_le (L d).continuous continuous_const).isCompact
    obtain ⟨i, hi⟩ := k.elim_directed_family_closed s cls
      (disjoint_left.mpr fun x h₁ h₂ ↦ (h x h₂).not_ge h₁)
      conn'.directedOn.directed_val
    exact (hc i.property).2 d (fun x hx ↦ lt_of_not_ge fun hn ↦
      disjoint_left.mp hi hn hx)
  obtain ⟨S, sub, ⟨cls, hs⟩, minimal⟩ := zorn_superset_nonempty P chain _ hR
  have : CompactSpace S := isCompact_iff_compactSpace.mp cls.isCompact
  let r : C(X, ℝ) →ₗ[ℝ] C(S, ℝ) := ⟨⟨ContinuousMap.restrict _, by intros; rfl⟩, by intros; rfl⟩
  have hpos (d) (h : 0 ≤ (r ∘ₗ L) d) : 0 ≤ v d := by
    refine le_of_forall_pos_le_add fun ε he ↦ ?_
    simpa [hv] using hs (d + ε • e) (fun x hx ↦ by
      rw [map_add, map_smul, h1]
      change 0 < L d x + ε * 1
      exact add_pos_of_nonneg_of_pos (h ⟨x, hx⟩) (by simpa))
  obtain ⟨μ, hreg, hfin, hi⟩ := extend_radon _ _ hpos ⟨e, congrArg r h1⟩
  have he (d) : ∫ x : S, L d x ∂μ = v d := hi d
  refine ⟨S, sub, cls, μ, hreg, ⟨?_⟩, ⟨?_⟩, he⟩
  · have h := he e
    simp [hv, h1] at h
    rw [← ofReal_measureReal (measure_ne_top μ univ), h, ENNReal.ofReal_one]
  · intro V ho hn hz
    obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp ho
    have mem : S ∩ Uᶜ ∈ P := by
      refine ⟨cls.inter hu.isClosed_compl, fun d h ↦ ?_⟩
      rw [← he]
      have good : ∀ᵐ x : S ∂μ, x.val ∉ U := by simpa [ae_iff]
      exact integral_nonneg_of_ae (good.mono fun x hx ↦ (h _ ⟨x.property, hx⟩).le)
    obtain ⟨x, hx⟩ := hn
    exact (minimal mem inter_subset_left x.property).2 hx

end OAI.MeasureTheory.Langlands
