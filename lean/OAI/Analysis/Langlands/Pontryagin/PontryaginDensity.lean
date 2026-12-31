module

public import OAI.Analysis.Langlands.PontryaginAPI
import OAI.Analysis.Langlands.Pontryagin.PontryaginRegular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Density of separating subgroups; Pontryagin duality
-/

noncomputable section

set_option autoImplicit false

open Topology Set Function Filter

namespace OAI.Analysis.Langlands.Pontryagin

open MeasureTheory

universe u

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

variable (D : Subgroup (PontryaginDual G))

local notation "T" => D → Circle

def torus (x : G) : T := fun d => d.val x

lemma torus_cont : Continuous (torus D) :=
  continuous_pi fun d => map_continuous d.val

def waves : Submonoid C(T, ℂ) where
  carrier := {f | ∃ d ∈ D, ∀ x, f (torus D x) = (d x : ℂ)}
  one_mem' := ⟨1, D.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩
    exact ⟨d * e, D.mul_mem hd he, fun x => by rw [ContinuousMap.mul_apply, hf, hg]; rfl⟩

lemma dense_waves : Dense (Submodule.span ℂ (waves D : Set C(T, ℂ)) : Set C(T, ℂ)) := by
  let S := (waves D : Set C(T, ℂ))
  let A := StarAlgebra.adjoin ℂ S
  have hsep : A.SeparatesPoints := by
    intro x y hne
    obtain ⟨d, hd⟩ : ∃ d, x d ≠ y d := by
      by_contra! h
      exact hne (funext h)
    let f : C(T, ℂ) := ⟨fun x => (x d : ℂ), by fun_prop⟩
    have hf : f ∈ S := ⟨d, d.property, fun _ => rfl⟩
    exact ⟨_, ⟨f, StarAlgebra.subset_adjoin ℂ S hf, rfl⟩, fun h => hd (Subtype.ext h)⟩
  have hd : Dense (A : Set C(T, ℂ)) := by
    intro x
    change x ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  have hs : star S ⊆ S := by
    intro f hf
    obtain ⟨d, hd, hd'⟩ : star f ∈ S := hf
    refine ⟨d⁻¹, D.inv_mem hd, fun x => ?_⟩
    change _ = (((d x)⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv_eq_conj]
    simpa using congrArg star (hd' x)
  change Dense (A.toSubalgebra.toSubmodule : Set C(T, ℂ)) at hd
  unfold A at hd
  rw [StarAlgebra.adjoin_eq_span, union_eq_self_of_subset_right hs] at hd
  simpa [S] using hd

section

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {g : G → ℂ}

lemma integral_zero (hi : Integrable g μ)
    (h : ∀ d ∈ D, ∫ x, (d x : ℂ) * g x ∂μ = 0) (F : C(T, ℂ)) :
    ∫ x, F (torus D x) * g x ∂μ = 0 := by
  have hi' (F : C(T, ℂ)) : Integrable (fun x => F (torus D x) * g x) μ :=
    hi.bdd_mul (F.continuous.comp (torus_cont D)).aestronglyMeasurable
      (Eventually.of_forall fun _ => F.norm_coe_le_norm _)
  let L : C(T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ x, F (torus D x) * g x ∂μ
      map_add' := fun F F' => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hi' F) (hi' F')
      map_smul' := fun a F => by simp [mul_assoc, integral_const_mul] }
  have hc : Continuous L := by
    refine (L.mkContinuous (∫ x, ‖g x‖ ∂μ) (fun F => ?_)).continuous
    rw [mul_comm, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall fun x => by
      rw [norm_mul]
      gcongr
      exact F.norm_coe_le_norm _)
  have hsub : Submodule.span ℂ (waves D : Set C(T, ℂ)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro F ⟨d, hd, hF⟩
    change ∫ x, F (torus D x) * g x ∂μ = 0
    simp_rw [hF]
    exact h d hd
  exact closure_minimal (show _ ⊆ {F | L F = 0} from hsub)
    (isClosed_eq hc continuous_const) (dense_waves D F)

variable [T2Space G] [μ.InnerRegularCompactLTTop]

omit [CommGroup G] in
lemma compact_tail (hi : Integrable g μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set G, IsCompact K ∧ ∫ x in Kᶜ, ‖g x‖ ∂μ < ε := by
  have he : ENNReal.ofReal (ε / 2) ≠ 0 := by positivity
  obtain ⟨S, hs, hf, h₁⟩ := exists_setLIntegral_compl_lt hi.2.ne he
  obtain ⟨δ, hd, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hi.2.ne he
  obtain ⟨K, hk, hc, h⟩ := hs.exists_isCompact_sdiff_lt hf.ne hd.ne'
  have h₂ := hδ _ h
  refine ⟨K, hc, ?_⟩
  have heq : Kᶜ = (S \ K) ∪ Sᶜ := by grind
  rw [heq, setIntegral_union (disjoint_compl_right.mono_left sdiff_subset)
    hs.compl hi.norm.integrableOn hi.norm.integrableOn,
    integral_norm_eq_lintegral_enorm hi.1.restrict,
    integral_norm_eq_lintegral_enorm hi.1.restrict]
  linarith [ENNReal.toReal_lt_of_lt_ofReal h₁, ENNReal.toReal_lt_of_lt_ofReal h₂]

lemma all_zero (hi : Integrable g μ) (hsep : Injective (torus D))
    (h : ∀ d ∈ D, ∫ x, (d x : ℂ) * g x ∂μ = 0) (c : PontryaginDual G) :
    ∫ x, (c x : ℂ) * g x ∂μ = 0 := by
  have hc : Continuous (fun x => (c x : ℂ)) := by fun_prop
  by_contra hn
  obtain ⟨K, hk, htail⟩ := compact_tail hi (half_pos (norm_pos_iff.mpr hn))
  have := isCompact_iff_compactSpace.mp hk
  have he : IsClosedEmbedding (fun x : K => torus D x) :=
    ((torus_cont D).comp continuous_subtype_val).isClosedEmbedding
      (hsep.comp Subtype.val_injective)
  let b : C(K, ℂ) := ⟨_, hc.comp continuous_subtype_val⟩
  have := Metric.instTietzeExtensionClosedBall.{u} ℂ (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)
  have hb (x) : b x ∈ Metric.closedBall (0 : ℂ) 1 := by simp [b]
  obtain ⟨F, hF, heq⟩ := b.exists_extension_forall_mem he hb
  simp only [Metric.mem_closedBall, dist_zero_right] at hF
  have hf : Integrable (fun x => F (torus D x) * g x) μ :=
    hi.bdd_mul (F.continuous.comp (torus_cont D)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hF _)
  have hj : Integrable (fun x => (c x : ℂ) * g x) μ :=
    hi.bdd_mul hc.aestronglyMeasurable (c := 1) (by simp)
  have bound : ‖∫ x, (c x : ℂ) * g x ∂μ‖ ≤ 2 * ∫ x in Kᶜ, ‖g x‖ ∂μ := by
    rw [← sub_zero (∫ x, _ ∂μ), ← integral_zero D hi h F, ← integral_sub hj hf,
      ← integral_indicator hk.measurableSet.compl, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hi.norm.indicator hk.measurableSet.compl).const_mul _)
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · have hx' : F (torus D x) = (c x : ℂ) := DFunLike.congr_fun heq ⟨x, hx⟩
      simp [hx', hx]
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx), ← sub_mul, norm_mul]
      gcongr
      calc
        _ ≤ _ := norm_sub_le _ _
        _ ≤ 2 := by rw [Circle.norm_coe]; linarith [hF (torus D x)]
  linarith

end

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

/-- Any subgroup of the dual separating points is dense (for the compact-open topology). -/
public lemma dense_separates (hsep : ∀ x y : G, (∀ d ∈ D, d x = d y) → x = y) :
    Dense (D : Set (PontryaginDual G)) := by
  borelize G
  have hsep' : Injective (torus D) := fun x y h =>
    hsep x y (fun d hd => congrFun h ⟨d, hd⟩)
  intro c
  by_contra hc
  let U := (· * c) ⁻¹' (closure (D : Set (PontryaginDual G)))ᶜ
  have hU : U ∈ 𝓝 1 :=
    (continuous_id.mul continuous_const).tendsto _
      (isClosed_closure.isOpen_compl.mem_nhds (by simpa using hc))
  let μ := (Measure.haar : Measure G)
  obtain ⟨f, hi, hn, h⟩ := exists_bandlimited μ hU
  let g := fun x => ((c⁻¹) x : ℂ) * f x
  have hg : Integrable g μ := by
    have : Continuous (fun x => ((c⁻¹) x : ℂ)) := by fun_prop
    exact hi.bdd_mul this.aestronglyMeasurable (c := 1) (by simp)
  have heq (d : PontryaginDual G) (x) :
      (d x : ℂ) * g x = ((d * c⁻¹) x : ℂ) * f x :=
    (mul_assoc _ _ _).symm
  have hd (d) (hd : d ∈ D) : ∫ x, (d x : ℂ) * g x ∂μ = 0 := by
    simp_rw [heq]
    apply h
    intro hmem
    apply hmem
    apply subset_closure
    simpa using hd
  have := all_zero D hg hsep' hd c
  simp_rw [heq] at this
  exact hn (by simpa using this)

public lemma dense_nhds_surjective {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B]
    {f : A →ₜ* B} (hd : DenseRange f) (h : range f ∈ 𝓝 1) : Surjective f := by
  intro y
  have ht : Tendsto (y / ·) (𝓝 y) (𝓝 1) := by
    rw [show (1 : B) = y / y by simp]
    exact ((continuous_const (y := y)).div' continuous_id).tendsto y
  obtain ⟨_, hw, x, rfl⟩ := mem_closure_iff_nhds.mp (hd y) _ (ht h)
  obtain ⟨z, hz⟩ : y / f x ∈ range f := hw
  exact ⟨z * x, by rw [map_mul, hz, div_mul_cancel]⟩

/-- Pontryagin duality for Hausdorff locally compact abelian groups. -/
public lemma bidual_homeo : IsHomeomorph (bidual G) := by
  have hd : DenseRange (bidual G) :=
    dense_separates (bidual G).toMonoidHom.range (fun x y h => PontryaginDual.ext
      (fun g => h _ ⟨g, rfl⟩))
  refine isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨bidual_embedding, dense_nhds_surjective hd ?_⟩
  obtain ⟨K, hK, hk⟩ := exists_compact_mem_nhds (1 : G)
  rw [bidual_embedding.isInducing.nhds_eq_comap, map_one] at hk
  obtain ⟨V, hV, h⟩ := hk
  obtain ⟨U, hsub, ho, hu⟩ := mem_nhds_iff.mp hV
  have hs : U ∩ range (bidual G) ⊆ bidual G '' K := by
    rintro _ ⟨hy, x, rfl⟩
    exact ⟨x, h (hsub hy), rfl⟩
  refine mem_of_superset (ho.mem_nhds hu) (fun y hy => ?_)
  have := closure_minimal hs (hK.image (bidual G).continuous).isClosed
    (ho.inter_closure (show y ∈ _ from ⟨hy, hd y⟩))
  exact image_subset_range _ _ this

end OAI.Analysis.Langlands.Pontryagin
