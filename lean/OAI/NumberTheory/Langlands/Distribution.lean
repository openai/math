module

public import OAI.NumberTheory.Langlands.DistributionDefs
import OAI.LieTheory.Langlands.Ops

/-!
# Elementary properties of group tests and distributions
-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open Function Set Filter
open scoped ContDiff Topology ComplexConjugate

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace IsGroupTest

variable {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedRing A] [NormedAlgebra ℝ A]
  {f g : G → E}

lemma zero : IsGroupTest (0 : G → E) := ⟨isC_const, .zero⟩

lemma add (hf : IsGroupTest f) (hg : IsGroupTest g) : IsGroupTest (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.hasCompactSupport.add hg.hasCompactSupport⟩

lemma neg (hf : IsGroupTest f) : IsGroupTest (-f) :=
  ⟨hf.smooth.neg, hf.hasCompactSupport.neg⟩

lemma sub (hf : IsGroupTest f) (hg : IsGroupTest g) : IsGroupTest (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.hasCompactSupport.sub hg.hasCompactSupport⟩

lemma const_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (c : R) (hf : IsGroupTest f) : IsGroupTest (c • f) :=
  ⟨hf.smooth.const_smul c, hf.hasCompactSupport.smul_left (f := fun _ => c)⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → G → E} (h : ∀ i ∈ s, IsGroupTest (f i)) :
    IsGroupTest (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : IsGroupTest (0 : G → E))
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma mul_left {f g : G → A} (hf : Smooth f) (hg : IsGroupTest g) : IsGroupTest (f * g) :=
  ⟨hf.mul hg.smooth, hg.hasCompactSupport.mul_left⟩

lemma mul_right {f g : G → A} (hf : IsGroupTest f) (hg : Smooth g) : IsGroupTest (f * g) :=
  ⟨hf.smooth.mul hg, hf.hasCompactSupport.mul_right⟩

section
variable [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]

lemma smul_left {f : G → A} (hf : Smooth f) (hg : IsGroupTest g) : IsGroupTest (f • g) :=
  ⟨hf.smul hg.smooth, hg.hasCompactSupport.smul_left⟩

lemma smul_right {f : G → A} (hf : IsGroupTest f) (hg : Smooth g) : IsGroupTest (f • g) :=
  ⟨hf.smooth.smul hg, hf.hasCompactSupport.smul_right⟩

end

lemma clm (hf : IsGroupTest f) (φ : E →L[ℝ] F) : IsGroupTest (fun x => φ (f x)) :=
  ⟨hf.smooth.clm φ, hf.hasCompactSupport.comp_left (map_zero φ)⟩

lemma re {f : G → ℂ} (hf : IsGroupTest f) : IsGroupTest (fun x => (f x).re) :=
  hf.clm Complex.reCLM

lemma im {f : G → ℂ} (hf : IsGroupTest f) : IsGroupTest (fun x => (f x).im) :=
  hf.clm Complex.imCLM

lemma «conj» {f : G → ℂ} (hf : IsGroupTest f) : IsGroupTest (fun x => conj (f x)) :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

lemma ofReal {f : G → ℝ} (hf : IsGroupTest f) : IsGroupTest (fun x => (f x : ℂ)) :=
  hf.clm Complex.ofRealCLM

variable [IsMatrixLie G] [IsMatrixLie H]

lemma continuous (hf : IsGroupTest f) : Continuous f := hf.smooth.continuous

lemma comp_hom (hf : IsGroupTest f) (φ : H →ₜ* G) (hφ : IsProperMap φ) :
    IsGroupTest (fun x => f (φ x)) := by
  refine ⟨hf.smooth.comp_hom φ, ?_⟩
  exact .of_support_subset_isCompact (hφ.isCompact_preimage hf.hasCompactSupport)
    (fun _ hx => subset_tsupport f hx)

lemma comp_inv (hf : IsGroupTest f) : IsGroupTest (fun x => f x⁻¹) :=
  ⟨hf.smooth.comp_inv, hf.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)⟩

lemma comp_mul_left (hf : IsGroupTest f) (a : G) : IsGroupTest (fun x => f (a * x)) :=
  ⟨hf.smooth.comp_mul_left a, hf.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a)⟩

lemma comp_mul_right (hf : IsGroupTest f) (a : G) : IsGroupTest (fun x => f (x * a)) :=
  ⟨hf.smooth.comp_mul_right a, hf.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight a)⟩

lemma comp_conj (hf : IsGroupTest f) (a : G) : IsGroupTest (fun x => f (a * x * a⁻¹)) :=
  (hf.comp_mul_right _).comp_mul_left _

end IsGroupTest

namespace IsGroupDistribution

variable {L : (G → ℂ) → ℂ} {f g : G → ℂ}

lemma zero (h : IsGroupDistribution L) : L 0 = 0 := by
  simpa using h.smul 0 .zero

lemma neg (h : IsGroupDistribution L) (hf : IsGroupTest f) : L (-f) = -L f := by
  simpa using h.smul (-1) hf

lemma sub (h : IsGroupDistribution L) (hf : IsGroupTest f) (hg : IsGroupTest g) :
    L (f - g) = L f - L g := by
  rw [sub_eq_add_neg, h.add hf hg.neg, h.neg hg, sub_eq_add_neg]

lemma sum (h : IsGroupDistribution L) {ι : Type*} {s : Finset ι} {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, IsGroupTest (f i)) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h.zero
  | insert i s hi ih =>
      have hf' : ∀ j ∈ s, IsGroupTest (f j) := fun j hj => hf _ (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        h.add (hf i (Finset.mem_insert_self ..)) (.sum hf'), ih hf']

lemma tendsto_zero (h : IsGroupDistribution L) {ι : Type*} {l : Filter ι}
    {f : ι → G → ℂ} {K : Set G} (hK : IsCompact K)
    (hf : ∀ᶠ i in l, IsGroupTest (f i) ∧ support (f i) ⊆ K)
    (ht : ∀ n, Tendsto (fun i => smoothNorm n (f i)) l (𝓝 0)) :
    Tendsto (fun i => L (f i)) l (𝓝 0) := by
  obtain ⟨n, C, hb⟩ := h.bounded hK
  apply squeeze_zero_norm' (a := fun i => C * smoothNorm n (f i))
  · exact hf.mono fun _ hi => hb hi.1 hi.2
  · simpa only [mul_zero] using (ht n).const_mul C

lemma tendsto (h : IsGroupDistribution L) {ι : Type*} {l : Filter ι}
    {f : ι → G → ℂ} {K : Set G} (hK : IsCompact K)
    (hf : ∀ᶠ i in l, IsGroupTest (f i) ∧ support (f i) ⊆ K) (hg : IsGroupTest g)
    (ht : ∀ n, Tendsto (fun i => smoothNorm n (f i - g)) l (𝓝 0)) :
    Tendsto (fun i => L (f i)) l (𝓝 (L g)) := by
  have t : Tendsto (fun i => L (f i - g)) l (𝓝 0) := by
    refine h.tendsto_zero (hK.union hg.hasCompactSupport) ?_ ht
    exact hf.mono fun _ hi => ⟨hi.1.sub hg, (support_sub ..).trans
      (union_subset_union hi.2 (subset_tsupport g))⟩
  exact tendsto_sub_nhds_zero_iff.mp (t.congr' (hf.mono fun _ hi => h.sub hi.1 hg))

end IsGroupDistribution

end OAI.NumberTheory.Langlands
