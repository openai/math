module

public import OAI.NumberTheory.Langlands.Arch.Shell
public import OAI.NumberTheory.Langlands.TensorRep
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.Unimodular
import OAI.Topology.Langlands.SubgroupSecondCountable
import OAI.NumberTheory.Langlands.ModularCharacter
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shell inner products on finite tensor sums
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MGL HilbRep _root_.MeasureTheory
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ} [MeasurableSpace K] [BorelSpace K]

abbrev slice (n : ℕ) (a : ℝ) : Measure (MGL n K) := (localHaar n K).restrict (shell a)

lemma slice_right (g : MGL n K) :
    MeasurePreserving (· * g) (slice n 1) (slice n (detNorm g)) := by
  have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (localHaar n K)
  have := Unimodular.right (localHaar n K)
  have h : (· * g) ⁻¹' shell (detNorm g) = shell 1 := by
    ext x
    simp only [Set.mem_preimage, shell, Set.mem_Ico, map_mul]
    rw [show detNorm g ≤ detNorm x * detNorm g ↔ 1 ≤ detNorm x by
      simpa using mul_le_mul_iff_left₀ (detNorm_pos g) (b:=1) (c:=detNorm x)]
    rw [mul_lt_mul_iff_left₀ (detNorm_pos g), mul_one]
  unfold slice
  rw [← h]
  exact (measurePreserving_mul_right _ g).restrict_preimage
    (measurableSet_Ico.preimage continuous_detNorm.measurable)

/-- Encodes an integrable function and its integral. -/
def Value {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) (a : ℂ) :=
  Integrable f μ ∧ ∫ x, f x ∂μ = a

namespace Value

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} {a b : ℂ}

lemma add (hf : Value μ f a) (hg : Value μ g b) :
    Value μ (fun x => f x + g x) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

lemma sub (hf : Value μ f a) (hg : Value μ g b) :
    Value μ (fun x => f x - g x) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

lemma mul (hf : Value μ f a) (c : ℂ) :
    Value μ (fun x => c * f x) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul,hf.2]⟩

lemma mul_right (hf : Value μ f a) (c : ℂ) :
    Value μ (fun x => f x * c) (a * c) :=
  ⟨hf.1.mul_const c, by rw [integral_mul_const,hf.2]⟩

lemma zero : Value μ (fun _ => 0) 0 := ⟨integrable_zero ..,integral_zero ..⟩

end Value

/-- Coefficient. -/
def test {G : Type} [Group G] [TopologicalSpace G] (π : HilbRep G) (t v : π) (x : G) : ℂ :=
  ⟪t,π.ρ x v⟫_ℂ

lemma single_gram (π : HilbRep (MGL n K)) (h : ShellRegular (localHaar n K) π) :
    ∃ t, ∀ (v w : π) (a : ℝ), 0 < a →
      Value (slice n a) (fun x => ⟪test π t v x,test π t w x⟫_ℂ) ⟪v,w⟫_ℂ := by
  obtain ⟨T,H⟩ := h
  obtain ⟨t,rfl⟩ := (InnerProductSpace.toDual ℂ π).surjective T
  refine ⟨t,fun v w a ha => ?_⟩
  have d (u : π) : Value (slice n a) (fun x => (‖test π t u x‖:ℂ)^2) ((‖u‖:ℂ)^2) := by
    have e : (∫ x, (‖test π t u x‖:ℂ)^2 ∂slice n a) = (‖u‖:ℂ)^2 := by
      simpa only [Complex.ofReal_pow] using
        ((integral_complex_ofReal (μ:=slice n a) (f:=fun x => ‖test π t u x‖^2)).trans
          (congrArg Complex.ofReal (H u a ha)))
    refine ⟨?_,e⟩
    by_cases hu : u = 0
    · simp [hu,test]
    · by_contra hb
      rw [integral_undef hb] at e
      exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))) e.symm
  simp only [inner_eq_sum_norm_sq_div_four, div_eq_mul_inv]
  simpa only [test,map_add,map_sub,map_smul,inner_add_right,inner_sub_right,
    inner_smul_right,smul_eq_mul] using!
    (((d (v+w)).sub (d (v-w))).add
      (((d (v - (RCLike.I:ℂ) • w)).sub (d (v + (RCLike.I:ℂ) • w))).mul_right (RCLike.I:ℂ))).mul_right
      (4:ℂ)⁻¹

section
variable {G : Type} [Group G] [TopologicalSpace G] (π : HilbRep G) (t : π)

@[fun_prop] lemma continuous_test (v : π) : Continuous (test π t v) :=
  continuous_const.inner (π.continuous_ρ v)

lemma test_smul (a : ℂ) (v : π) (x : G) :
    test π t (a • v) x = a • test π t v x := by
  rw [test,test,map_smul,inner_smul_right,smul_eq_mul]

lemma test_mul (v : π) (x y : G) : test π t (π.ρ y v) x = test π t v (x*y) := by
  rw [test,test,map_mul]
  rfl

end

lemma Value.diagonal {G E : Type} [MeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : G → ℂ} {v : E} {μ : Measure G}
    (h : Value μ (fun x => ⟪f x,f x⟫_ℂ) ⟪v,v⟫_ℂ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ = ‖v‖ ^ 2 := by
  obtain ⟨i,e⟩ := h
  constructor
  · simpa only [inner_self_eq_norm_sq] using! i.re
  · rw [← inner_self_eq_norm_sq (𝕜:=ℂ), ← e, ← integral_re i]
    simp only [inner_self_eq_norm_sq]

variable {ι : Type} [Fintype ι] {d : ι → ℕ} (π : ∀ i, HilbRep (MGL (d i) K))

abbrev box (d : ι → ℕ) (a : ι → ℝ) : Measure (∀ i, MGL (d i) K) :=
  Measure.pi fun i => slice _ (a i)

abbrev algebraic : Submodule ℂ (tensor π) := Submodule.span ℂ (Set.range (tensorPure π))

lemma tensor_gram (h : ∀ i, ShellRegular (localHaar _ K) (π i)) :
    ∃ t, ∀ v ∈ algebraic π, ∀ w ∈ algebraic π, ∀ (a : ι → ℝ), (∀ i, 0 < a i) →
      Value (box d a) (fun x => ⟪test (tensor π) t v x,test (tensor π) t w x⟫_ℂ)
        ⟪v,w⟫_ℂ := by
  choose t gram using fun i => single_gram (π i) (h i)
  refine ⟨tensorPure π t,fun v hv w hw a ha => ?_⟩
  induction hv, hw using Submodule.span_induction₂ with
  | zero_left => simp [test,Value.zero]
  | zero_right => simp [test,Value.zero]
  | add_left _ _ _ _ _ _ p q =>
    simp only [test,map_add,inner_add_right,inner_add_left]
    exact p.add q
  | add_right _ _ _ _ _ _ p q =>
    simp only [test,map_add,inner_add_right]
    exact p.add q
  | smul_left _ _ _ _ _ p =>
    conv => enter [2,x]; rw [test_smul (tensor π)]
    simp only [inner_smul_left]
    exact p.mul _
  | smul_right _ _ _ _ _ p =>
    conv => enter [2,x]; rw [test_smul (tensor π)]
    simp only [inner_smul_right]
    exact p.mul _
  | mem_mem _ _ hx hy =>
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    let f i x := ⟪test (π i) (t i) (v i) x,test (π i) (t i) (w i) x⟫_ℂ
    have pair x :
        ⟪test (tensor π) (tensorPure π t) (tensorPure π v) x,
          test (tensor π) (tensorPure π t) (tensorPure π w) x⟫_ℂ = ∏ i, f i (x i) := by
      rw [test,test,ρ_tensorPure π, ρ_tensorPure π, inner_tensorPure π, inner_tensorPure π]
      simp [f,test,Finset.prod_mul_distrib]
    simp only [pair]
    rw [inner_tensorPure π]
    have p (i) : Value (slice _ (a i)) (f i) ⟪v i,w i⟫_ℂ := gram i _ _ _ (ha i)
    refine ⟨Integrable.fintype_prod_dep (fun i => (p i).1),?_⟩
    rw [box, integral_fintype_prod_eq_prod f]
    exact Finset.prod_congr rfl fun i _ => (p i).2

omit [MeasurableSpace K] [BorelSpace K] in
lemma stable (g) (v) (hv : v ∈ algebraic π) : (tensor π).ρ g v ∈ algebraic π := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,rfl⟩ := h
    rw [ρ_tensorPure π]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma box_right (g : ∀ i, MGL (d i) K) :
    MeasurePreserving (· * g) (box d 1) (box d fun i => detNorm (g i)) :=
  measurePreserving_pi _ _ (fun i => slice_right (g i))

end OAI.NumberTheory.Langlands.Arch.Spherical
