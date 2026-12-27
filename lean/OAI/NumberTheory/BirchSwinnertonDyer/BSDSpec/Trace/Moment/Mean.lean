module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Haar

/-! # Haar means and finite fixed-vector projection -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open MeasureTheory
open scoped BigOperators

variable {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

lemma mean_const (c : ℂ) : mean (fun _ : G => c) = c := by
  simp [mean]

private lemma int {f : G → ℂ} (h : Continuous f) : Integrable f (haarProb G) :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)


lemma mean_sub {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x - g x) = mean f - mean g :=
  integral_sub (int hf) (int hg)

lemma mean_add {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g :=
  integral_add (int hf) (int hg)

lemma mean_mul (c : ℂ) (f : G → ℂ) :
    mean (fun x => c * f x) = c * mean f :=
  integral_const_mul _ _

lemma mean_div (f : G → ℂ) (c : ℂ) :
    mean (fun x => f x / c) = mean f / c :=
  integral_div _ _

lemma mean_right {f : G → ℂ} (hf : Continuous f)
    {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → G) :
    mean f = mean (fun x => 𝔼 i, f (x * s i)) := by
  have he (i : ι) : mean (fun x => f (x * s i)) = mean f :=
    integral_mul_right_eq_self ..
  symm
  calc
    _ = 𝔼 i, mean (fun x => f (x * s i)) := by
      simp only [mean, Finset.expect, NNRat.smul_def]
      rw [integral_const_mul, integral_finsetSum]
      intro i _
      exact int (hf.comp (continuous_id.mul continuous_const))
    _ = _ := by simp [he]


omit [CompactSpace G] in
theorem lc_ker {M : Type*} [Monoid M] (π : G →* M)
    (ho : IsOpen (π.ker : Set G)) : IsLocallyConstant π := by
  rw [IsLocallyConstant.iff_exists_open]
  exact fun x => ⟨_, ho.preimage (continuous_const.mul continuous_id' (X := G) :
    Continuous (x⁻¹ * ·)), show x⁻¹ * x ∈ π.ker by simp,
    fun y (hy : π (x⁻¹*y) = 1) => by
      simpa [← map_mul] using congrArg (π x * ·) hy⟩

theorem mean_pi {D : Type} [Group D] [Fintype D] (π : G →* D)
    (hs : Function.Surjective π) (ho : IsOpen (π.ker : Set G)) (b : D → ℂ) :
    mean (fun x => b (π x)) = 𝔼 y, b y := by
  obtain ⟨s,h⟩ := hs.hasRightInverse
  rw [mean_right (f := fun x => b (π x)) ((lc_ker π ho).comp b).continuous s,
    ← mean_const (G := G) (𝔼 y, b y)]
  congr 1; funext x
  apply Fintype.expect_equiv (Equiv.mulLeft (π x))
  intro i; rw [map_mul, h i]; rfl

section Fixed
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]


/-- Identify the fixed vectors (also across universes). -/
def Fixed (ρ : Representation ℂ G E) (i : F →ₗ[ℂ] E) : Prop :=
  Function.Injective i ∧ ∀ x, (∃ y, i y = x) ↔ ∀ g, ρ g x = x

/-- There is a finite set of lifts that averages to trace on the fixed
space, uniformly for operators preserving the fixed space. -/
theorem Fixed.rule {ρ : Representation ℂ G E} {i : F →ₗ[ℂ] E}
    (h : Fixed ρ i) (hlc : IsLocallyConstant ρ) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (s : D → G),
      ∀ (T : Module.End ℂ E) (T' : Module.End ℂ F), (∀ y, T (i y) = i (T' y)) →
      (𝔼 d, LinearMap.trace ℂ _ (T * ρ (s d))) = LinearMap.trace ℂ _ T' := by
  let D := G ⧸ ρ.ker
  have : Finite D :=
    Subgroup.quotient_finite_of_isOpen _ (hlc {1})
  let := Fintype.ofFinite D
  let π : G →* D := QuotientGroup.mk' _
  obtain ⟨s,hs⟩ := (show Function.Surjective π from
    QuotientGroup.mk'_surjective _).hasRightInverse
  refine ⟨D, inferInstance, inferInstance, s, ?_⟩
  let P := (Fintype.card D : ℂ)⁻¹ • ∑ d, ρ (s d)
  have hp (g : G) : ρ g * P = P := by
    unfold P
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ fun d => ?_
    rw [← map_mul]
    exact congrArg (QuotientGroup.lift ρ.ker ρ le_rfl)
      (show π (g * s d) = π (s (π g * d)) by rw [map_mul, hs d, hs _])
  have hi (y : F) : P (i y) = i y := by
    have hi' := (h.2 _).mp ⟨y,rfl⟩
    have nz : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [P, LinearMap.sum_apply, hi', ← Nat.cast_smul_eq_nsmul ℂ, nz]
  obtain ⟨p,hpi⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.1)
  intro T T' he
  calc
    _ = LinearMap.trace ℂ _ (T * P) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
      simp only [P,mul_smul_comm,Finset.mul_sum,map_smul,map_sum,smul_eq_mul]
    _ = LinearMap.trace ℂ _ (i ∘ₗ (T' ∘ₗ p ∘ₗ P)) := by
      congr 1
      ext x
      obtain ⟨y,hy⟩ := (h.2 (P x)).mpr fun g => DFunLike.congr_fun (hp g) x
      change T (P x) = i (T' (p (P x)))
      rw [← hy, he, show p (i y) = y from DFunLike.congr_fun hpi y]
    _ = _ := by
      rw [LinearMap.trace_comp_comm']
      congr 1
      ext y
      change T' (p (P (i y))) = _
      rw [hi,show p (i y) = y from DFunLike.congr_fun hpi y]


theorem Fixed.trace {ρ : Representation ℂ G E} {i : F →ₗ[ℂ] E}
    (h : Fixed ρ i) (hlc : IsLocallyConstant ρ)
    (T : Module.End ℂ E) (T' : Module.End ℂ F)
    (he : ∀ y, T (i y) = i (T' y)) :
    mean (fun g => LinearMap.trace ℂ _ (T * ρ g)) = LinearMap.trace ℂ _ T' := by
  obtain ⟨D,_,_,s,e⟩ := h.rule hlc
  rw [mean_right (hf := ?_) (s := s)]
  · rw [← mean_const (G := G) (LinearMap.trace ℂ _ T')]
    congr 1; funext g
    simp only [map_mul, ← mul_assoc]
    exact e _ _ fun y => by
      rw [Module.End.mul_apply,(h.2 _).mp ⟨y,rfl⟩ g,he]
  · exact (hlc.comp (fun x => LinearMap.trace ℂ _ (T*x))).continuous

theorem Fixed.rank {ρ : Representation ℂ G E} {i : F →ₗ[ℂ] E}
    (h : Fixed ρ i) (hlc : IsLocallyConstant ρ) :
    mean (fun g => LinearMap.trace ℂ _ (ρ g)) = Module.finrank ℂ F := by
  simpa using h.trace hlc 1 1 fun _ => rfl

/-- Average along an open kernel. -/
theorem mean_inner {D : Type} [Group D] [Fintype D]
    (ρ : Representation ℂ G E) (hlc : IsLocallyConstant ρ)
    (π : G →* D) (hs : Function.Surjective π) (ho : IsOpen (π.ker : Set G))
    (i : F →ₗ[ℂ] E) (h : Fixed (ρ.comp π.ker.subtype) i)
    (T : D → Module.End ℂ F)
    (he : ∀ g y, ρ g (i y) = i (T (π g) y)) (b : D → ℂ) :
    mean (fun g => b (π g) * LinearMap.trace ℂ _ (ρ g)) =
      𝔼 d, LinearMap.trace ℂ _ (T d) * b d := by
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (π.ker.isClosed_of_isOpen ho).isCompact
  obtain ⟨I,_,_,s,e⟩ := h.rule (hlc.comp_continuous continuous_subtype_val)
  have hp (j : I) : π (s j) = 1 := (s j).property
  rw [mean_right (hf := ?_) (s := fun j => (s j : G)),
    ← mean_pi π hs ho (fun d => LinearMap.trace ℂ _ (T d) * b d)]
  · congr 1; funext g
    simp only [map_mul, hp, mul_one]
    rw [← Finset.mul_expect, mul_comm]
    congr 1
    exact e _ _ (he g)
  · exact ((lc_ker π ho).comp b).continuous.mul
      (hlc.comp (LinearMap.trace ℂ _)).continuous

end Fixed

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
