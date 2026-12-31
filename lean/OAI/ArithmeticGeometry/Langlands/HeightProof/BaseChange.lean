module

public import OAI.NumberTheory.Langlands.WeilHeight
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Independence of ambient field for absolute logarithmic height

Compute using integral coordinates. Reduce the nonarchimedean part of the
height to an ideal norm, and count the extensions of each complex embedding
for the archimedean part.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.HeightProof

open NumberTheory.Langlands

open NumberField Real Finset Height Module

variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
variable {ι : Type} [Finite ι]

lemma integral_formula {x : ι → 𝓞 E} (hx : (fun i => (x i : E)) ≠ 0) :
    logHeight (fun i => (x i : E)) =
      (∑ σ : E →+* ℂ, log (⨆ i, ‖σ (x i)‖)) - log (Ideal.span (Set.range x)).absNorm := by
  classical
  have hne : x ≠ 0 := by rintro rfl; exact hx rfl
  have h := absNorm_mul_finprod_finitePlace_eq_one hne
  have hn : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one h
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hs (σ : E →+* ℂ) : (⨆ i, ‖σ (x i)‖) ≠ 0 :=
    ((norm_pos_iff.mpr <| (map_ne_zero σ).mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)).ne'
  rw [eq_sub_iff_add_eq, logHeight_eq_log_mulHeight,
    ← log_mul (mulHeight_pos _).ne' hn, ← log_prod (fun σ _ => hs σ),
    NumberField.mulHeight_eq hx, mul_assoc, (mul_comm _ (↑(Ideal.absNorm _) : ℝ)).trans h,
    mul_one]
  apply congrArg log
  simpa only [prod_const, InfinitePlace.card_filter_mk_eq, InfinitePlace.apply] using
    (prod_fiberwise' univ InfinitePlace.mk (fun v => ⨆ i, v (x i : E)))

section Extension
variable [Algebra E F]

private lemma sum_comp (F : Type) [Field F] [NumberField F] [Algebra E F]
    (f : (E →+* ℂ) → ℝ) :
    ∑ σ : F →+* ℂ, f (σ.comp (algebraMap E F)) = finrank E F * ∑ τ, f τ := by
  classical
  rw [← sum_fiberwise' _ (fun σ : F →+* ℂ => σ.comp (algebraMap E F)) f, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  let := τ.toAlgebra
  let e : {σ : F →+* ℂ // σ.comp (algebraMap E F) = τ} ≃ (F →ₐ[E] ℂ) := {
    toFun := fun σ => { σ.val with commutes' := RingHom.congr_fun σ.prop }
    invFun := fun f => ⟨f.toRingHom, RingHom.ext (fun y => f.commutes y)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [sum_const, nsmul_eq_mul, ← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card]

private lemma norm_map (I : Ideal (𝓞 E)) :
    (I.map (algebraMap (𝓞 E) (𝓞 F))).absNorm = I.absNorm ^ finrank E F := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F]

private lemma logHeight_extension_integral {x : ι → 𝓞 E} (hx : (fun i => (x i : E)) ≠ 0) :
    logHeight (fun i => algebraMap E F (x i)) = finrank E F * logHeight (fun i => (x i : E)) := by
  let y := algebraMap (𝓞 E) (𝓞 F) ∘ x
  have hyx (i) : (y i : F) = algebraMap E F (x i) := rfl
  have hy : (fun i => (y i : F)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simp_rw [hyx]
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero (algebraMap E F)).mpr hi⟩
  have hm : Ideal.span (Set.range y) =
      (Ideal.span (Set.range x)).map (algebraMap (𝓞 E) (𝓞 F)) := by
    rw [Ideal.map_span, ← Set.range_comp]
  simp_rw [← hyx]
  rw [integral_formula hx, integral_formula hy, hm, norm_map, Nat.cast_pow, log_pow, mul_sub]
  simp_rw [hyx]
  apply congrArg (· - _)
  simpa only [RingHom.comp_apply] using
    (sum_comp (E := E) F (fun τ => log (⨆ i, ‖τ (x i)‖)))

private lemma logHeight_extension (x : ι → E) :
    logHeight (algebraMap E F ∘ x) = finrank E F * logHeight x := by
  by_cases hx : x = 0
  · have h : algebraMap E F ∘ x = 0 := by ext; simp [hx]
    rw [h, hx, logHeight_zero, logHeight_zero, mul_zero]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) x
  choose y hy using hb
  let c := (b.val : E)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have h (i) : (y i : E) = c * x i := hy i
  have h₁ : c • x = fun i => (y i : E) := funext fun i => (h i).symm
  have h₂ : algebraMap E F c • (algebraMap E F ∘ x) = fun i => algebraMap E F (y i) :=
    funext fun i => by rw [h, map_mul]; rfl
  rw [← logHeight_smul_eq_logHeight x hc,
    ← logHeight_smul_eq_logHeight _ ((map_ne_zero (algebraMap E F)).mpr hc), h₁, h₂]
  apply logHeight_extension_integral
  rw [← h₁]
  exact smul_ne_zero hc hx

end Extension

private lemma baseChange (f : E →+* F) (x : ι → E) :
    logHeight (f ∘ x) / finrank ℚ F = logHeight x / finrank ℚ E := by
  let := f.toAlgebra
  change logHeight (algebraMap E F ∘ x) / _ = _
  rw [logHeight_extension, ← finrank_mul_finrank ℚ E F, Nat.cast_mul,
    mul_comm (finrank ℚ E : ℝ), mul_div_mul_left]
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

open IntermediateField

private noncomputable def tuple (x : ι → K) (i : ι) : adjoin ℚ (Set.range x) :=
  ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩

private lemma nf_tuple (x : ι → K) :
    NumberField (adjoin ℚ (Set.range x)) ↔ ∀ i, IsIntegral ℚ (x i) := by
  constructor
  · intro h i
    exact IsIntegral.map (adjoin ℚ (Set.range x)).val (.of_finite ℚ (tuple x i))
  · intro h
    have := finiteDimensional_adjoin (S := Set.range x)
      (by rintro _ ⟨i, rfl⟩; exact h i)
    exact NumberField.of_module_finite ℚ _

omit [Finite ι] in
private lemma proj_tuple (x : ι → K) [h : NumberField (adjoin ℚ (Set.range x))] :
    projHeight x =
      logHeight (tuple x) / finrank ℚ (adjoin ℚ (Set.range x)) := by
  simp only [projHeight, dite_eq_left h]
  rfl

lemma proj_tuple_zero (x : ι → K) (h : ¬ ∀ i, IsIntegral ℚ (x i)) :
    projHeight x = 0 := by
  simp only [projHeight, dite_eq_right ((nf_tuple x).not.mpr h)]

lemma projHeight_eq (x : ι → E) :
    projHeight x = logHeight x / finrank ℚ E := by
  rw [proj_tuple]
  exact (baseChange (adjoin ℚ (Set.range x)).val.toRingHom (tuple x)).symm

lemma projHeight_map (f : K →+* L) (x : ι → K) :
    projHeight (f ∘ x) = projHeight x := by
  have h : (∀ i, IsIntegral ℚ ((f ∘ x) i)) ↔ ∀ i, IsIntegral ℚ (x i) :=
    forall_congr' fun _ => isIntegral_algHom_iff f.toRatAlgHom f.injective
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := (nf_tuple _).mpr hx
    have := (nf_tuple _).mpr (h.mpr hx)
    rw [proj_tuple, proj_tuple]
    let S := adjoin ℚ (Set.range x)
    let T := adjoin ℚ (Set.range (f ∘ x))
    have he : S ≤ T.comap f.toRatAlgHom := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact (tuple (f ∘ x) i).prop
    let g : S →+* T :=
      RingHom.codRestrict (f.comp S.val.toRingHom) T (fun z => he z.prop)
    exact baseChange g (tuple x)
  · rw [proj_tuple_zero x hx, proj_tuple_zero _ (h.not.mpr hx)]

lemma weilHeight_eq (x : E) :
    weilHeight x = logHeight₁ x / finrank ℚ E := by
  rw [weilHeight, projHeight_eq, logHeight₁_eq_logHeight]

lemma weilHeight_map (f : K →+* L) (x : K) :
    weilHeight (f x) = weilHeight x := by
  have h : ![f x, 1] = f ∘ ![x, 1] := by ext i; fin_cases i <;> simp
  rw [weilHeight, weilHeight, h, projHeight_map]

end OAI.ArithmeticGeometry.Langlands.HeightProof
