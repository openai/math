module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

/-!
# Archimedean arithmetic on the words

Fix integral basis coordinates. Use also the archimedean components
indexed by infinite places. Work with the sup norm over places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField


variable (E : Type) [Field E] [NumberField E] [Places E]

abbrev deg : ℕ := Module.finrank ℚ E

/-- Completion, using the BSD places model. -/
abbrev PlaceField {E : Type} [Field E] [NumberField E] [Places E]
    (j : InfinitePlace E) := (IPlace.equivInfinite.symm j).Completion

/-- Realified coefficient ring. -/
abbrev Arch := ∀ j : InfinitePlace E, PlaceField j

namespace Arch

variable {E}

/-- Simultaneous archimedean embedding. -/
def embed : 𝓞 E →+* Arch E :=
  (algebraMap E (Arch E)).comp (algebraMap (𝓞 E) E)

lemma embed_norm (x : 𝓞 E) (j : InfinitePlace E) :
    ‖embed x j‖ = j (x : E) := by
  let v := IPlace.equivInfinite.symm j
  have e : v.toInfinite = j := IPlace.equivInfinite.apply_symm_apply j
  exact (v.norm_eq x).trans (by rw [e])

lemma embed_ne {x : 𝓞 E} (hx : x ≠ 0) (j : InfinitePlace E) :
    embed x j ≠ 0 := by
  let v := IPlace.equivInfinite.symm j
  exact (map_ne_zero (algebraMap E v.Completion)).mpr
    (RingOfIntegers.coe_eq_zero_iff.not.mpr hx)

lemma arch_lift (j : InfinitePlace E) (ι : E →+* ℂ) (h : InfinitePlace.mk ι = j) :
    ∃ f : PlaceField j →ₐ[ℝ] ℂ,
      (∀ x : 𝓞 E, f (embed x j) = ι x) ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧
      ∀ z : ℂ, z ∈ Set.range f ↔ (j.IsReal → z.im = 0) := by
  let v := IPlace.equivInfinite.symm j
  have e : v.toInfinite = j := IPlace.equivInfinite.apply_symm_apply j
  obtain ⟨f, hf⟩ : ∃ f : PlaceField j →ₐ[ℝ] ℂ, ∀ x : 𝓞 E, f (embed x j) = ι x := by
    have eq : InfinitePlace.mk v.complexEmbedding = InfinitePlace.mk ι :=
      v.mk_complexEmbedding.trans (e.trans h.symm)
    rcases InfinitePlace.mk_eq_iff.mp eq with rfl | rfl
    · exact ⟨v.complexCompletion, fun _ => rfl⟩
    · exact ⟨Complex.conjAe.toAlgHom.comp v.complexCompletion, fun _ => rfl⟩
  refine ⟨f, hf, norm_algHom_of_finite _, fun z => ?_⟩
  have hr : j.IsReal ↔ v.IsReal := by rw [← e]
  rw [hr]
  by_cases h : v.IsReal
  · rw [imp_iff_right h]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := (v.isReal_iff_bijective.mp h).2 x
      rw [f.commutes]
      rfl
    · intro hi
      exact ⟨_, (f.commutes z.re).trans (Complex.ext rfl hi.symm)⟩
  · simp only [h, false_implies, iff_true]
    exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) ((v.localDegree_eq_two_iff.mpr h).trans
        Complex.finrank_real_complex.symm)).mp f.injective) z

lemma one_le_norm_embed {x : 𝓞 E} (hx : x ≠ 0) : 1 ≤ ‖embed x‖ := by
  by_contra! h
  have l (w : InfinitePlace E) : w x < 1 := by
    rw [← embed_norm]
    exact lt_of_le_of_lt (norm_le_pi_norm _ _) h
  let w := Classical.ofNonempty (α := InfinitePlace E)
  exact (l w).not_ge (InfinitePlace.one_le_of_lt_one hx (fun {_} _ => l _))

variable (E)

/-- Archimedean coordinates simultaneously rectifying the integral lattice. -/
structure Coordinates where
  coords : Arch E ≃L[ℝ] (Fin (deg E) → ℝ)
  ints : 𝓞 E ≃+ (Fin (deg E) → ℤ)
  agrees (x : 𝓞 E) (i) : coords (embed x) i = ints x i

open Module

lemma finrank_arch : Module.finrank ℝ (Arch E) = deg E := by
  rw [Module.finrank_pi_fintype, deg, ← InfinitePlace.sum_mult_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v := IPlace.equivInfinite.symm j
  have e : v.toInfinite = j := IPlace.equivInfinite.apply_symm_apply j
  exact v.localDegree_eq_mult.trans (congrArg InfinitePlace.mult e)

instance : Nonempty (Coordinates E) := by
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 E) (RingOfIntegers.rank E)
  let L : (Fin (deg E) → ℝ) →ₗ[ℝ] Arch E :=
    Fintype.linearCombination ℝ (embed ∘ b)
  have int (x : 𝓞 E) : L (fun i => b.equivFun x i) = embed x := by
    rw [Fintype.linearCombination_apply]
    simp only [Function.comp_apply, Basis.equivFun_apply, Int.cast_smul_eq_zsmul,
      ← map_zsmul, ← map_sum, Basis.sum_repr]
  have sur : Function.Surjective L := by
    intro y
    have dense : DenseRange (algebraMap E (Arch E)) :=
      IPlace.denseRange_pi _ IPlace.equivInfinite.symm.injective
    refine dense.induction_on (p := fun y => y ∈ L.range) y
      L.range.closed_of_finiteDimensional ?_
    intro x
    rw [← (integralBasis E).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [integralBasis_apply, map_rat_smul]
    exact ((L.range.restrictScalars ℚ).smul_mem _ (show embed _ ∈ L.range from ⟨_, int _⟩))
  have inj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_arch])).mpr sur
  let e := (LinearEquiv.ofBijective L ⟨inj,sur⟩).toContinuousLinearEquiv
  refine ⟨e.symm, b.equivFun.toAddEquiv, fun x i => ?_⟩
  exact congrFun (e.symm_apply_eq.mpr (int x).symm) i

def basis : Coordinates E := Classical.ofNonempty
def coords := (basis E).coords

/-- Integral basis elements. -/
def intBasis (i : Fin (deg E)) : 𝓞 E :=
  (basis E).ints.symm (Pi.single i 1)

lemma expansion (x : Arch E) :
    ∑ i, coords E x i • embed (intBasis E i) = x := by
  apply (basis E).coords.injective
  rw [map_sum]
  ext i
  simp [map_smul, Finset.sum_apply, Coordinates.agrees, intBasis, Pi.single_apply, coords]

variable {E}

/-- Round in a half-open cell. -/
def cut (x : Arch E) : 𝓞 E :=
  (basis E).ints.symm (fun i => ⌊coords E x i⌋)

@[simp] lemma cut_zero : cut (0 : Arch E) = 0 := by
  simp [cut]
  rfl

lemma cut_add (x : Arch E) (y : 𝓞 E) :
    cut (x + embed y) = cut x + y := by
  apply (basis E).ints.injective
  ext
  simp only [cut, AddEquiv.apply_symm_apply, map_add, coords, Pi.add_apply, Coordinates.agrees,
    Int.floor_add_intCast]

lemma cut_measurable [MeasurableSpace (Arch E)] [OpensMeasurableSpace (Arch E)] (s : Set (𝓞 E)) :
    MeasurableSet (cut ⁻¹' s) := by
  let c : Arch E → Fin (deg E) → ℤ := fun x i => ⌊coords E x i⌋
  have m : Measurable c := .of_eval fun i =>
    Int.floor_mono.measurable.comp
      ((continuous_apply i).comp (coords E).continuous).measurable
  exact m (MeasurableSet.of_discrete (s := (basis E).ints.symm ⁻¹' s))

variable (E)

/-- Common norm constant for coordinates, roundoff and cardinality. -/
def apron : ℝ :=
  4 * (1 + ‖(coords E).toContinuousLinearMap‖ + ‖(coords E).symm.toContinuousLinearMap‖)

private lemma coords_op :
    ‖(coords E).toContinuousLinearMap‖ ≤ apron E / 4 := by
  unfold apron
  linarith [norm_nonneg (coords E).symm.toContinuousLinearMap]

lemma apron_ge : 2 ≤ apron E := by
  unfold apron
  linarith [norm_nonneg (coords E).toContinuousLinearMap,
    norm_nonneg (coords E).symm.toContinuousLinearMap]

lemma coords_le (x : Arch E) :
    ‖coords E x‖ ≤ apron E * ‖x‖ := by
  exact ((coords E).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((coords_op E).trans (by linarith [apron_ge E])) (norm_nonneg _))

lemma coords_symm_le (x : Fin (deg E) → ℝ) :
    ‖(coords E).symm x‖ ≤ apron E * ‖x‖ := by
  refine ((coords E).symm.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold apron
  linarith [norm_nonneg (coords E).toContinuousLinearMap,
    norm_nonneg (coords E).symm.toContinuousLinearMap]

lemma cut_le (x : Arch E) : ‖embed (cut x) - x‖ ≤ apron E := by
  have h := coords_symm_le E (coords E (embed (cut x) - x))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  refine h.trans (mul_le_of_le_one_right (by linarith [apron_ge E]) ?_)
  rw [map_sub, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Pi.sub_apply, coords, Coordinates.agrees, cut, AddEquiv.apply_symm_apply]
  let t := coords E x i
  change |(⌊t⌋ : ℝ) - t| ≤ 1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
  linarith [Int.lt_floor_add_one t]

private lemma small {r : ℝ} {x : 𝓞 E} (hx : ‖embed x‖ ≤ r) :
    (basis E).ints x ∈ Fintype.piFinset (fun _ : Fin (deg E) =>
      Finset.Icc (-⌊apron E / 4 * r⌋) ⌊apron E / 4 * r⌋) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs, ← Coordinates.agrees]
  exact (norm_le_pi_norm _ _).trans
    (((coords E).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (coords_op E) hx (norm_nonneg _) (by linarith [apron_ge E])))

lemma finite_box (r : ℝ) : Set.Finite {x : 𝓞 E | ‖embed x‖ ≤ r} := by
  refine ((Finset.finite_toSet _).preimage (basis E).ints.injective.injOn).subset
    (fun x hx => small E hx)

/-- Integral carry list. -/
def box (r : ℝ) : Finset (𝓞 E) := (finite_box E r).toFinset

variable {E}

lemma mem_box {r : ℝ} {x : 𝓞 E} : x ∈ box E r ↔ ‖embed x‖ ≤ r :=
  Set.Finite.mem_toFinset _

variable (E)

lemma box_card {r : ℝ} (hr : 1 ≤ r) :
    (box E r).card ≤ (apron E * r) ^ deg E := by
  let N := ⌊apron E / 4 * r⌋
  have hN : 0 ≤ N := Int.floor_nonneg.mpr (mul_nonneg (by linarith [apron_ge E]) (by linarith))
  have h := Finset.card_le_card_of_injOn (s := box E r) (basis E).ints
    (fun x hx => small E (mem_box.mp hx)) (basis E).ints.injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc] at h
  refine ((Nat.cast_le (α := ℝ)).mpr h).trans ?_
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by change 0 ≤ N + 1 - -N; omega)]
  push_cast
  nlinarith [Int.floor_le (apron E / 4 * r), apron_ge E]

end Arch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
