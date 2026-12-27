module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

/-!
# Localization and restriction

For a place `w` of `L` over a place `v` of `K`, fix prolongations
on algebraic closures: `i` globally (`K` to `L`) and `j` locally
(at the completions). These need not commute with our fixed prolongations
at `v` and `w`, but there is a `σ : GalAbs K` witnessing compatibility
(`Square`, `IsCompletionTower.exists_square`). Then

* restricting along `i`, followed by conjugating by `σ`, makes
  the square on Galois groups Cartesian (`Square.restrict_loc`,
  `Square.mem_range_iff`).
* `σ` determines a double coset corresponding to `w` (decomposition
  group acting on left, restriction image on right; `Square.over_iff`).

One may select `i` to make `σ` trivial (`exists_square_one`).
Strict compatibility implies equality of absolute values across `i`
(`Square.absClosure_one`); conversely, such equality is sufficient upon
choosing `j` appropriately (`exists_square_of_abs`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open scoped LocalNorm PlaceNorm
open GalAbs

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

namespace Place

variable {v : Place K} {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)

omit [Algebra K L] in
private lemma norm_liftCompletion (x) : ‖j x‖ = ‖x‖ := by
  let : NormedAlgebra v.Completion (AlgebraicClosure w.Completion) :=
    { (inferInstance : Algebra v.Completion (AlgebraicClosure w.Completion)) with
      norm_smul_le := by
        intro r x
        rw [Algebra.smul_def, norm_mul,
          IsScalarTower.algebraMap_apply v.Completion w.Completion (AlgebraicClosure w.Completion),
          norm_algebraMap' _ (algebraMap v.Completion w.Completion r), norm_algebraMap' _ r] }
  exact norm_algHom j x

lemma prolong_algebraMap (v : Place K) (x : K) :
    v.prolong (algebraMap K _ x) =
      algebraMap _ _ (algebraMap K v.Completion x) :=
  (v.prolong.commutes x).trans (IsScalarTower.algebraMap_apply K v.Completion _ x)

/-- Compatibility of a global prolongation `i` and local prolongation `j`,
up to `σ`. See `restrict_loc` and `over_iff` for the Galois square and
double coset orientation associated with this convention. -/
structure Square (v : Place K) (w : Place L) [NormedAlgebra v.Completion w.Completion]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
    (σ : GalAbs K) : Prop where
  comm (x : AlgebraicClosure K) : j (v.prolong (σ x)) = w.prolong (i x)

namespace Square
variable {i j} {σ : GalAbs K} (s : v.Square w i j σ)
include s

lemma tower : v.IsCompletionTower w := by
  constructor
  intro x
  have hx := s.comm (algebraMap K _ x)
  rw [AlgEquiv.commutes, prolong_algebraMap, AlgHom.commutes, AlgHom.commutes,
    IsScalarTower.algebraMap_apply v.Completion w.Completion,
    IsScalarTower.algebraMap_apply K L (AlgebraicClosure L), prolong_algebraMap] at hx
  exact (algebraMap _ _).injective hx

lemma absClosure_eq (x) : v.absClosure (σ x) = w.absClosure (i x) := by
  rw [absClosure_apply, ← norm_liftCompletion j, s.comm, absClosure_apply]

lemma over : v.over (σ.toAlgHom.comp (embedding i)) = w :=
  ext_abs fun x => by
    rw [abs_over, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, s.absClosure_eq,
      embedding_commutes, absClosure_algebraMap]

lemma restrict_loc (τ : GalAbs w.Completion) :
    σ * restrict i (w.loc τ) * σ⁻¹ = v.loc (restrict j τ) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine AlgEquiv.ext fun x => embedding_injective v.prolong (embedding_injective j ?_)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, loc_apply, s.comm, restrict_apply,
    restrict_apply, s.comm, loc_apply]

lemma mem_decomp_iff (τ : GalAbs L) :
    σ * restrict i τ * σ⁻¹ ∈ v.decomp ↔ τ ∈ w.decomp := by
  constructor
  · rw [v.mem_decomp_iff, w.mem_decomp_iff]
    intro h y
    obtain ⟨x,rfl⟩ := lift_surjective i y
    specialize h (σ x)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      show σ⁻¹ (σ x) = x by simp, s.absClosure_eq, s.absClosure_eq,
      restrict_apply] at h
    exact h
  · rintro ⟨τ, rfl⟩
    exact ⟨_,(s.restrict_loc τ).symm⟩

lemma mem_range_iff (τ : GalAbs v.Completion) :
    σ⁻¹ * v.loc τ * σ ∈ (restrict i).range ↔ τ ∈ (restrict j).range := by
  constructor
  · rintro ⟨α,hα⟩
    change restrict i α = _ at hα
    have e : σ * restrict i α * σ⁻¹ = v.loc τ := by
      rw [hα]
      group
    have : α ∈ w.decomp := (s.mem_decomp_iff α).mp ⟨_, e.symm⟩
    obtain ⟨α,rfl⟩ := this
    exact ⟨α,v.loc_injective ((s.restrict_loc α).symm.trans e)⟩
  · rintro ⟨τ,rfl⟩
    change σ⁻¹ * v.loc (restrict j τ) * σ ∈ _
    rw [← s.restrict_loc]
    exact ⟨w.loc τ, by change restrict i _ = _; group⟩

/-- Double coset membership. -/
lemma over_iff (τ : GalAbs K) :
    v.over (τ.toAlgHom.comp (embedding i)) = w ↔
      ∃ α β, τ = v.loc α * σ * restrict i β := by
  constructor
  · intro h
    obtain ⟨_,⟨α,rfl⟩,hα⟩ := v.over_eq_iff.mp (s.over.trans h.symm)
    have h' : (v.loc α * σ)⁻¹ * τ ∈ (restrict i).range :=
      (mem_range_restrict _ _).mpr fun x => by
        have hx : (v.loc α * σ) (embedding i x) = τ (embedding i x) := hα x
        rw [AlgEquiv.mul_apply, ← hx]
        simp
    obtain ⟨β,hβ⟩ := h'
    exact ⟨α, β, (inv_mul_eq_iff_eq_mul.mp hβ.symm)⟩
  · rintro ⟨α, β, rfl⟩
    refine Eq.trans ?_ s.over
    symm
    refine v.over_eq_iff.mpr ⟨_,⟨α,rfl⟩,fun x => ?_⟩
    change v.loc α (σ (embedding i x)) = v.loc α (σ (restrict i β (embedding i x)))
    rw [restrict_embedding]

end Square

namespace IsCompletionTower

private lemma aux {F E A : Type*} [Field F] [Field E] [Field A] [Algebra F E]
    [Normal F E] (f g : E →+* A)
    (h : ∀ x, f (algebraMap F E x) = g (algebraMap F E x)) :
    ∃ σ : Gal(E/F), ∀ x, f (σ x) = g x :=
  letI := (g.comp (algebraMap F E)).toAlgebra
  exists_gal_precomp ({ f with commutes' := h } : E →ₐ[F] A)
    { g with commutes' := fun _ => rfl }

lemma exists_square (h : v.IsCompletionTower w)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion) :
    ∃ σ, v.Square w i j σ := by
  obtain ⟨σ,hσ⟩ := aux (F := K) (j.toRingHom.comp v.prolong.toRingHom)
    (w.prolong.toRingHom.comp i.toRingHom) (fun x => by
      change j (v.prolong _) = w.prolong (i _)
      rw [prolong_algebraMap, AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K L (AlgebraicClosure L), prolong_algebraMap,
        IsScalarTower.algebraMap_apply v.Completion w.Completion, h.comm])
  exact ⟨σ, ⟨hσ⟩⟩

end IsCompletionTower

namespace Square
variable {i j} {σ : GalAbs K} (s : v.Square w i j σ)
include s

lemma change_local (τ : GalAbs v.Completion) :
    v.Square w i (j.comp τ.symm.toAlgHom) (v.loc τ * σ) :=
  ⟨fun x => by
    rw [AlgEquiv.mul_apply, loc_apply]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact s.comm x⟩

lemma align :
    ∃ i', v.Square w i' j 1 ∧ embedding i' = σ.toAlgHom.comp (embedding i) := by
  let i' := i.comp σ.symm.toAlgHom
  refine ⟨i',⟨fun x => ?_⟩,AlgHom.ext fun x => embedding_injective i' ?_⟩
  · simpa [i'] using s.comm (σ.symm x)
  · rw [embedding_commutes]
    change _ = i (σ.symm (σ (embedding i x)))
    rw [AlgEquiv.symm_apply_apply, embedding_commutes]

end Square

namespace IsCompletionTower

variable (h : v.IsCompletionTower w)
include h

lemma exists_square_one
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion) :
    ∃ i, v.Square w i j 1 := by
  obtain ⟨σ,s⟩ := h.exists_square (lift _ _) j
  obtain ⟨i,s',_⟩ := s.align
  exact ⟨i,s'⟩

lemma exists_square_of_abs
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (hi : ∀ x, w.absClosure (i x) = v.absClosure x) :
    ∃ j, v.Square w i j 1 := by
  obtain ⟨σ,s⟩ := h.exists_square i (lift _ _)
  have : σ ∈ v.decomp :=
    v.mem_decomp_iff.mpr fun x => (s.absClosure_eq x).trans (hi x)
  obtain ⟨τ,rfl⟩ := this
  change v.Square w i _ (v.loc τ) at s
  exact ⟨_, by simpa only [map_inv, inv_mul_cancel] using s.change_local τ⁻¹⟩

lemma exists_square_of_over (a : L →ₐ[K] AlgebraicClosure K) (ha : v.over a = w) :
    ∃ i j, v.Square w i j 1 ∧ embedding i = a := by
  obtain ⟨σ,s⟩ := h.exists_square (lift _ _) (lift _ _)
  obtain ⟨_,⟨τ,rfl⟩,hτ⟩ := v.over_eq_iff.mp (s.over.trans ha.symm)
  obtain ⟨i,s',e⟩ := (s.change_local τ).align
  exact ⟨i,_,s', e.trans (AlgHom.ext hτ)⟩

end IsCompletionTower

namespace Square
variable {i j} (s : v.Square w i j 1)
include s

lemma restrict_loc_one (τ : GalAbs w.Completion) :
    restrict i (w.loc τ) = v.loc (restrict j τ) := by
  simpa using s.restrict_loc τ

lemma mem_range_one (τ : GalAbs v.Completion) :
    v.loc τ ∈ (restrict i).range ↔ τ ∈ (restrict j).range := by
  simpa using s.mem_range_iff τ

lemma absClosure_one (x) : w.absClosure (i x) = v.absClosure x :=
  (s.absClosure_eq x).symm

lemma comap_decomp :
    v.decomp.comap (restrict i).toMonoidHom = w.decomp := by
  ext τ
  simpa using s.mem_decomp_iff τ

end Square

omit [NormedAlgebra v.Completion w.Completion]

lemma exists_lift_abs (h : w.below K = v) :
    ∃ i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L,
      ∀ x, w.absClosure (i x) = v.absClosure x := by
  let := w.completionAlg h
  obtain ⟨i,s⟩ := (w.isCompletionTower h).exists_square_one (lift _ _)
  exact ⟨i,s.absClosure_one⟩

lemma below_of_abs (hi : ∀ x, w.absClosure (i x) = v.absClosure x) :
    w.below K = v :=
  ext_abs fun x => by
    simpa only [AlgHom.commutes, absClosure_algebraMap,
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure L), abs_algebraMap]
      using hi (algebraMap K _ x)

lemma comap_decomp_of_abs (hi : ∀ x, w.absClosure (i x) = v.absClosure x) :
    v.decomp.comap (restrict i).toMonoidHom = w.decomp := by
  let := w.completionAlg (below_of_abs i hi)
  obtain ⟨j,s⟩ := (w.isCompletionTower (below_of_abs i hi)).exists_square_of_abs i hi
  exact s.comap_decomp

end Place

namespace FPlace

abbrev Square (v : FPlace K) (w : FPlace L) [NormedAlgebra v.Completion w.Completion]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
    (σ : GalAbs K) : Prop :=
  (Place.finite v).Square (.finite w) i j σ

lemma exists_lift_abs {v : FPlace K} {w : FPlace L} (h : w.below K = v) :
    ∃ i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L,
      ∀ x, w.absClosure (i x) = v.absClosure x :=
  Place.exists_lift_abs (v := .finite v) (w := .finite w) (congrArg _ h)

end FPlace

namespace Place.IsCompletionTower
variable {v : FPlace K} {w : FPlace L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)

lemma exists_square_fin : ∃ σ, v.Square w i j σ :=
  h.exists_square i j

lemma exists_square_one_fin : ∃ i, v.Square w i j 1 :=
  h.exists_square_one j

lemma exists_square_of_over_fin (a : L →ₐ[K] AlgebraicClosure K) (ha : v.over a = w) :
    ∃ i j, v.Square w i j 1 ∧ embedding i = a :=
  h.exists_square_of_over a (by rw [FPlace.place_over, ha])

end Place.IsCompletionTower

namespace IPlace

abbrev Square (v : IPlace K) (w : IPlace L) [NormedAlgebra v.Completion w.Completion]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
    (σ : GalAbs K) : Prop :=
  (Place.infinite v).Square (.infinite w) i j σ

lemma exists_lift_abs {v : IPlace K} {w : IPlace L} (h : w.below K = v) :
    ∃ i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L,
      ∀ x, w.absClosure (i x) = v.absClosure x :=
  Place.exists_lift_abs (v := .infinite v) (w := .infinite w) (congrArg _ h)

end IPlace

namespace Place.IsCompletionTower
variable {v : IPlace K} {w : IPlace L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)

lemma exists_square_inf : ∃ σ, v.Square w i j σ :=
  h.exists_square i j

lemma exists_square_one_inf : ∃ i, v.Square w i j 1 :=
  h.exists_square_one j

lemma exists_square_of_over_inf (a : L →ₐ[K] AlgebraicClosure K) (ha : v.over a = w) :
    ∃ i j, v.Square w i j 1 ∧ embedding i = a :=
  h.exists_square_of_over a (by rw [IPlace.place_over, ha])

end Place.IsCompletionTower

namespace Place.Square
variable {v : FPlace K} {w : FPlace L} [NormedAlgebra v.Completion w.Completion]
variable {i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L}
  {j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion}
  {σ : GalAbs K} (s : v.Square w i j σ)
include s

lemma restrict_loc_fin (τ : GalAbs w.Completion) :
    σ * restrict i (w.loc τ) * σ⁻¹ = v.loc (restrict j τ) :=
  s.restrict_loc τ

lemma mem_range_iff_fin (τ : GalAbs v.Completion) :
    σ⁻¹ * v.loc τ * σ ∈ (restrict i).range ↔ τ ∈ (restrict j).range :=
  s.mem_range_iff τ

lemma over_fin : v.over (σ.toAlgHom.comp (embedding i)) = w :=
  Place.finite.inj s.over

lemma over_iff_fin (τ : GalAbs K) :
    v.over (τ.toAlgHom.comp (embedding i)) = w ↔
      ∃ α β, τ = v.loc α * σ * restrict i β := by
  rw [← Place.finite.injEq]
  exact s.over_iff τ

end Place.Square

namespace Place.Square
variable {v : IPlace K} {w : IPlace L} [NormedAlgebra v.Completion w.Completion]
variable {i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L}
  {j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion}
  {σ : GalAbs K} (s : v.Square w i j σ)
include s

lemma restrict_loc_inf (τ : GalAbs w.Completion) :
    σ * restrict i (w.loc τ) * σ⁻¹ = v.loc (restrict j τ) :=
  s.restrict_loc τ

lemma mem_range_iff_inf (τ : GalAbs v.Completion) :
    σ⁻¹ * v.loc τ * σ ∈ (restrict i).range ↔ τ ∈ (restrict j).range :=
  s.mem_range_iff τ

lemma over_inf : v.over (σ.toAlgHom.comp (embedding i)) = w :=
  Place.infinite.inj s.over

lemma over_iff_inf (τ : GalAbs K) :
    v.over (τ.toAlgHom.comp (embedding i)) = w ↔
      ∃ α β, τ = v.loc α * σ * restrict i β := by
  rw [← Place.infinite.injEq]
  exact s.over_iff τ

end Place.Square

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
