module

public import OAI.NumberTheory.Langlands.Arch.Rect.Cutoff
public import OAI.NumberTheory.Langlands.Arch.Rect.RectGeneration
import OAI.Analysis.Langlands.QuadraticGaussians
import OAI.NumberTheory.Langlands.LocalFieldArch
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomial cutting out the boundary

Used to divide valid tests before Gaussian approximation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands

open MGL Set _root_.Topology
open scoped Matrix.Norms.Elementwise ComplexConjugate ContDiff

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] {m : ℕ}

private def extend (X : Mat m K) (i : Fin (m+1)) :
    Matrix (Fin (m+1)) (Fin (m+1)) K :=
  Matrix.of fun j => Fin.lastCases (Pi.single i 1) (fun k => X k) j

lemma locus_full {X : Mat m K} (h : X ∈ locus m K) : FullRank X := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨(g⁻¹).val.submatrix id Fin.castSucc,?_⟩
  ext i j
  have := congrArg (fun A => A i.castSucc j.castSucc) (Units.mul_inv g)
  simpa [Matrix.mul_apply,Matrix.one_apply,rows] using this


lemma full_extend {X : Mat m K} (h : FullRank X) : ∃ i, IsUnit (extend X i) := by
  obtain ⟨Y,e⟩ := h
  have hk : (Matrix.mulVecLin X).ker ≠ ⊥ := by
    intro z
    simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp z)
  obtain ⟨x,hx,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change X.mulVec x = 0 at hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp n
  refine ⟨i, Matrix.mulVec_surjective_iff_isUnit.mp (fun y => ?_)⟩
  let z := Y.mulVec (y ∘ Fin.castSucc)
  let w := z + ((y (Fin.last m) - z i) / x i) • x
  have hw : X.mulVec w = y ∘ Fin.castSucc := by
    simp [w,z,Matrix.mulVec_add,Matrix.mulVec_mulVec,e,Matrix.mulVec_smul,hx]
  refine ⟨w,?_⟩
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Matrix.mulVec,extend,Matrix.of_apply, Fin.lastCases_last, single_dotProduct,
      one_mul,w, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [div_mul_cancel₀ _ hi, add_sub_cancel]
  · simpa [Matrix.mulVec,extend] using congrFun hw k

lemma extend_locus {X : Mat m K} {i} (h : IsUnit (extend X i)) : X ∈ locus m K := by
  obtain ⟨u,e⟩ := h
  refine ⟨u,?_⟩
  ext j k
  simp [rows,e,extend]

public lemma full_iff (X : Mat m K) : FullRank X ↔ X ∈ locus m K :=
  ⟨fun h => (full_extend h).elim fun _ => extend_locus, locus_full⟩

variable [LocalFld K] [IsArch K]

private lemma poly_extend (i : Fin (m+1)) (e : K →+* ℂ) (c : Continuous e) :
    IsRealPoly (fun X : Mat m K => e (extend X i).det) := by
  let S := Algebra.adjoin ℂ (Set.range fun L : Mat m K →ₗ[ℝ] ℂ => ⇑L)
  have entries j k : IsRealPoly (fun X : Mat m K => e (extend X i j k)) := by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [extend, Matrix.of_apply, Fin.lastCases_last]
      exact IsRealPoly.const _
    · simp only [extend, Matrix.of_apply, Fin.lastCases_castSucc]
      let p : Mat m K →ₗ[ℝ] K := ⟨⟨fun X => X l k,fun _ _ => rfl⟩,fun _ _ => rfl⟩
      exact IsRealPoly.linear ((e.toAddMonoidHom.toRealLinearMap c).toLinearMap.comp p)
  let Z : Matrix (Fin (m+1)) (Fin (m+1)) S :=
    Matrix.of (fun j k => ⟨_,entries j k⟩)
  have eq : Z.det.val = fun X => e (extend X i).det := by
    ext X : 1
    let q := (Pi.evalRingHom _ X).comp S.val.toRingHom
    change q Z.det = _
    rw [q.map_det, e.map_det]
    rfl
  exact eq ▸ Z.det.property

/-- A polynomial vanishing exactly on the deficient-rank locus. -/
public lemma exists_rank_poly :
    ∃ p : Mat m K → ℂ, IsRealPoly p ∧ ∀ X, p X ≠ 0 ↔ X ∈ locus m K := by
  let e := archEmb K
  have c : Continuous e := (isometry_archEmb K).continuous
  let f i (X : Mat m K) := e (extend X i).det * (conj (e (extend X i).det))
  have fp i : IsRealPoly (f i) :=
    (poly_extend i e c).mul
      (poly_extend i ((starRingEnd ℂ).comp e) (Complex.continuous_conj.comp c))
  refine ⟨∑ i, f i, ?_,?_⟩
  · exact sum_mem (fun i _ => fp i)
  intro X
  have z : (∑ i, f i) X = 0 ↔ ∀ i, ¬ IsUnit (extend X i) := by
    simp only [Finset.sum_apply, f, Complex.mul_conj, ← Complex.ofReal_sum,
      Complex.ofReal_eq_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
    simp [Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro n
    by_contra h
    exact n (z.mpr (fun _ hi => h (extend_locus hi)))
  · intro h
    obtain ⟨i,hi⟩ := full_extend (locus_full h)
    exact fun he => z.mp he i hi

public lemma Valid.div_poly {Φ : Test m K} (v : Valid Φ) {p : Mat m K → ℂ}
    (hp : IsRealPoly p) (nz : ∀ X ∈ locus m K, p X ≠ 0) (M : ℕ) :
    ∃ f : Test m K, ∀ X, Φ X = p X ^ M * f X := by
  let g X := Φ X / p X ^ M
  have s : HasCompactSupport g :=
    v.compact.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (fun _ h z => h (by simp [g,z])))
  have c : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro X
    by_cases hx : X ∈ tsupport Φ
    · unfold g
      simp only [div_eq_mul_inv]
      exact ContDiffAt.mul Φ.smooth'.contDiffAt
        ((hp.hasTemperateGrowth.1.pow M).contDiffAt.inv (pow_ne_zero _ (nz X (v.sub hx))))
    · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with Y hy
      simp [g,show Φ Y = 0 from hy]
  refine ⟨s.toSchwartzMap c, fun X => ?_⟩
  change Φ X = _ * g X
  by_cases hx : Φ X = 0
  · simp [g,hx]
  exact (mul_div_cancel₀ _ (pow_ne_zero _ (nz X (v.sub (subset_closure hx))))).symm

end OAI.NumberTheory.Langlands.Arch.Rect
