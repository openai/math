module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import OAI.RingTheory.Frobenius.AdditiveApproximation
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatios
import OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction
import OAI.Analysis.Nonarchimedean.BerkovichSpectrum.SpectralRadius
import OAI.Analysis.Nonarchimedean.Tensor.Seminorm
import OAI.RingTheory.CompletedClosure
import OAI.RingTheory.Frobenius.Completion
import OAI.RingTheory.Frobenius.FieldExtension

/-!
# Algebraic frames with integral ratio

For a tuple over a subfield `H` and a frame `g` taking it to wound reduction,
`exists_algebraic_frame` gives a frame algebraic over `H` whose ratio with
`g` is integral. The ambient field and `H` share an orthonormal p-basis.
In an algebraically closed ambient field, `exists_algebraic_frame_of_isAlgClosed`
dispenses with the p-basis hypothesis.

First bound the spectral radii of the entries of the universal frame ratio
in a tensor product. Taking Frobenius powers gives bounds in the projective
seminorm. Projecting one tensor factor and taking Cartier constant terms
gives a frame over the base with ratio of norm at most `ε` for any `ε > 1`.

Apply this approximation over the relative algebraic closure of `H`.
Confinement for additive polynomials and wound reduction improve the bound
to one.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory.Frobenius OAI.RingTheory
open OAI.Analysis.Nonarchimedean

universe u

/-! ## Approximation from bounds on the ratios under pairs of embeddings -/

section Approximation

open Filter TensorProduct
open scoped OAI.Analysis.Nonarchimedean.Tensor

variable {p : ℕ} [Fact p.Prime]

private lemma eventually_pow {R : Type u} [SeminormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] (z : R)
    (h : ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f : R →+*₁ N), ‖f z‖ ≤ 1)
    {ε : ℝ} (he : 1 < ε) :
    ∀ᶠ m : ℕ in atTop, ‖z ^ (p ^ m)‖ < ε ^ (p ^ m) := by
  obtain ⟨F, _, _, f, hf, hfz⟩ := BerkovichSpectrum.exists_hom_attaining_spectralRadius z
  have hle : ‖f z‖ ≤ 1 := h ⟨f, hf⟩
  have hlim := tendsto_smoothingFun_comp (normRingSeminorm R)
    (show ‖(1 : R)‖ ≤ 1 from norm_one.le) z
    (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt)
  rw [hfz] at hle
  filter_upwards [(tendsto_order.mp hlim).2 _ (hle.trans_lt he)] with m hm
  change ‖z ^ (p ^ m)‖ ^ (1 / ((p ^ m : ℕ) : ℝ)) < ε at hm
  rw [one_div] at hm
  have := pow_lt_pow_left₀ hm (by positivity) (NeZero.ne (p ^ m))
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne _)] at this

variable {M : Type u} [NormedField M] [IsUltrametricDist M]
variable {K : Subfield M}
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite-control packing of a family of tensor seminorm bounds. -/
private lemma exists_projection (a b : α → β → M) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ‖∑ j, a i j ⊗ₜ[K] b i j‖ < r) :
    ∃ π : M →ₗ[K] K, π 1 = 1 ∧ ∀ i, ‖∑ j, (π (a i j) : M) * b i j‖ < r := by
  let : NormedAlgebra K M := { norm_smul_le := fun c z => (norm_mul (c : M) z).le }
  choose n u v e huv using fun i => Tensor.exists_sum_tmul_of_norm_lt _ (h i)
  obtain ⟨π, hπ, c⟩ := NormedSpace.exists_retraction_on_finset (Algebra.linearMap K M)
    (show Function.Injective (algebraMap K M) from RingHom.injective _)
    Finset.univ (fun p : Σ i, Fin (n i) => u p.1 p.2)
  refine ⟨π, LinearMap.congr_fun hπ 1, fun i => ?_⟩
  have d := congrArg (fun t => TensorProduct.lid K M (π.rTensor M t)) (e i)
  simp only [map_sum, LinearMap.rTensor_tmul, lid_tmul] at d
  change ‖∑ j, π (a i j) • b i j‖ < r
  rw [d]
  refine Ultrametric.sum_lt hr fun j _ => ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (c ⟨i, j⟩ (Finset.mem_univ _)) (norm_nonneg _)).trans_lt
    (huv i j)

open Algebra.TensorProduct in
private lemma eventually_tensor_bound (a b : β → M)
    (h : ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f g : M →+*₁ N), Set.EqOn f g K → ‖∑ j, f (a j) * g (b j)‖ ≤ 1)
    {ε : ℝ} (he : 1 < ε) :
    ∀ᶠ m : ℕ in atTop, ‖(∑ j, a j ⊗ₜ[K] b j) ^ (p ^ m)‖ < ε ^ (p ^ m) := by
  let : NormedAlgebra K M := { norm_smul_le := fun c z => (norm_mul (c : M) z).le }
  let l : M →ₐ[K] M ⊗[K] M := includeLeft
  let r : M →ₐ[K] M ⊗[K] M := includeRight
  let L : M →+*₁ M ⊗[K] M := ⟨l.toRingHom,
    fun z => (Tensor.norm_tmul_le K z 1).trans_eq (by rw [norm_one, mul_one])⟩
  let R : M →+*₁ M ⊗[K] M := ⟨r.toRingHom,
    fun z => (Tensor.norm_tmul_le K 1 z).trans_eq (by rw [norm_one, one_mul])⟩
  refine eventually_pow _ ?_ he
  intro N _ _ f
  specialize h (f.comp L) (f.comp R) (fun z hz => congrArg f
    ((l.commutes ⟨z, hz⟩).trans (r.commutes _).symm))
  simp only [ContractiveHom.comp_apply, ← map_mul, ← map_sum] at h
  have eq (x y : M) : L x * R y = x ⊗ₜ[K] y := by
    change x ⊗ₜ[K] (1 : M) * (1 : M) ⊗ₜ[K] y = _
    rw [tmul_mul_tmul, mul_one, one_mul]
  simpa only [eq] using h

variable [CharP M p] {σ : Type*} [Finite σ] {x : σ → M}

private lemma project (hx : CommonPBasis p K x) (a b : α → β → M)
    (h : ∀ i, ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f g : M →+*₁ N), Set.EqOn f g K → ‖∑ j, f (a i j) * g (b i j)‖ ≤ 1)
    {ε : ℝ} (he : 1 < ε) :
    ∃ P : M → M, P 0 = 0 ∧ P 1 = 1 ∧ (∀ z, P z ∈ K) ∧
      ∀ i, ‖∑ j, P (a i j) * b i j‖ < ε := by
  classical
  have := (Algebra.TensorProduct.lmul' (S := M) K).toRingHom.domain_nontrivial
  have : CharP (M ⊗[K] M) p := charP_of_injective_algebraMap (algebraMap M _).injective p
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i => eventually_tensor_bound (p :=
    p) _ _ (h i) he).exists
  simp only [sum_pow_char_pow, Algebra.TensorProduct.tmul_pow] at hm
  obtain ⟨π, hπ, d⟩ := exists_projection _ _ (pow_pos (zero_lt_one.trans he) _) hm
  have pBasis := hx.pow m
  let C z := pBasis.pBasis.coeff z 0
  let P z := C (π (z ^ (p ^ m)))
  have term (u v) : C ((π (u ^ (p ^ m)) : M) * v ^ (p ^ m)) = P u * v := by
    unfold P C
    rw [mul_comm, pBasis.pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨P, by simp [P, C, NeZero.ne], by simp [P, C, hπ, pBasis.pBasis.coeff_one],
    fun z => pBasis.coeff_mem (Subtype.property _) _, fun i => ?_⟩
  by_contra! lt
  apply (d i).not_ge
  refine (pow_le_pow_left₀ (zero_lt_one.trans he).le lt _).trans ?_
  refine le_trans ?_ (pBasis.toIsOrthonormalPBasis.coeff_bound _ 0)
  simp only [← term, C, pBasis.pBasis.coeff_sum, Finset.sum_apply, le_refl]

/-- If all pairs of embeddings over `K` give an integral ratio, then for every
`ε > 1` there is a frame over `K` whose ratio with `g` has norm at most `ε`. -/
public theorem exists_approx_frame_of_norm_ratio_le_one {n : ℕ}
    (hx : CommonPBasis p K x) (g : Unitriangular n M)
    (h : ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f f' : M →+*₁ N), Set.EqOn f f' K →
      ‖Unitriangular.map f.toRingHom g / Unitriangular.map f'.toRingHom g‖ ≤ 1)
    (ε : ℝ) (he : 1 < ε) :
    ∃ a : Unitriangular n K, ‖Unitriangular.map K.subtype a / g‖ ≤ ε := by
  obtain ⟨P, hz, ho, hK, hP⟩ := project hx (fun i : Fin n × Fin n => g i.1)
    (fun i j => (g⁻¹) j i.2) (by
      intro i _ _ _ f f' eq
      have := Unitriangular.norm_le_one_iff.mp (h f f' eq) i.1 i.2
      rwa [div_eq_mul_inv, ← map_inv, Unitriangular.mul_apply] at this) he
  let g' : Unitriangular n M := {
    toMatrix := g.toMatrix.map P
    diag_one := fun i => by rw [Matrix.map_apply, g.diag_one, ho]
    below_diag_zero := fun hij => by rw [Matrix.map_apply, g.below_diag_zero hij, hz]
  }
  obtain ⟨a, ha⟩ := Unitriangular.exists_subtype (g := g') K fun _ _ => hK _
  refine ⟨a, Unitriangular.norm_le_iff_upper.mpr ⟨he.le, fun i j hij => ?_⟩⟩
  rw [show Unitriangular.map K.subtype a = _ from ha, div_eq_mul_inv, Unitriangular.mul_apply]
  exact (hP (i, j)).le.trans (le_self_pow₀ he.le (by omega))

end Approximation

/-! ## Descent to the relative algebraic closure -/

open OAI.Analysis Reduction

section

private lemma radii_along {D L : Type*} [NormedField D] [NormedField L] [AllRadii D]
    (f : D →+*₁ L) : AllRadii L where
  exists_norm_eq r h := by
    obtain ⟨z, hz⟩ := AllRadii.exists_norm_eq (R := D) r h
    exact ⟨_, (f.norm_map z).trans hz⟩

private lemma infinite_along {D L : Type*} [NormedField D] [NormedField L]
    [IsUltrametricDist D] [IsUltrametricDist L] [Infinite (ResidueRing D)]
    (f : D →+*₁ L) : Infinite (ResidueRing L) :=
  Infinite.of_injective (ResidueRing.map f) (RingHom.injective _)

open Polynomial in
private lemma infinite_residue_alg (M : Type*) [NormedField M] [IsUltrametricDist M]
    [IsAlgClosed M] : Infinite (ResidueRing M) := by
  by_contra! h
  let : Fintype (ResidueRing M) := Fintype.ofFinite _
  let q := Fintype.card (ResidueRing M)
  have hq : 1 < q := Fintype.one_lt_card
  have h0 : 0 < q := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ q - (X + 1) : M[X]) (by
    intro he
    have := coeff_eq_zero_of_degree_lt (n := q)
      (he.trans_lt (by exact_mod_cast h0))
    simp [coeff_X_pow, coeff_X, hq.ne, coeff_one, h0.ne'] at this)
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_one, sub_eq_zero] at hz
  have hz1 : ‖z‖ ≤ 1 := by
    by_contra! h
    have hlt := pow_lt_pow_right₀ h hq
    rw [pow_one, ← norm_pow, hz] at hlt
    exact hlt.not_ge (Ultrametric.add le_rfl (by rw [norm_one]; exact h.le))
  have : residue z + 1 = residue z := by
    rw [← residue_one, ← residue_add hz1 norm_one.le, ← hz, residue_pow hz1]
    exact FiniteField.pow_card _
  simp at this

variable {M : Type u} [NormedField M]

private abbrev relativeClosure (H : Subfield M) := (algebraicClosure H M).toSubfield

private lemma le_relativeClosure (H : Subfield M) : H ≤ relativeClosure H :=
  fun z hz => (algebraicClosure H M).algebraMap_mem ⟨z, hz⟩

private lemma algebraic_mem_relativeClosure (H : Subfield M) (z : M)
    (hz : IsAlgebraic (relativeClosure H) z) : z ∈ relativeClosure H := by
  have : z ∈ algebraicClosure (algebraicClosure H M) M := mem_algebraicClosure_iff.mpr hz
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at this
  obtain ⟨v, rfl⟩ := this
  exact v.property

variable {p n : ℕ} [Fact p.Prime] [IsUltrametricDist M] [CharP M p]
  {σ : Type} [Finite σ] {x : σ → M} {H K : Subfield M}

section
omit [IsUltrametricDist M]

private lemma commonPBasis_generated {D : Type u} [NormedField D]
    (f : D →+*₁ M) {β : Type} [Finite β] {b : β → D} (hb : IsPSpanning p b)
    (hx : IsOrthonormalPBasis p x) (hbx : Set.range (f ∘ b) ⊆ Set.range x)
    (hH : H = Subfield.closure (Set.range f ∪ Set.range x)) :
    CommonPBasis p H x := by
  have hi := hH.ge
  have mem i := hi (Subfield.subset_closure (.inr ⟨i, rfl⟩))
  refine ⟨hx, mem, IsPIndependent.of_map H.subtype hx.pBasis.independent H.subtype_injective, ?_⟩
  let P := pField p (Set.range fun i => (⟨x i, mem i⟩ : H))
  let L := P.map H.subtype
  have xt : Set.range x ⊆ L := Set.range_subset_iff.mpr fun i =>
    Subfield.mem_map.mpr ⟨_, subset_pField ⟨i, rfl⟩, rfl⟩
  have ft : Set.range f ⊆ L := by
    apply Set.range_subset_iff.mpr
    intro z
    obtain ⟨c, rfl⟩ := hb z
    have := Fintype.ofFinite (β → Fin p)
    rw [map_pSum, pSum_eq]
    refine L.sum_mem fun e _ => mul_mem ?_ (pMonomial_mem_subfield (fun j => xt (hbx ⟨j, rfl⟩)) _)
    have h := hi (Subfield.subset_closure (.inl ⟨c e, rfl⟩))
    exact Subfield.mem_map.mpr ⟨_, pow_mem_pField _ _ ⟨_, h⟩, rfl⟩
  have le : H ≤ L := hH.le.trans (Subfield.closure_le.mpr (Set.union_subset ft xt))
  refine isPSpanning_iff_pField_eq_top.mpr (top_unique fun z _ => ?_)
  obtain ⟨w, hw, e⟩ := Subfield.mem_map.mp (le z.property)
  exact (show w = z from Subtype.ext e) ▸ hw

private lemma commonPBasis_of_le_relativeClosure (hx : CommonPBasis p H x)
    (hl : H ≤ K) (hu : K ≤ relativeClosure H) : CommonPBasis p K x := by
  let L := K.toIntermediateField (fun z : H => hl z.property)
  have := (le_algebraicClosure_iff H M L).mp hu
  have h : pRank p K ≤ pRank p H := pRank_le_of_isAlgebraic p H L
  exact ⟨hx.toIsOrthonormalPBasis, fun i => hl (hx.mem i),
    IsPIndependent.isPBasis (.of_map K.subtype hx.pBasis.independent K.subtype_injective)
      (h.trans_eq hx.subfieldBasis.pRank_eq)⟩
end

private lemma orthonormalPBasis_empty [IsAlgClosed M] (x : Empty → M) :
    IsOrthonormalPBasis p x := by
  refine ⟨⟨isPIndependent_field_empty _ _, ?_⟩,
    pMonomialBound_of_residue (isPIndependent_field_empty _ _), fun i => nomatch i⟩
  refine isPSpanning_iff_pField_eq_top.mpr (top_unique fun z _ => ?_)
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos p)
  exact pow_mem_pField _ _ _

variable [CompleteSpace M]
  {ι : Type} [Fintype ι] {U : FrameAction n ι} {y : ι → M} {g : Unitriangular n M}

private lemma ratio_bound [AllRadii K] [Infinite (ResidueRing K)]
    (hx : CommonPBasis p K x)
    (hK : ∀ z : M, IsAlgebraic K z → z ∈ K)
    (hy : ∀ i, y i ∈ K) (hg : U.WoundReduction (U.act g y))
    {N : Type u} [NormedField N] [IsUltrametricDist N]
    (f f' : M →+*₁ N) (hf : Set.EqOn f f' K) :
      ‖Unitriangular.map f.toRingHom g / Unitriangular.map f'.toRingHom g‖ ≤ 1 := by
  let L := K.topologicalClosure
  have le : K ≤ L := K.le_topologicalClosure
  let inclusion := (ContractiveHom.subtype K).codRestrict L (fun z => le z.property)
  have : CompleteSpace L := K.isClosed_topologicalClosure.completeSpace_coe
  have := radii_along (ContractiveHom.subtype K)
  have := infinite_along (ContractiveHom.subtype K)
  let x' : σ → L := fun j => ⟨x j, le (hx.mem j)⟩
  have hd : DenseRange inclusion := (denseRange_inclusion_iff (s := (K : Set M))
    (t := (L : Set M)) le).mpr (fun _ => id)
  have op : IsPSpanning p x' := hx.subfieldBasis.spanning.map_of_denseRange inclusion.toRingHom hd
  obtain ⟨z, hz⟩ := AllRadii.exists_norm_eq (R := M) 2 zero_lt_two
  have sep : ∀ t : M, IsSeparable L t → t ∈ L :=
    CompletedClosure.mem_closure_of_isSeparable ⟨z, hz.symm ▸ one_lt_two⟩ K hK
  have hfL : Set.EqOn f f' L := hf.closure f.continuous f'.continuous
  obtain ⟨T, _, _, _, _, _, _⟩ := CompletedClosure.exists_dense_isAlgClosed N
  let j := ContractiveHom.algebraMap N T
  rw [← Unitriangular.norm_map j j.isometry, map_div]
  exact norm_frame_ratio_le_one sep op hx.toIsOrthonormalPBasis (fun i => le (hy i)) hg
    (j.comp f) (j.comp f') (fun a => congrArg j (hfL a.property))

/-- Over the relative algebraic closure, a common p-basis and additive confinement
turn approximate frames into a frame with integral ratio. -/
private lemma exists_relative_frame [AllRadii (relativeClosure H)]
    [Infinite (ResidueRing (relativeClosure H))]
    (hx : CommonPBasis p (relativeClosure H) x) (hc : Confined.{u, 0} p (relativeClosure H))
    (hy : ∀ i, y i ∈ H) (hg : U.WoundReduction (U.act g y)) :
    ∃ g' : Unitriangular n M, ‖g' / g‖ ≤ 1 ∧ ∀ i j, IsAlgebraic H (g' i j) := by
  have hy' i := le_relativeClosure H (hy i)
  have near := exists_approx_frame_of_norm_ratio_le_one hx g
    (ratio_bound hx (algebraic_mem_relativeClosure H) hy' hg)
  have hac : UnipotentDescent.ClosedUnderAdditiveRoots p (relativeClosure H) :=
    fun d => hx.approx_of_additive hc d
  obtain ⟨a, ha⟩ := hg.exists_integral_ratio p hac hy' near
  exact ⟨_, ha, fun i j => mem_algebraicClosure_iff.mp (a i j).property⟩

end

/-- Over a spherically complete field `D`, suppose that the generators `x`
of `H` contain p-generators of `D` and form an orthonormal p-basis of the
ambient field. If `g` carries data over `H` to a point with wound reduction,
there is a frame algebraic over `H` whose ratio with `g` is integral. -/
public theorem exists_algebraic_frame {p n : ℕ} [Fact p.Prime]
    {D M : Type u}
    [NormedField D] [IsUltrametricDist D] [SphericallyComplete D]
    [AllRadii D] [Infinite (ResidueRing D)]
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p]
    (f : D →+*₁ M)
    {β : Type} [Finite β] {b : β → D} (hb : IsPSpanning p b)
    {σ : Type} [Finite σ] {x : σ → M} (hx : IsOrthonormalPBasis p x)
    (hbx : Set.range (f ∘ b) ⊆ Set.range x)
    {H : Subfield M} (hH : H = Subfield.closure (Set.range f ∪ Set.range x))
    {ι : Type} [Fintype ι] {U : FrameAction n ι}
    {y : ι → M} (hy : ∀ i, y i ∈ H)
    {g : Unitriangular n M} (hg : U.WoundReduction (U.act g y)) :
    ∃ g' : Unitriangular n M, ‖g' / g‖ ≤ 1 ∧ ∀ i j, IsAlgebraic H (g' i j) := by
  have hm := commonPBasis_generated f hb hx hbx hH
  let K := relativeClosure H
  have le : H ≤ K := le_relativeClosure H
  have d : Set.range f ⊆ K := fun _ h => le (hH.ge (Subfield.subset_closure (.inl h)))
  let F := f.codRestrict K (fun z => d ⟨z, rfl⟩)
  have := radii_along F
  have := infinite_along F
  refine exists_relative_frame (commonPBasis_of_le_relativeClosure hm le le_rfl) ?_ hy hg
  let := f.toNormedAlgebra
  have : CharP D p := f.toRingHom.charP f.injective p
  change Confined p K
  refine confined_of_spanning (D := D) d hb (fun j => le (hm.mem j)) ?_
  intro L hD hL hmem
  have h : H ≤ L := hH.le.trans (Subfield.closure_le.mpr
    (Set.union_subset hD (Set.range_subset_iff.mpr hmem)))
  exact (commonPBasis_of_le_relativeClosure hm h hL).subfieldBasis.spanning

/-- If the ambient field is algebraically closed, the same integral
approximation by a frame algebraic over `H` holds without a p-basis hypothesis. -/
public theorem exists_algebraic_frame_of_isAlgClosed (p : ℕ) {n : ℕ} [Fact p.Prime]
    {M : Type u}
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p] [IsAlgClosed M]
    {H : Subfield M} [AllRadii H]
    {ι : Type} [Fintype ι] {U : FrameAction n ι}
    {y : ι → M} (hy : ∀ i, y i ∈ H)
    {g : Unitriangular n M} (hg : U.WoundReduction (U.act g y)) :
    ∃ g' : Unitriangular n M, ‖g' / g‖ ≤ 1 ∧ ∀ i j, IsAlgebraic H (g' i j) := by
  have : IsAlgClosed (relativeClosure H) :=
    IsAlgClosure.isAlgClosed H (K := algebraicClosure H M)
  have := radii_along ((Nonarchimedean.ContractiveHom.subtype H).codRestrict (relativeClosure H)
    (fun z => le_relativeClosure H z.property))
  have := infinite_residue_alg (relativeClosure H)
  exact exists_relative_frame ⟨orthonormalPBasis_empty (Empty.elim : Empty → M),
    (fun i => nomatch i), (orthonormalPBasis_empty _).pBasis⟩
    (confined_of_isAlgClosed p _) hy hg

end OAI.AlgebraicGeometry.Resolution.Arcs
