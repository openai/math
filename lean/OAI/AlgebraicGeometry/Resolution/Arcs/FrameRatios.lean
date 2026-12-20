module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance
public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction
import OAI.Analysis.Nonarchimedean.MvTate.Reduction
import OAI.Analysis.Nonarchimedean.Ultraproduct.Completeness
import OAI.Analysis.Nonarchimedean.Ultraproduct.Map
import OAI.RingTheory.Frobenius.Localization
import OAI.RingTheory.Frobenius.MvPolynomial
import OAI.RingTheory.Frobenius.NormedLift
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Integral frame ratios and separated embeddings

Let `g` be a unitriangular frame taking data defined over a subfield `H`
to a point with wound reduction. We compare the images of `g` under
contractive embeddings that agree on `H`.

* `norm_frame_ratio_le_one` proves that the ratio is integral when `H` is
  relatively separably closed and its p-generators give an orthonormal
  p-basis of the extension.
* `not_strictAnti_of_frame_gap` rules out a strictly decreasing chain of
  intermediate fields over which distinct branches stay uniformly separated,
  assuming the p-bases induced from `H` have bounds tending to one.

Both results use a gap in the norms of frames that act integrally. We
preserve this gap under a generic perturbation of a p-basis and apply
`BranchDistance.exists_separable_tests` to the perturbed embeddings.
-/

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean MvTate BranchDistance

universe u

/-!
## Perturbing an orthonormal p-basis

The Gauss variables are p-independent in the residue field. If a forbidden
frame norm occurred for shifts of size approaching one, a frame of that
norm would survive in a metric ultraproduct. At the limit the perturbed
p-basis is an invertible affine transform of the Gauss variables with
p-th power coefficients. It preserves p-orthogonality, so the original
gap for points with wound reduction excludes this norm.
-/

section Perturbation

open Reduction

/-- For a shift `z i ↦ f (z i) + f t * X i`, the Tate algebra embeds
isometrically in a complete field where no frame of norm `δ` takes the
shifted coordinates of `w` into the unit ball. -/
@[expose] public def PerturbationBound {n : ℕ} {ι σ : Type} [Fintype ι]
    {D : Type u} [NormedField D] (U : FrameAction.{u} n ι)
    (w : ι → D) (z : σ → D) (t : D) (δ : ℝ) : Prop :=
  ∀ {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]
    (f : D →+*₁ M) (α : D →+*₁ UnitPolydisc σ M),
    (∀ i, α (z i) = C (f (z i)) + C (f t) * X i) →
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
      (k : UnitPolydisc σ M →+*₁ N), Isometry k ∧
      ∀ v : Unitriangular n N, ‖U.act v (k.comp α ∘ w)‖ ≤ 1 → ‖v‖ ≠ δ

variable {p : ℕ}

section Gauss

variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]

private theorem residue_fraction {K : Type u} [NormedField K] [IsUltrametricDist K]
    (k : R →+*₁ K) (hk : Isometry k) (frac : ∀ x, ∃ a b, x = k a / k b)
    (scale : ∀ b : R, ∃ s : R, ‖s‖ = ‖b‖⁻¹) :
    letI := (ResidueRing.map k).toAlgebra; IsFractionRing (ResidueRing R) (ResidueRing K) := by
  let := (ResidueRing.map k).toAlgebra
  have : FaithfulSMul (ResidueRing R) (ResidueRing K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Reduction.map_injective zero_lt_one hk)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨x, hx, rfl⟩ := exists_residue x
  obtain ⟨a, b, e⟩ := frac x
  by_cases hb : k b = 0
  · exact ⟨0, 1, by simp [e, hb]⟩
  obtain ⟨s, hs⟩ := scale b
  have kn := hk.norm_map_of_map_zero (map_zero k)
  have nb : ‖k (b * s)‖ = 1 := by
    rw [map_mul, norm_mul, kn s, hs, ← kn b, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have eqn : x * k (b * s) = k (a * s) := by
    rw [map_mul, e, ← mul_assoc, div_mul_cancel₀ _ hb, map_mul]
  have na : ‖a * s‖ ≤ 1 := by rwa [← kn, ← eqn, norm_mul, nb, mul_one]
  refine ⟨residue (a * s), residue (b * s), ?_⟩
  change residue x = ResidueRing.map k _ / ResidueRing.map k _
  rw [← residue_map k na, ← residue_map k (((kn _).symm.trans nb).le),
    eq_div_iff (residue_ne_zero.mpr nb), ← residue_mul hx nb.le, eqn]

variable {σ : Type} [Finite σ] [Fact p.Prime]

open scoped nonZeroDivisors in
open UniformSpace in
private theorem realize_orth [NormMulClass R] {z : σ → R} (unit : ∀ i, ‖z i‖ ≤ 1)
    (hz : IsPIndependent p (residue ∘ z)) (scale : ∀ b : R, ∃ s : R, ‖s‖ = ‖b‖⁻¹) :
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
      (k : R →+*₁ N), Isometry k ∧ PMonomialBound p (k ∘ z) 1 := by
  obtain ⟨K, _, _, f, hf, frac⟩ := exists_normedField_of_valuation (spectrumPoint (.id R)).val
  change ∀ x, ‖f x‖ = ‖x‖ at hf
  let i : R →+*₁ K := ⟨f, fun x => (hf x).le⟩
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm i hf
  let := (ResidueRing.map i).toAlgebra
  have := residue_fraction i hi frac scale
  have bound : PMonomialBound p (i ∘ z) 1 := by
    apply pMonomialBound_of_residue
    simp only [Function.comp_apply, residue_map i (unit _)]
    exact hz.localization (ResidueRing R)⁰ (ResidueRing K)
  let j := ContractiveHom.algebraMap K (Completion K)
  exact ⟨Completion K, inferInstance, CompletedClosure.isUltrametricDist K _, inferInstance, j.comp i,
    j.isometry.comp hi,
    bound.map j.toRingHom j.norm_map Completion.denseRange_coe⟩

/-- Gauss extension. -/
private theorem gauss (p : ℕ) [Fact p.Prime]
    (σ : Type) [Finite σ] (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] :
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
      (k : UnitPolydisc σ M →+*₁ N), Isometry k ∧ PMonomialBound p (k ∘ X) 1 := by
  refine realize_orth norm_X_le ?_ ?_
  · apply IsPIndependent.of_map residueEquiv _ residueEquiv.injective
    have e (i : σ) : residueEquiv (residue (X i : UnitPolydisc σ M)) = MvPolynomial.X i := by
      rw [← coe_XBall, residue_coe]
      exact reductionEquiv_mk_XBall _ _
    simp only [Function.comp_apply, e]
    have h := isPIndependent_field_empty p (Fin.elim0 : Fin 0 → ResidueRing M)
    exact (h.mvPolynomial σ).subfamily Sum.inr Sum.inr_injective
  · intro b
    obtain ⟨d, e⟩ := exists_norm_coeff_mul_weight_eq b
    exact ⟨C (coeff d b)⁻¹, by rw [norm_C, norm_inv, ← e, weight_one, mul_one]⟩

end Gauss

variable {σ ι : Type} [Finite σ] [Fintype ι] {n : ℕ} {D : Type u} [NormedField D]

/-- A frame of forbidden norm acts integrally after a shift. The parameter
`r` is the norm of a p-th root of the scaling factor. -/
private def Obstruction (p : ℕ) (U : FrameAction.{u} n ι) (w : ι → D) (z : σ → D) (δ r : ℝ) : Prop :=
  ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
    (f : D →+*₁ N) (x a : σ → N) (b : N) (v : Unitriangular n N),
    (∀ j, ‖x j‖ = 1) ∧ PMonomialBound p x 1 ∧ (∀ j, ‖a j‖ ≤ 1) ∧ ‖b‖ = r ∧
    (∀ j, f (z j) = a j ^ p + b ^ p * x j) ∧
    ‖U.act v (f ∘ w)‖ ≤ 1 ∧ ‖v‖ = δ

variable [Fact p.Prime] {U : FrameAction.{u} n ι} {w : ι → D} {z : σ → D} {δ : ℝ}

private theorem perturbationBound_of_no_obstruction [CharP D p] (unit : ∀ j, ‖z j‖ = 1)
    (s : D) (h : ¬ Obstruction p U w z δ ‖s‖) :
    PerturbationBound U w z (s ^ p) δ := by
  intro M _ _ _ _ f α e
  have := charP_of_injective_ringHom f.toRingHom.injective p
  obtain ⟨N, _, _, _, k, hk, pBasis⟩ := gauss p σ M
  let c := k.comp C
  choose a ha using fun j => IsAlgClosed.exists_pow_nat_eq (f (z j)) (NeZero.pos p)
  refine ⟨N, inferInstance, inferInstance, inferInstance, k, hk, fun v hv nv => h
    ⟨N, inferInstance, inferInstance, inferInstance, k.comp α, k ∘ X, c ∘ a, c (f s), v,
      ?_, pBasis, ?_, by rw [c.norm_map, f.norm_map], ?_, hv, nv⟩⟩
  · intro j
    rw [Function.comp_apply, hk.norm_map_of_map_zero (map_zero k), norm_X]
    rfl
  · intro j
    rw [Function.comp_apply, c.norm_map]
    apply le_of_pow_le_pow_left₀ (NeZero.ne p) zero_le_one
    rw [one_pow, ← norm_pow, ha, f.norm_map, unit]
  · intro j
    rw [ContractiveHom.comp_apply, e, map_add, map_mul,
      Function.comp_apply, ← map_pow c, ha, ← map_pow c, ← map_pow f]
    rfl

/-- At r = 1 p-orthogonality survives. -/
private theorem affine [IsUltrametricDist D] [CharP D p]
    {x a : σ → D} {b : D} (ux : ∀ j, ‖x j‖ = 1) (pBasis : PMonomialBound p x 1)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hb : ‖b‖ = 1)
    (e : ∀ j, z j = a j ^ p + b ^ p * x j) :
    PMonomialBound p z 1 := by
  refine pMonomialBound_of_residue
    ((pBasis.isPIndependent_residue ux).of_card_eq_of_mem rfl (fun j => ?_))
  have nb : ‖b ^ p‖ = 1 := by rw [norm_pow, hb, one_pow]
  have na : ‖a j ^ p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha j)
  have e' : residue (x j) = (residue (z j) - residue (a j ^ p)) / residue (b ^ p) := by
    rw [eq_div_iff_mul_eq (residue_ne_zero.mpr nb), e, residue_add na
      (by rw [norm_mul, nb, ux, mul_one]), residue_mul nb.le (ux j).le,
      add_sub_cancel_left, mul_comm]
  rw [e', residue_pow (ha j), residue_pow hb.le]
  exact div_mem (sub_mem (subset_pField ⟨j, rfl⟩) (pow_mem_pField ..)) (pow_mem_pField ..)

section Ultrametric

open Filter Topology

local notation "ℱ" => hyperfilter ℕ

variable {N : ℕ → Type u} [∀ i, NormedField (N i)]

private noncomputable def ev (i : ℕ) : Ultraproduct.boundedSubring ℱ N →+* N i :=
  (Pi.evalRingHom N i).comp (Subring.subtype _)

private theorem limit (x : Ultraproduct.boundedSubring ℱ N) :
    Tendsto (fun i => ‖ev i x‖) ℱ (𝓝 ‖Ultraproduct.mk x‖) :=
  (Ultraproduct.Represents.mk x).norm

omit [Fact p.Prime] in
private theorem bound_limit (x : σ → Ultraproduct.boundedSubring ℱ N)
    (h : ∀ i, PMonomialBound p (ev i ∘ x) 1) :
    PMonomialBound p (Ultraproduct.mk ∘ x) 1 := by
  intro c e
  obtain ⟨d, rfl⟩ := Ultraproduct.mk_surjective.comp_left c
  simp only [Function.comp_def, ← map_pMonomial, ← map_pSum, ← map_pow, ← map_mul]
  apply le_of_tendsto_of_tendsto (limit _) ((limit _).const_mul 1)
  exact Eventually.of_forall fun i => by
    simp only [map_mul, map_pow, map_pMonomial, map_pSum]
    exact h i (ev i ∘ d) e

private theorem act_limit
    (w : ι → Ultraproduct.boundedSubring ℱ N) (v : ∀ i, Unitriangular n (N i))
    (h : ∀ i, ‖U.act (v i) (ev i ∘ w)‖ ≤ 1) (hv : ∀ i, ‖v i‖ = δ) :
    ∃ g, ‖U.act g (Ultraproduct.mk ∘ w)‖ ≤ 1 ∧ ‖g‖ = δ := by
  let g : Unitriangular n (Ultraproduct.boundedSubring ℱ N) :=
    ⟨.of fun j k => ⟨fun i => v i j k,
      ⟨_, Eventually.of_forall fun i => Unitriangular.entry_le (hv i).le j k⟩⟩,
      fun j => Subtype.ext (funext fun i => (v i).diag_one j),
      fun e => Subtype.ext (funext fun i => (v i).below_diag_zero e)⟩
  have eval (i) : Unitriangular.map (ev i) g = v i := rfl
  refine ⟨Unitriangular.map Ultraproduct.mk g, ?_, ?_⟩
  · rw [← U.map_act]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
      le_of_tendsto (limit _) (Eventually.of_forall fun i => ?_)
    change ‖(ev i ∘ U.act g w) j‖ ≤ _
    rw [U.map_act, eval]
    exact (norm_le_pi_norm _ j).trans (h i)
  · have td : Tendsto (fun i => ‖v i‖) ℱ (𝓝 δ) :=
      tendsto_const_nhds.congr (fun i => (hv i).symm)
    refine tendsto_nhds_unique ?_ td
    simp only [norm_eq_height]
    exact (continuous_height.tendsto _).comp
      (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => limit (g j k))

omit [Fact p.Prime] in
private theorem closed : IsClosed {r | Obstruction p U w z δ r} := by
  apply IsSeqClosed.isClosed
  intro s r hs t
  change ∀ i, Obstruction p U w z δ (s i) at hs
  unfold Obstruction at hs
  choose N _ _ _ f x a b v ux pBasis ua nb eqn act nv using hs
  let S := Ultraproduct.boundedSubring ℱ N
  let X (j) : S := ⟨fun i => x i j, 1, Eventually.of_forall fun i => (ux i j).le⟩
  let A (j) : S := ⟨fun i => a i j, 1, Eventually.of_forall fun i => ua i j⟩
  have tb : Tendsto (fun i => ‖b i‖) ℱ (𝓝 r) :=
    (t.mono_left Nat.hyperfilter_le_atTop).congr (fun i => (nb i).symm)
  let B : S := ⟨b, r + 1, tb.eventually (ge_mem_nhds (lt_add_one r))⟩
  let F (d) : S := ⟨fun i => f i d, Ultraproduct.EventuallyNormBounded.ofFamily f d⟩
  obtain ⟨g, hg, ng⟩ := act_limit (F ∘ w) v act nv
  refine ⟨Ultraproduct ℱ N, inferInstance, inferInstance, inferInstance, Ultraproduct.ofFamily ℱ f,
    Ultraproduct.mk ∘ X, Ultraproduct.mk ∘ A, Ultraproduct.mk B, g,
    ?_, bound_limit X pBasis, ?_, tendsto_nhds_unique (limit B) tb, ?_, hg, ng⟩
  · exact fun j => tendsto_nhds_unique (limit (X j))
      (tendsto_const_nhds.congr (fun i => (ux i j).symm))
  · exact fun j => le_of_tendsto (limit (A j)) (Eventually.of_forall fun i => ua i j)
  · intro j
    simp only [Function.comp_apply, ← map_pow, ← map_mul, ← map_add]
    exact congrArg Ultraproduct.mk (show F (z j) = _ from Subtype.ext (funext fun i => eqn i j))

end Ultrametric

open Filter Topology in
/-- A shift of an orthonormal p-basis by Gauss variables preserves a gap in
the norms of frames carrying the shifted data to integral coordinates. The
forbidden norm `δ` can be chosen arbitrarily close to one. -/
public theorem exists_perturbationBound [IsUltrametricDist D] [CharP D p]
    [CompleteSpace D] [AllRadii D] [Infinite (ResidueRing D)]
    (hz : IsOrthonormalPBasis p z) (hw : U.WoundReduction w) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∃ (t : D) (a δ : ℝ),
      1 < a ∧ a ^ 2 * ‖t‖ < 1 ∧ 1 < δ ∧ δ < Δ ∧ PerturbationBound U w z t δ := by
  obtain ⟨d, hd, isolate⟩ := hw.exists_norm_gap hz
  obtain ⟨δ, lo, hi⟩ := exists_between (lt_min hΔ hd)
  obtain ⟨hi, bound⟩ := lt_min_iff.mp hi
  have avoid : ¬ Obstruction p U w z δ 1 := by
    rintro ⟨N, _, _, _, f, x, a, b, v, ux, pBasis, ua, nb, eqn, act, nv⟩
    have := charP_of_injective_ringHom f.toRingHom.injective p
    exact lo.not_ge (nv.symm.trans_le
      (isolate f (affine ux pBasis ua nb eqn) v (nv.trans_le bound.le) act))
  have ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ ¬ Obstruction p U w z δ r :=
    nhdsWithin_le_nhds (inter_mem (lt_mem_nhds zero_lt_one)
      (closed.isOpen_compl.mem_nhds avoid))
  obtain ⟨r, ⟨pos, hr⟩, small⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨s, rfl⟩ := AllRadii.exists_norm_eq (R := D) r pos
  have near : ∀ᶠ a in 𝓝[>] (1 : ℝ), a ^ 2 * ‖s ^ p‖ < 1 := by
    apply nhdsWithin_le_nhds
    apply (isOpen_lt ((continuous_id'.pow 2).mul continuous_const) continuous_const).mem_nhds
    change (1 : ℝ) ^ 2 * ‖s ^ p‖ < 1
    rw [one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ pos.le small (NeZero.ne p)
  obtain ⟨a, tiny, ha⟩ := (near.and self_mem_nhdsWithin).exists
  exact ⟨s ^ p, a, δ, ha, tiny, lo, hi, perturbationBound_of_no_obstruction hz.unit s hr⟩

end Perturbation

/-!
## Detecting close branches by finitely many separable elements

For a finite separable extension `D / E` over `H`, the minimum distance
from a perturbed frame to a branch varies continuously on the spectrum
of the completed tensor product of `E` and `D` over `H`. The gap makes
the set where this minimum lies below the forbidden norm clopen. Since
it contains the diagonal, agreement on finitely many elements of `E`
separable over `H` suffices to obtain a branch in this set.
-/

open Filter
open scoped OAI.Analysis.Nonarchimedean.Unramified

section Detection

variable {n p : ℕ} {ι σ τ : Type} [Fintype ι]
variable {D : Type u} [NormedField D]

-- Write E for the intermediate field (C is also the constant inclusion).
variable {H E : Type u} [NormedField H] [NormedField E]
  [NormedAlgebra H D] [NormedAlgebra H E] [NormedAlgebra E D]
variable {M : Type u} [NormedField M] [IsUltrametricDist M]

variable (σ H) in
/-- A near branch for compatible perturbations. -/
private def CloseDeformations (g : Unitriangular n D) (Δ : ℝ) (f : D →+*₁ M) (q : E →+*₁ M) : Prop :=
  ∃ (α : D →+*₁ UnitPolydisc σ M) (β : E →+*₁ UnitPolydisc σ M),
    (∀ x, constantCoeff (α x) = f x) ∧
    (∀ x, constantCoeff (β x) = q x) ∧
    (∀ x : H, α (algebraMap H D x) = β (algebraMap H E x)) ∧
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N)
      (k : UnitPolydisc σ M →+*₁ N) (l : Lift D (k.comp β)),
      Isometry k ∧ ‖mapFrame l.hom g / mapFrame (k.comp α) g‖ < Δ

variable {P : Type u} [NormedCommRing P] [IsUltrametricDist P]
variable [Fact p.Prime]

private theorem disc_eq {L : Type u} [NormedField L] [CharP L p] [Finite τ]
    {b : τ → L} (hb : IsPSpanning p b)
    (s t : L →+*₁ UnitPolydisc σ P)
    (h : ∀ x, constantCoeff (s x) = constantCoeff (t x))
    (e : ∀ i, s (b i) = t (b i)) (x : L) :
    s x = t x := by
  have : toSeriesHom.comp s.toRingHom = toSeriesHom.comp t.toRingHom :=
    hb.mvPowerSeries_ext h (fun i => congrArg toSeriesHom (e i))
  exact toSeries_injective (DFunLike.congr_fun this x)

omit [NormedAlgebra E D] in
/-- Simultaneous perturbation. -/
private theorem perturb [Finite σ] [Finite τ] [NormOneLeOne P] [CompleteSpace P]
    [CharP H p] [CharP E p] [CharP D p]
    {z : σ → D} (hz : IsOrthonormalPBasis p z) {t : D} {a : ℝ}
    {b : τ → H} (hb : IsPSpanning p b)
    (hE : IsPBasis p (algebraMap H E ∘ b)) (he : PMonomialBound p (algebraMap H E ∘ b) a)
    (ht : a ^ 2 * ‖t‖ < 1)
    (i : E →+*₁ P) (j : D →+*₁ P)
    (e : ∀ x : H, i (algebraMap H E x) = j (algebraMap H D x)) :
    ∃ (α : D →+*₁ UnitPolydisc σ P) (β : E →+*₁ UnitPolydisc σ P),
      (∀ x, constantCoeff (α x) = j x) ∧
      (∀ x, constantCoeff (β x) = i x) ∧
      (∀ x : H, α (algebraMap H D x) = β (algebraMap H E x)) ∧
      (∀ k, α (z k) = C (j (z k)) + C (j t) * X k) := by
  have ht' : (1 : ℝ) ^ 2 * ‖t‖ < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one he.one_le 2)
      (norm_nonneg t)).trans_lt ht
  let Y (k : σ) : UnitPolydisc σ P := C (j (z k)) + C (j t) * X k
  have hY (k) : ‖Y k - C (j (z k))‖ ≤ ‖t‖ * ‖z k‖ := by
    unfold Y
    rw [add_sub_cancel_left, hz.unit]
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul (j.norm_le _) (norm_X_le _) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨α, hα, eqα, bd, -⟩ := hz.pBasis.exists_contractive_perturbation_over hz.bound
    (C.comp j) Y hY (norm_nonneg _) ht' constantCoeff (by simp [Y])
  simp only [ContractiveHom.comp_apply, constantCoeff_C] at hα
  rw [one_mul, ContractiveHom.dist_le_iff (norm_nonneg t)] at bd
  let W (k : τ) := α (algebraMap H D (b k))
  have hW (k) : ‖W k - C (i (algebraMap H E (b k)))‖ ≤ ‖t‖ * ‖algebraMap H E (b k)‖ := by
    rw [e, norm_algebraMap', ← norm_algebraMap' D (b k)]
    exact bd _
  obtain ⟨β, hβ, eqβ, -⟩ :=
    hE.exists_contractive_perturbation_over he (C.comp i) W hW (norm_nonneg _) ht
      constantCoeff (by simp [W, hα, e])
  simp only [ContractiveHom.comp_apply, constantCoeff_C] at hβ
  exact ⟨α, β, hα, hβ, disc_eq hb (α.comp (.algebraMap H D)) (β.comp (.algebraMap H E))
    (by simp [hα, hβ, e]) (fun k => (eqβ k).symm), eqα⟩

variable {U : FrameAction.{u} n ι} {y : ι → D} {g : Unitriangular n D} {Δ : ℝ}

omit [IsUltrametricDist M] in
private theorem integral_div (hw : ‖U.act g y‖ ≤ 1)
    (f s : D →+*₁ M) (e : f ∘ y = s ∘ y) :
    ‖U.act (mapFrame s g / mapFrame f g) (f ∘ U.act g y)‖ ≤ 1 := by
  have map (q : D →+*₁ M) : q ∘ U.act g y = U.act (mapFrame q g) (q ∘ y) :=
    U.map_act q.toRingHom ..
  rw [map, U.div_act_act, e, ← map]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun k => (s.norm_le _).trans ((norm_le_pi_norm _ k).trans hw))

section Rigidity

variable [IsScalarTower H E D]

variable [Finite τ] [IsUltrametricDist E] [CompleteSpace E] [CharP E p]
  [FiniteDimensional E D] [Algebra.IsSeparable E D]
  {z : σ → D} {b : τ → H} {t : D} {δ : ℝ}
  (hbE : IsPBasis p (algebraMap H E ∘ b))
  (hy : ∀ i, y i ∈ Set.range (algebraMap H D)) (hw : ‖U.act g y‖ ≤ 1)
  (lo : 1 < δ) (hi : δ < Δ) (trap : PerturbationBound U (U.act g y) z t δ)
  (gap : SeparatedBranches E g Δ)

include hbE hy hw lo hi trap gap

/-- A gap between branches excludes the forbidden ratio norm at each point. -/
private theorem gap_excludes_minRatioNorm [CompleteSpace M] [IsAlgClosed M]
    (f : D →+*₁ M) (q : E →+*₁ M)
    (α : D →+*₁ UnitPolydisc σ M) (β : E →+*₁ UnitPolydisc σ M)
    (af : ∀ x, constantCoeff (α x) = f x) (bq : ∀ x, constantCoeff (β x) = q x)
    (eqn : ∀ x : H, α (algebraMap H D x) = β (algebraMap H E x))
    (shift : ∀ i, α (z i) = C (f (z i)) + C (f t) * X i)
    (d : ℝ) (measure : ∀ {N : Type u} [NormedField N] (k : UnitPolydisc σ M →+*₁ N),
      Isometry k → IsMinRatioNorm g (k.comp α) (k.comp β) d) :
    d ≠ δ ∧
    ((∀ x, f (algebraMap E D x) = q x) → d < δ) ∧
    (d < δ → CloseDeformations σ H g Δ f q) := by
  obtain ⟨N, _, _, _, k, hk, avoid⟩ := trap f α shift
  have hm := measure k hk
  refine ⟨?_, ?_, ?_⟩
  · -- At the forbidden threshold a lift descends, giving a forbidden frame.
    rintro rfl
    obtain ⟨l, hl⟩ := hm.exists_lift gap hi
    refine avoid _ (integral_div hw (k.comp α) l.hom ?_) hl
    funext i
    obtain ⟨x, ex⟩ := hy i
    change k (α (y i)) = l.hom (y i)
    rw [← ex, eqn, IsScalarTower.algebraMap_apply H E D, l.commutes]
    rfl
  · -- On the diagonal the perturbations agree.
    intro h
    refine (hm.le_one (fun x => congrArg k ?_)).trans_lt lo
    exact disc_eq hbE.spanning (α.comp (.algebraMap E D)) β
      (by simp [af, bq, h]) (by simp [← IsScalarTower.algebraMap_apply, eqn]) x
  · intro hd
    obtain ⟨l, hl⟩ := hm.exists_lift gap (hd.trans hi)
    exact ⟨α, β, af, bq, eqn, N, inferInstance, inferInstance, k, l, hk, hl.trans_lt (hd.trans hi)⟩

variable [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
  [IsUltrametricDist D] [CompleteSpace D] [CharP D p]

/-- Finite separable tests giving a near branch. -/
private theorem detect [Finite σ] (hz : IsOrthonormalPBasis p z) (hb : IsPSpanning p b)
    {a : ℝ} (he : PMonomialBound p (algebraMap H E ∘ b) a) (ht : a ^ 2 * ‖t‖ < 1) :
    ∃ (m : ℕ) (s : Fin m → E), (∀ k, IsSeparable H (s k)) ∧
      ∀ {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]
        (f : D →+*₁ M) (q : E →+*₁ M),
        (∀ x : H, f (algebraMap H D x) = q (algebraMap H E x)) →
        (∀ k, f (algebraMap E D (s k)) = q (s k)) →
        CloseDeformations σ H g Δ f q := by
  obtain ⟨P, i, j, po⟩ := Tensor.IsPushout.exists_pushout (.algebraMap H E) (.algebraMap H D)
  obtain ⟨α, β, hα, hβ, e, shift⟩ := perturb hz hb hbE he ht i j (DFunLike.congr_fun po.comm)
  obtain ⟨d, cont, meas⟩ := exists_continuous_minRatioNorm g α β
  have step {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]
      (k : P →+*₁ M) :
      d (spectrumPoint k) ≠ δ ∧
      ((∀ x, k (j (algebraMap E D x)) = k (i x)) → d (spectrumPoint k) < δ) ∧
      (d (spectrumPoint k) < δ → CloseDeformations σ H g Δ (k.comp j) (k.comp i)) :=
    gap_excludes_minRatioNorm hbE hy hw lo hi trap gap (k.comp j) (k.comp i)
      ((MvTate.map k).comp α) ((MvTate.map k).comp β)
      (by simp [hα]) (by simp [hβ]) (by simp [e]) (by simp [shift]) _ (meas k)
  have avoid (x : BerkovichSpectrum P) : d x ≠ δ := by
    obtain ⟨_, _, _, _, _, k, rfl⟩ := exists_hom_of_spectrumPoint x
    exact (step k).1
  obtain ⟨m, s, sep, test⟩ := exists_separable_tests p po cont avoid (fun k => (step k).2.1)
  refine ⟨m, s, sep, ?_⟩
  intro M _ _ _ _ f q h eqn
  obtain ⟨k, rfl, rfl⟩ := po.exists_lift q f (ContractiveHom.ext fun x => (h x).symm)
  exact (step k).2.2 (test k eqn)

end Rigidity

private theorem CloseDeformations.bound {f q : D →+*₁ M} (h : CloseDeformations σ H g Δ f q) :
    ‖mapFrame f g / mapFrame q g‖ ≤ Δ := by
  obtain ⟨α, β, hα, hβ, -, N, _, _, k, l, hk, d⟩ := h
  have e : l.hom = k.comp β := ContractiveHom.ext l.commutes
  rw [e, mapFrame_comp, mapFrame_comp, ← map_div] at d
  have iso (x : Unitriangular n (UnitPolydisc σ M)) : ‖mapFrame k x‖ = ‖x‖ :=
    Unitriangular.norm_map k hk _
  rw [iso] at d
  rw [Unitriangular.norm_div_symm,
    ← show constantCoeff.comp α = f from ContractiveHom.ext hα,
    ← show constantCoeff.comp β = q from ContractiveHom.ext hβ,
    mapFrame_comp, mapFrame_comp, ← map_div]
  exact (Unitriangular.norm_map_le _ _).trans d.le

/-- If we also have agreement and gap over an intermediate field,
recover agreement on the entire second leg. -/
private theorem CloseDeformations.recover [Finite τ]
    {f : D →+*₁ M} {q : E →+*₁ M} (h : CloseDeformations σ H g Δ f q)
    {L : Type u} [NormedField L] [NormedAlgebra H L] [CharP L p]
    [NormedAlgebra L E] [NormedAlgebra L D]
    [IsScalarTower H L D] [IsScalarTower H L E] [IsScalarTower L E D]
    {b : τ → H} (hb : IsPSpanning p (algebraMap H L ∘ b)) (gap : SeparatedBranches L g Δ)
    (e : ∀ x : L, f (algebraMap L D x) = q (algebraMap L E x)) (x : E) :
    f (algebraMap E D x) = q x := by
  obtain ⟨α, β, af, bq, eqn, N, _, _, k, l, hk, d⟩ := h
  have ab (y : L) : α (algebraMap L D y) = β (algebraMap L E y) :=
    disc_eq hb (α.comp (.algebraMap L D)) (β.comp (.algebraMap L E))
      (by simp [af, bq, e]) (by simp [← IsScalarTower.algebraMap_apply, eqn]) y
  have el : l.hom = k.comp α := by
    refine gap (fun y => ?_) d
    rw [ContractiveHom.comp_apply, ab, IsScalarTower.algebraMap_apply L E D, l.commutes]
    rfl
  rw [← af, ← bq]
  apply congrArg constantCoeff
  exact hk.injective ((DFunLike.congr_fun el _).symm.trans (l.commutes x))

open IntermediateField in
private theorem repeat_eval {m : ℕ} {s : Fin m → E} (hs : ∀ k, IsSeparable H (s k))
    {Z : Type u} [Field Z] [Algebra H Z] (q : ℕ → E →ₐ[H] Z) :
    ∃ i j, i < j ∧ ∀ k, q i (s k) = q j (s k) := by
  let test (i : ℕ) (k : Fin m) := (q i).domRestrict H⟮s k⟯
  have (k : Fin m) := adjoin.finiteDimensional (hs k).isIntegral
  obtain ⟨i, j, h, eqn⟩ := Finite.exists_ne_map_eq_of_infinite test
  have e (k) : q i (s k) = q j (s k) := by
    have := DFunLike.congr_fun (congr_fun eqn k) (AdjoinSimple.gen H (s k))
    exact this
  rcases h.lt_or_gt with h|h
  · exact ⟨i, j, h, e⟩
  · exact ⟨j, i, h, fun k => (e k).symm⟩

/-- Produce a map moving a chosen element. -/
private theorem mover {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
    (D : Subfield Z) {L : Subfield Z} [Fact (L ≤ D)]
    [Algebra.IsSeparable L D] [CompleteSpace L] {x : D} (hx : (x : Z) ∉ L) :
    ∃ f : D →+*₁ Z, (∀ y : D, (y : Z) ∈ L → f y = y) ∧ f x ≠ x := by
  by_contra! h
  let i := ContractiveHom.algebraMap L Z
  have e (l : Lift D i) : l.hom x = x :=
    h l.hom (fun y hy => l.commutes ⟨y, hy⟩)
  obtain ⟨y, rfl⟩ := Lift.mem_range_of_agree (fun l l' => (e l).trans (e l').symm)
  exact hx y.property

end Detection

/-! ## Integrality and descending chains of fields -/

/-- Suppose the frame `g` takes data defined over `H` to a point with wound
reduction over `M`. If `H` is relatively separably closed and its p-generators
form an orthonormal p-basis in `M`, any two contractive embeddings of `M`
agreeing on `H` send `g` to frames with integral ratio. -/
public theorem norm_frame_ratio_le_one {p n : ℕ} [Fact p.Prime] {ι σ : Type} [Fintype ι] [Finite σ]
    {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p]
    [AllRadii M] [Infinite (ResidueRing M)] {H : Subfield M} [CompleteSpace H]
    (sep : ∀ x : M, IsSeparable H x → x ∈ H)
    {x : σ → H} (hx : IsPSpanning p x) (hxM : IsOrthonormalPBasis p (H.subtype ∘ x))
    {U : FrameAction.{u} n ι} {g : Unitriangular n M} {y : ι → M}
    (hy : ∀ j, y j ∈ H) (hw : U.WoundReduction (U.act g y))
    {T : Type u} [NormedField T] [IsUltrametricDist T] [CompleteSpace T] [IsAlgClosed T]
    (f f' : M →+*₁ T) (e : ∀ a : H, f a = f' a) :
    ‖mapFrame f g / mapFrame f' g‖ ≤ 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro Δ hΔ
  obtain ⟨t, a, δ, ha, ht, lo, hi, trap⟩ := exists_perturbationBound hxM hw hΔ
  have gap : SeparatedBranches M g Δ := by
    intro _ _ _ _ _ eqn _
    exact ContractiveHom.ext eqn
  obtain ⟨_, s, hs, test⟩ := detect (H := H) (b := x) hxM.pBasis
    (fun i => ⟨⟨y i, hy i⟩, rfl⟩) hw.1 lo hi trap gap hxM hx (hxM.bound.mono ha.le) ht
  exact (test f f' e (fun k => e ⟨s k, sep _ (hs k)⟩)).bound

/-- Suppose each `D / C i` is finite separable and distinct embeddings over
`C i` send `g` to frames separated by the same gap `Δ > 1`. If p-generators
of the common subfield `H` eventually give p-bases with bounds arbitrarily
close to one, the intermediate fields cannot decrease strictly forever. -/
public theorem not_strictAnti_of_frame_gap {p n : ℕ} [Fact p.Prime] {ι σ τ : Type}
    [Fintype ι] [Finite σ] [Finite τ]
    {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [CompleteSpace Z]
    [CharP Z p] [IsAlgClosed Z]
    {H D : Subfield Z} (C : ℕ → Subfield Z)
    [∀ i, Fact (H ≤ C i)] [∀ i, Fact (C i ≤ D)]
    [CompleteSpace H] [CompleteSpace D] [∀ i, CompleteSpace (C i)]
    [AllRadii D] [Infinite (ResidueRing D)]
    [∀ i, FiniteDimensional (C i) D] [∀ i, Algebra.IsSeparable (C i) D]
    {z : σ → D} (hz : IsOrthonormalPBasis p z)
    {b : τ → H} (hb : IsPSpanning p b)
    (hbC : ∀ a : ℝ, 1 < a → ∀ᶠ i in atTop,
      IsPBasis p (algebraMap H (C i) ∘ b) ∧ PMonomialBound p (algebraMap H (C i) ∘ b) a)
    {U : FrameAction.{u} n ι} {g : Unitriangular n D} {y : ι → D}
    (hy : ∀ j, (y j : Z) ∈ H) (hw : U.WoundReduction (U.act g y))
    {Δ : ℝ} (hΔ : 1 < Δ)
    (gap : ∀ i, SeparatedBranches (C i) g Δ) : ¬StrictAnti C := by
  intro anti
  obtain ⟨t, a, δ, ha, ht, lo, hi, trap⟩ := exists_perturbationBound hz hw hΔ
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hbC a ha)
  have HC (i) : H ≤ C i := Fact.out
  have CD (i) : C i ≤ D := Fact.out
  have : Fact (H ≤ D) := ⟨(HC k).trans (CD k)⟩
  obtain ⟨_, s, hs, test⟩ := detect (hk k le_rfl).1
    (fun i => ⟨⟨y i, hy i⟩, rfl⟩) hw.1 lo hi trap (gap k) hz hb (hk k le_rfl).2 ht

  -- Choose maps moving one stage and fixing the next.
  have moves (i : ℕ) :
      ∃ (f : D →+*₁ Z), (∀ x : D, (x : Z) ∈ C (i+1) → f x = x) ∧
        ∃ x : D, (x : Z) ∈ C i ∧ f x ≠ x := by
    obtain ⟨x, hx, hne⟩ := SetLike.exists_of_lt (anti (Nat.lt_succ_self i))
    obtain ⟨f, hf, hmx⟩ := mover D (x := ⟨x, CD i hx⟩) hne
    exact ⟨f, hf, _, hx, hmx⟩
  choose f fixed moved using moves
  have onH (i) (x : H) : f i (algebraMap H D x) = x := fixed i _ (HC _ x.property)
  let q (i) : C k →+*₁ Z := (f i).comp (.algebraMap _ _)
  obtain ⟨i, j, hj, hij, agree⟩ :
      ∃ i j, k ≤ j ∧ i < j ∧ ∀ l, q i (s l) = q j (s l) := by
    let q' (i : ℕ) : C k →ₐ[H] Z := ⟨(q (k+i)).toRingHom, onH _⟩
    obtain ⟨i, j, hij, agree⟩ := repeat_eval hs q'
    exact ⟨k+i, k+j, Nat.le_add_right .., Nat.add_lt_add_left hij k, agree⟩

  -- Agreement on the tests and on C(j+1) forces agreement on C(k).
  have near := test (f i) (q j) (fun x => (onH i x).trans (onH j x).symm) agree
  obtain ⟨x, hx, hne⟩ := moved j
  have hj' := hj.trans (Nat.le_succ _)
  have : Fact (C (j+1) ≤ C k) := ⟨anti.antitone hj'⟩
  have eqn : f i x = f j x :=
    near.recover (hk _ hj').1.spanning (gap (j+1))
      (fun z =>
        (fixed i _ (anti.antitone (Nat.succ_le_succ hij.le) z.property)).trans
        (fixed j _ z.property).symm)
      ⟨x, anti.antitone hj hx⟩
  exact hne (eqn.symm.trans (fixed i x (anti.antitone hij hx)))

end OAI.AlgebraicGeometry.Resolution.Arcs
