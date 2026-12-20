module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
public import OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
public import OAI.RingTheory.AdditivePolynomial
import OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame
import OAI.AlgebraicGeometry.Resolution.Arcs.FrameFactorization
import OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatioCriterion
import OAI.Analysis.Nonarchimedean.ContractiveRadius
import OAI.Analysis.Nonarchimedean.Unramified.Extension
import OAI.RingTheory.AdditiveSubstitution.Interpolation
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Tate descent and translations with nontrivial reduction

Suppose a strict motion becomes Tate after an integral substitution and is polynomial
on the marked coordinates. Translate by a root of the substitution and take constant
terms. The resulting map is a Frobenius iterate of a marked embedding.

When all such embeddings are trivial, translation preserves the constant terms.
Uniqueness for a p-basis implies that the translated series are unchanged. Tate descent
then shows that the original motion was already Tate.

A motion at the maximal contractive radius cannot be both strict and Tate. Trivial
reduction would imply both properties by frame preparation, the frame ratio criterion and
Tate descent.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open MarkedEmbedding
open OAI.Analysis.Nonarchimedean Unramified Reduction

universe u

/-! ### Roots on an unramified level -/

section

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem split_level {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
    [CharP Z p] {D : Subfield Z} (A : AdditiveSubstitution.Integral p D) :
    ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧
      (A.map (ContractiveHom.algebraMap D M)).cover.Splits := by
  let B := A.map (ContractiveHom.algebraMap D Z)
  have hr (x : Z) (hx : x ∈ A.cover.rootSet Z) : B.cover.eval x = 0 :=
    (eval_map_algebraMap _ _).trans (mem_rootSet.mp hx).2
  obtain ⟨M, h, hM, -, hs⟩ := exists_level_split A.separable
    (fun x hx => B.norm_root_le (hr x hx)) (fun x hx y hy => B.root_gap (hr x hx) (hr y hy))
  exact ⟨M, h, hM, hs⟩

end

/-! ### Invariance under translation by the roots -/

section

variable {p : ℕ} [Fact p.Prime] {Z : Type*} [NormedField Z] [CharP Z p]
    {D M : Subfield Z} {Y : Set Z}
    {ι : Type*} [Finite ι] {x : ι → D}

/-- Membership from membership on a p-spanning family and high powers. -/
theorem mem_of_pow_mem (hx : IsPSpanning p x) {σ : D →+* Z}
    (hx' : ∀ i, σ (x i) ∈ M)
    {n : ℕ} (h : ∀ z, σ z ^ p ^ n ∈ M) : ∀ z, σ z ∈ M := by
  classical
  let := Fintype.ofFinite ι
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    intro z
    obtain ⟨c, rfl⟩ := hx.surjective_pSum z
    rw [map_pSum, pSum_eq, sum_pow_char_pow]
    refine M.sum_mem fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_succ', pMonomial_eq]
    exact M.mul_mem (h _) (M.pow_mem (M.prod_mem (fun j _ => M.pow_mem (hx' j) _)) _)

variable [IsAlgClosed Z]

theorem eq_iterateFrobenius_of_rigid [Fact (D ≤ M)]
    (hd : IsRigid Y D) (hx : IsPSpanning p x) (hy : ∀ i,
      (x i : Z) ∈ Y) (hM : IsLevel D M)
    (n : ℕ) (σ : D →+* M)
    (fix : ∀ z : D, (z : Z) ∈ Y → σ z = algebraMap D M z ^ p ^ n)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (bd : ∀ z, ‖σ z - algebraMap D M z ^ p ^ n‖ ≤ (r * ‖z‖) ^ p ^ n)
    (z : D) :
    σ z = algebraMap D M z ^ p ^ n := by
  let e := iterateFrobeniusEquiv Z p n
  let g := e.symm.toRingHom.comp (M.subtype.comp σ)
  have hg (w) : g w ^ p ^ n = σ w := e.apply_symm_apply _
  have fixed (w : D) (hw : (w : Z) ∈ Y) : g w = w := by
    apply e.injective
    change g w ^ p ^ n = (w : Z) ^ p ^ n
    rw [hg, fix _ hw]; rfl
  have close : IsClose g := by
    refine ⟨r, hr, fun w =>
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr.1.le (norm_nonneg _))
        (pow_ne_zero n (NeZero.ne p))).mp ?_⟩
    rw [← norm_pow, sub_pow_char_pow, hg]
    exact bd w
  have level : InLevel D g := by
    refine ⟨M, inferInstance, hM, mem_of_pow_mem hx (fun i => ?_) (n := n) (fun w => ?_)⟩
    · rw [fixed _ (hy i)]
      exact (algebraMap D M (x i)).property
    · rw [hg]; exact (σ w).property
  apply Subtype.ext
  rw [← hg, hd g ⟨close, fixed, level⟩]
  rfl

open BoundedSeries
variable [IsUltrametricDist Z]

/-- Eliminate the substitution when every marked embedding is trivial. -/
theorem isTate_of_rigid [CompleteSpace D] [Infinite D]
    (hd : IsRigid Y D) (hx : IsPSpanning p x) (hy : ∀ i, (x i : Z) ∈ Y)
    (τ : D →+*₁ BoundedSeries D)
    (base : ∀ z, constantCoeff (τ z) = z) (strict : dist τ C < 1)
    (hp : ∀ z : D, (z : Z) ∈ Y → IsPolynomial (τ z))
    (A : AdditiveSubstitution.Integral p D) (ht : ∀ z, τ z ∈ A.tateSubring)
    (y : D) : IsTate (τ y) := by
  -- Lift τ to a splitting field and apply the substitution there.
  obtain ⟨L, _, hL, hs⟩ := split_level A
  let i := ContractiveHom.algebraMap D L
  have := hL.complete
  have := Infinite.of_injective i i.isometry.injective
  obtain ⟨κ, _, N, hN⟩ := AdditiveSubstitution.RootEnumeration.exists_of_splits (A.map i) hs
  let f := (map i).comp τ
  have hf (z) : f z = map i (τ z) := rfl
  let u := liftTateHom (N.substitution.twistedMap.comp f.toRingHom) (fun z => by
    change f z ∈ N.substitution.tateSubring
    rw [hN, hf, A.map_mem_tateSubring_iff]
    exact ht z)
  have hu (z) : ofTate (u z) = N.substitution.twistedMap (f z) := rfl
  have hu0 (z) : constantCoeff (ofTate (u z)) = i z ^ p ^ N.substitution.twist := by
    rw [hu, N.substitution.constantCoeff_twistedMap, hf, constantCoeff_map, base]
  suffices inv : ∀ j, N.translate j (u y) = u y by
    have d := N.isTate_weighted_trace (u y)
    simp_rw [inv, ← Finset.sum_mul] at d
    rw [N.sum_tateWeight, one_mul, hu, N.substitution.twistedMap_apply,
      reparam_compInverse_leftInverse N.substitution.isReversible, isTate_mapFrobenius_iff, hf,
        isTate_map_iff i.isometry] at d
    exact d
  intro j
  -- On the marked coordinates, τ is polynomial and translation fixes u.
  have fixed (z : D) (hz : (z : Z) ∈ Y) : N.translate j (u z) = u z := by
    obtain ⟨g, hg⟩ : IsPolynomial (f z) := (hp z hz).map i
    have eq := hu z
    rw [← hg, N.substitution.twistedMap_ofPolynomial, ofPolynomial_eq] at eq
    have hc := N.translate_cover j
    rw [N.translate_ofPolynomial] at hc
    rw [isometry_ofTate.injective eq, N.translate_ofPolynomial, Polynomial.comp_assoc,
      Tate.ofPolynomial_injective hc]
  -- Translation fixes constant terms because marked embeddings are trivial.
  let π := (constantCoeff.comp ofTate).comp (N.translate j)
  have hπ (z : L) : π (Tate.C z) = z := by simp [π, N.translate_C]
  have based (z) : π (u z) = constantCoeff (ofTate (u z)) := by
    obtain ⟨r, hr, hr'⟩ := exists_between strict
    rw [hu0]
    refine eq_iterateFrobenius_of_rigid hd hx hy hL N.substitution.twist (π.toRingHom.comp u) ?_ r
      ⟨dist_nonneg.trans_lt hr, hr'⟩ ?_ z
    · intro w hw
      change constantCoeff (ofTate (N.translate j (u w))) = _
      rw [fixed w hw, hu0]; rfl
    · intro w
      change ‖π (u w) - i w ^ p ^ N.substitution.twist‖ ≤ _
      rw [← hπ (i w ^ p ^ N.substitution.twist), ← map_sub]
      apply (π.norm_le _).trans
      rw [← norm_ofTate, map_sub, ofTate_C, hu, ← N.substitution.twistedMap_C, ← map_sub,
        N.substitution.norm_twistedMap, hf, ← map_C, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (((map i).norm_le _).trans
        ((τ.norm_sub_le C w).trans (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)))) _
  -- The translated and original maps agree by p-spanning.
  have e : (ofTate.comp (N.translate j)).toRingHom.comp u = ofTate.toRingHom.comp u :=
    hx.boundedSeries_ext' based (fun k => congrArg ofTate (fixed _ (hy k)))
  exact isometry_ofTate.injective (DFunLike.congr_fun e y)

end

open BoundedSeries

/-! ### At the boundary -/

/-- If the coordinate ring admits only the inclusion as a marked embedding, a
shift of the first coordinate at the maximal radius has nontrivial reduction. -/
public theorem exists_shift_nontrivial_reduction {p n : ℕ} [Fact p.Prime]
    {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    {s : DefectField p n Z} {m : ℕ} {X : Fin (m+1) → Z} {D : Subfield Z}
    (h : s.CompleteCoordinateBasis X D) (hd : IsRigid (s.coordinateRing X) D) :
    ∃ (c : D) (τ : D →+*₁ BoundedSeries D), (c : Z) ∈ s.ground ∧ c ≠ 0 ∧
      (∀ a, constantCoeff (τ a) = a) ∧
      (∀ j, τ ⟨X j, h.mem j⟩ = C ⟨X j, h.mem j⟩ + C (if j = 0 then c else 0) * BoundedSeries.X) ∧
      ¬ HasTrivialReduction τ := by
  have := h.sphericallyComplete
  have := h.radii
  have := h.infinite
  have := s.perfect
  have : Infinite D := Infinite.of_surjective residue (fun x => by
    obtain ⟨y, -, rfl⟩ := exists_residue x
    exact ⟨y, rfl⟩)
  let i := Subfield.inclusion h.ground_le
  have radii (r) (hr : 0 < r) : ∃ c : D, (c : Z) ∈ s.ground ∧ ‖c‖ = r := by
    obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
    exact ⟨i x, x.property, hx⟩
  obtain ⟨c, τ, hc, hc0, base, shift, boundary⟩ := ContractiveRadius.exists_maximal_shift h.pBasis
    (fun j => if j = 0 then 1 else 0) ⟨0, by simp⟩ _ radii
  simp only [mul_ite, mul_one, mul_zero] at shift
  refine ⟨c, τ, hc, hc0, base, shift, fun trivialReduction => ?_⟩
  have fixed (z : D) (hz : (z : Z) ∈ s.ground) : τ z = C z := by
    apply toPowerSeries_injective
    have e := powerSeries_apply_of_perfect p i (toPowerSeries.comp τ.toRingHom) ⟨_, hz⟩
    change toPowerSeries (τ z) = PowerSeries.C (constantCoeff (τ z)) at e
    rw [e, base, toPowerSeries_C]
  have coordinateRing : ∀ z : D, (z : Z) ∈ s.coordinateRing X → IsPolynomial (τ z) := by
    refine h.coordinateRing_ind (BoundedSeries.polynomialSubring.comap τ.toRingHom) ?_ ?_
    · intro z hz
      change IsPolynomial (τ z)
      rw [fixed z hz]; exact isPolynomial_C _
    · rintro ⟨_, _⟩ ⟨j, rfl⟩
      change IsPolynomial (τ _)
      rw [shift]
      exact (isPolynomial_C _).add ((isPolynomial_C _).mul isPolynomial_X)
  -- Factor the transported frame and apply the displacement criterion.
  obtain ⟨P⟩ := CartierFrame.nonempty h
  obtain ⟨b, hb⟩ := h.exists_orthonormalPBasis
  have scales (r) (hr : 0 < r) : ∃ z, ‖z‖ = r ∧ τ z = C z :=
    let ⟨z, hz, hn⟩ := radii r hr
    ⟨z, hn, fixed z hz⟩
  obtain ⟨A, f, eq, poly, bd, delta⟩ :=
    exists_frame_factorization hb τ trivialReduction base scales h.pBasis.spanning
      (fun j => ⟨_, by split <;> simp [fixed c hc], shift j⟩)
      (fun i => coordinateRing _ (P.originalData_mem i)) (P.woundReduction h)
  obtain ⟨strict, B, htate, -⟩ :=
    (P.dist_lt_one_and_exists_tate_substitution h τ base trivialReduction
      (fun j => (coordinateRing _ (s.mem_coordinateRing X j)).isTate)
      A f eq (fun i j => A.polynomialSubring_le_tateSubring (poly i j)) bd).2 delta
  -- Remove the substitution, contradicting maximality.
  exact boundary strict
    (isTate_of_rigid hd h.pBasis.spanning (s.mem_coordinateRing X) τ base strict coordinateRing B htate)

end OAI.AlgebraicGeometry.Resolution.Arcs
