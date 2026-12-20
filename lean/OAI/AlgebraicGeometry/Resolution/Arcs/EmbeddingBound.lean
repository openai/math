module

public import OAI.AlgebraicGeometry.Resolution.Arcs.Averaging
public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatioCriterion
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# A uniform bound for groups of marked automorphisms

Suppose a finite Galois-stable group of marked automorphisms has integral
ratios for a Cartier frame and distinct residue labels at a given element.
`MarkedEmbedding.card_le_degreeBound` bounds its order independently of the
unramified level.

Averaging interpolates the group after a separable additive substitution of degree
equal to the group order. Applied to the change of frame, interpolation gives a formal
group homomorphism with bounded-degree polynomial action. The frame ratio criterion
produces a substitution of bounded degree. Interpolation of a scalar separating the
automorphisms shows that this degree is at least the group order.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified Decimation

universe u

section

/-!
## Interpolation of a formal additive homomorphism

Suppose an upper triangular series becomes polynomial (call this polynomial matrix `A`)
after a separable additive reparametrization `f`. We can prove a formal group law
by checking the law for `A` on a grid. We can also pass degree bounds on polynomial
observables from `A` to the series, dividing by the degree of `f`.
-/

section

variable {k : Type u} [Field k] {K R : Type*} [Field K] [CommRing R] [IsDomain R]
  {n : ℕ} {H : Type*} [Finite H]

section
open Polynomial

/-- Equality testing by interpolation in the extension field. -/
private theorem eq_poly (φ : k →+* K) {t : H → K} (ht : Function.Injective t) {F G : k[X]}
    (hf : F.natDegree < Nat.card H) (hg : G.natDegree < Nat.card H)
    (h : ∀ i, F.eval₂ φ (t i) = G.eval₂ φ (t i)) : F = G := by
  cases nonempty_fintype H
  refine map_injective φ φ.injective (eq_of_natDegree_lt_card_of_eval_eq _ _ ht ?_ ?_)
  · simpa only [eval_map]
  · rw [← Nat.card_eq_fintype_card]
    exact max_lt (natDegree_map_le.trans_lt hf) (natDegree_map_le.trans_lt hg)

/-- Interpolate in one variable at a time to extend a separated identity
from a grid of points. -/
private theorem grid (φ : k →+* R) {t : H → R} (ht : Function.Injective t)
    {P : k[X]} {I : Type*} [Fintype I] (L M : I → k[X])
    (dp : P.natDegree < Nat.card H)
    (dl : ∀ i, (L i).natDegree < Nat.card H) (dm : ∀ i, (M i).natDegree < Nat.card H)
    (h : ∀ a b, P.eval₂ φ (t a + t b) = ∑ i, (L i).eval₂ φ (t a) * (M i).eval₂ φ (t b))
    (x y : R) :
    P.eval₂ φ (x + y) = ∑ i, (L i).eval₂ φ x * (M i).eval₂ φ y := by
  cases nonempty_fintype H
  have extendOne (L : I → k[X]) (d : ∀ i, (L i).natDegree < Nat.card H) (c : I → R) (y : R)
      (e : ∀ a, P.eval₂ φ (t a + y) = ∑ i, (L i).eval₂ φ (t a) * c i) (x : R) :
      P.eval₂ φ (x + y) = ∑ i, (L i).eval₂ φ x * c i := by
    suffices taylor y (P.map φ) = ∑ i, (L i).map φ * C (c i) by
      simpa [taylor_apply, eval_map, eval_finsetSum] using congrArg (eval x) this
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ ht ?_ ?_
    · simpa [taylor_apply, eval_map, eval_finsetSum]
    rw [← Nat.card_eq_fintype_card, natDegree_taylor, max_lt_iff]
    refine ⟨natDegree_map_le.trans_lt dp, ?_⟩
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.pred_lt (by omega))
    intro i _
    exact (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (Nat.le_pred_of_lt (d i)))
  refine extendOne L dl _ y (fun a => ?_) x
  rw [add_comm]
  have e := extendOne M dm (fun i => (L i).eval₂ φ (t a)) (t a)
    (fun b => by rw [add_comm, h]; simp only [mul_comm]) y
  simpa only [mul_comm] using e

end

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open scoped Polynomial
open Polynomial (hom_eval₂ eval₂RingHom)

variable {p : ℕ} [Fact p.Prime] [CharP k p] {f : k[X]}

/-- If the series is additive after applying a separable additive polynomial, it
was already additive (the error term is a root of the polynomial). -/
private theorem series_translate_additive (hf : IsAdditivePolynomial p f) (hf1 : f.coeff 1 ≠ 0)
    {b : k⟦X⟧} (h0 : constantCoeff b = 0)
    (he : translate (f.eval₂ C b) = map C (f.eval₂ C b) + C (f.eval₂ C b)) :
    translate b = map C b + C b := by
  let z := translate b - (map C b + C b)
  have tr : translate.comp C = C.comp (C (R := k)) := RingHom.ext fun _ => translate_C _
  have mp : (map C).comp C = C.comp (C (R := k)) := RingHom.ext fun x => map_C C x
  have hz : f.eval₂ (C.comp C) z = 0 := by
    rw [hom_eval₂, hom_eval₂, hom_eval₂, tr, mp] at he
    apply add_right_cancel (b := f.eval₂ (C.comp C) (map C b + C b))
    rw [← hf.eval₂_add, sub_add_cancel, he, zero_add, hf.eval₂_add]
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hf.coeff_zero
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hz
  rcases mul_eq_zero.mp hz with h|h
  · exact sub_eq_zero.mp h
  exfalso
  have e := congrArg constantCoeff h
  rw [map_zero, hom_eval₂, show constantCoeff z = 0 by simp [z, h0],
      Polynomial.eval₂_at_zero] at e
  simp at e
  exact hf1 (by simpa using e)

/-- Interpolating the group law. We work with the inverse series; thus the
order of factors on the right in `h` (reversed). -/
private theorem formalHom (hf : IsAdditivePolynomial p f) (hf1 : f.coeff 1 ≠ 0)
    {v : Unitriangular n k⟦X⟧} {A : Unitriangular n k[X]}
    (he : ∀ i j, reparam f (v⁻¹ i j) = (A i j : k⟦X⟧))
    (hd : ∀ i j, (A i j).natDegree < Nat.card H)
    (φ : k →+* K) {t : H → K} (ht : Function.Injective t)
    (h : ∀ a b, Unitriangular.map (eval₂RingHom φ (t a + t b)) A =
      Unitriangular.map (eval₂RingHom φ (t b)) A * Unitriangular.map (eval₂RingHom φ (t a)) A) :
    FormalAdditiveHom v := by
  let z := compInverse (f : k⟦X⟧)
  have hz : constantCoeff z = 0 := constantCoeff_compInverse _
  have h0 : constantCoeff (f : k⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hf.coeff_zero]
  have hu : IsUnit (coeff 1 (f : k⟦X⟧)) := by
    rwa [Polynomial.coeff_coe, isUnit_iff_ne_zero]
  have e : f.eval₂ C z = X :=
    (reparam_coe hz f).symm.trans (reparam_compInverse_right h0 hu)
  have trz := series_translate_additive hf hf1 hz (by rw [e, translate_X, map_X])
  have ev (i j) : v⁻¹ i j = (A i j).eval₂ C z := by
    rw [← reparam_compInverse_leftInverse h0 hu (v⁻¹ i j), he]
    exact reparam_coe hz _
  -- We have v⁻¹ = A(z) with z additive, so we're reduced to checking the
  -- group law for A evaluated in k⟦X⟧⟦X⟧.
  apply inv_injective
  rw [mul_inv_rev, ← map_inv, ← map_inv, ← map_inv]
  apply Unitriangular.ext
  intro i j
  rw [Unitriangular.mul_apply]
  have tr : translate.comp C = C.comp (C (R := k)) := RingHom.ext fun _ => translate_C _
  have mp : (map C).comp C = C.comp (C (R := k)) := RingHom.ext fun x => map_C C x
  simp only [Unitriangular.map_apply, ev, hom_eval₂, tr, mp]
  rw [trz, add_comm]
  -- We can check this over K, so that we have enough points to interpolate.
  let ι := C.comp (C (R := K))
  apply map_injective _ (map_injective _ φ.injective)
  have comm : (map (map φ)).comp (C.comp C) = ι.comp φ := RingHom.ext (by simp [ι])
  simp only [map_sum, map_mul, hom_eval₂, comm, map_add]
  refine grid _ (ι.injective.comp ht) (A i) (fun r => A r j)
    (hd _ _) (hd i) (fun r => hd _ _) ?_ _ _
  intro a b
  have e' := h b a
  rw [add_comm] at e'
  have e'' := congrArg (fun m : Unitriangular n K => ι (m i j)) e'
  simpa only [Unitriangular.mul_apply, Unitriangular.map_apply, Polynomial.coe_eval₂RingHom,
    map_sum, map_mul,
    hom_eval₂, map_add, Function.comp_apply] using e''

private theorem coeComp (F G : k[X]) :
    (F.comp G : k⟦X⟧) = F.eval₂ C G := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_comp, Polynomial.eval₂_C_X_eq_coe]

/-- A degree bound on polynomial observables obtained from the action. -/
private theorem degree_act (hf : constantCoeff (f : k⟦X⟧) = 0) (hp : 0 < f.natDegree)
    {v : Unitriangular n k⟦X⟧} {A : Unitriangular n k[X]}
    (he : ∀ i j, reparam f (v i j) = (A i j : k⟦X⟧))
    (hd : ∀ i j, (A i j).natDegree < f.natDegree)
    {ι : Type} [Fintype ι] {w : ι → k} (U : FrameAction n ι) {i : ι}
    (hi : IsPolynomial (U.act v (C ∘ w) i)) :
    HasDegreeLE (U.act v (C ∘ w) i) U.degree := by
  obtain ⟨P, hP⟩ := hi
  rw [← hP, hasDegreeLE_coe]
  apply Nat.le_of_mul_le_mul_right _ hp
  have e : P.comp f = U.act A (Polynomial.C ∘ w) i := by
    apply Polynomial.coe_injective k
    rw [coeComp]
    change Polynomial.aeval _ P = Polynomial.coeToPowerSeries.ringHom _
    rw [← reparam_coe hf, hP, U.map_act_apply, U.map_act_apply]
    congr 1
    · exact Unitriangular.ext he
    · funext j
      simp
  rw [← Polynomial.natDegree_comp, e]
  exact U.degree_act (.of_entry fun i j => (hd i j).le) (fun _ => by simp) i

/-- A series becoming the coordinate after `f` requires substitution degree at least
the degree of `f` to become polynomial. This will ultimately control the
number of interpolation points. -/
private theorem le_substitution_degree (hf : constantCoeff (f : k⟦X⟧) = 0)
    (hf1 : f.coeff 1 ≠ 0) {z : k⟦X⟧} (hz : reparam f z = X)
    {A : AdditiveSubstitution p k} (h : z ∈ A.polynomialSubring) : f.natDegree ≤ A.cover.natDegree := by
  obtain ⟨P, hp⟩ := (A.mem_polynomialSubring_iff _).mp h
  have eq : f.eval₂ C z = X := by
    apply reparam_injective hf
    · rwa [Polynomial.coeff_coe, isUnit_iff_ne_zero]
    have hc : (reparam (f : k⟦X⟧)).comp C = C := RingHom.ext (by simp)
    rw [hom_eval₂, hc, hz, Polynomial.eval₂_C_X_eq_coe, reparam_X hf]
  let φ := iterateFrobenius k p A.twist
  have e : (f.map φ).comp P = A.cover := by
    have h' : C.comp φ = A.twistedMap.comp C := RingHom.ext (by simp [φ, iterateFrobenius_def])
    apply Polynomial.coe_injective k
    rw [coeComp, hp, Polynomial.eval₂_map, h', ← hom_eval₂, eq, A.twistedMap_X]
  apply Nat.le_of_dvd A.natDegree_cover_pos
  rw [← e, Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective φ.injective]
  exact dvd_mul_right ..

end

/-! ## Interpolation on averaging outputs -/

open BoundedSeries

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  {p n : ℕ} {M D : Subfield Z}

/-- The change in a frame matrix under the automorphism `σ`. -/
private def jump (g : Unitriangular n M) (σ : M ≃+* M) : Unitriangular n M :=
  Unitriangular.map σ.toRingHom g / g

/-- The jumps are a cocycle, so the reduced jumps form an anti-homomorphism. -/
private theorem reduction_jump_mul {g : Unitriangular n M} {σ η : M ≃+* M} {Y : Set Z}
    (hd : σ ∈ automorphisms Y M)
    (hσ : ‖jump g σ‖ ≤ 1) (hη : ‖jump g η‖ ≤ 1) :
    (jump g (σ * η)).reduction = (jump g η).reduction * (jump g σ).reduction := by
  have cocycle : jump g (σ * η) = Unitriangular.map σ.toRingHom (jump g η) * jump g σ := by
    unfold jump
    rw [map_div, div_mul_div_cancel]
    rfl
  have hn (i j) : ‖σ ((jump g η) i j)‖ ≤ 1 := by
    rw [automorphisms.norm hd]
    exact Unitriangular.norm_le_one_iff.mp hη i j
  rw [cocycle, Unitriangular.reduction_mul (Unitriangular.norm_le_one_iff.mpr hn) hσ]
  have e : (Unitriangular.map σ.toRingHom (jump g η)).reduction = (jump g η).reduction := by
    obtain ⟨c, hc, h⟩ := hd.1
    apply Unitriangular.ext
    intro i j
    have hx := Unitriangular.norm_le_one_iff.mp hη i j
    exact (Reduction.residue_eq_residue (hn i j) hx).mpr ((h _).trans_lt
      ((mul_le_of_le_one_right hc.1.le hx).trans_lt hc.2))
  rw [e]

variable [Fact (D ≤ M)] {H : Subgroup (M ≃+* M)} {a : D}
  (A : Averaging p H a)

private theorem mean_one : A.mean 1 = 1 := by rw [A.mean_eq_shift_of_fixed _ (by simp), map_one]

/-- The entrywise average of a unitriangular frame matrix. -/
private def mean (g : Unitriangular n D) : Unitriangular n (BoundedSeries D) where
  toMatrix := g.toMatrix.map A.mean
  diag_one i := by rw [Matrix.map_apply, g.diag_one, mean_one]
  below_diag_zero h := by
    rw [Matrix.map_apply, g.below_diag_zero h, A.mean_eq_shift_of_fixed _ (by simp), map_zero]

/-- Ratio tracking the effect of a shift with trivial reduction on the frame. -/
private def ratio (g : Unitriangular n D) : Unitriangular n (BoundedSeries D) :=
  Unitriangular.map A.shift.toRingHom g / mean A g

/-- The induced inclusion of residue fields. -/
private abbrev embed : ResidueRing D →+* ResidueRing M := ResidueRing.map (ContractiveHom.algebraMap D M)

/-- The averaging property applied to the entries of the inverse ratio.
Reparametrizing their reductions realizes the low-degree polynomial
interpolation of reduced jumps at the nodes. -/
private theorem interpolate (g : Unitriangular n D)
    (hg : ∀ σ ∈ H, ‖jump (Unitriangular.map (algebraMap D M) g) σ‖ ≤ 1) :
    ‖ratio A g‖ ≤ 1 ∧
    ∃ R : Unitriangular n (Polynomial (ResidueRing D)),
      (∀ i j, PowerSeries.reparam A.cover ((ratio A g).reduceCoeff⁻¹ i j) = R i j) ∧
      (∀ i j, (R i j).natDegree < Nat.card H) ∧
      ∀ σ : H, Unitriangular.map (Polynomial.eval₂RingHom embed (A.residueLabel σ)) R =
        (jump (Unitriangular.map (algebraMap D M) g) σ.val).reduction := by
  let h := (ratio A g)⁻¹
  let v := Unitriangular.map (PowerSeries.reparam A.cover) h.reduceCoeff
  let r (σ : H) := jump (Unitriangular.map (algebraMap D M) g) σ.val
  have aux (i j) : ‖h i j‖ ≤ 1 ∧ ∃ P : Polynomial (ResidueRing D),
      P.natDegree < Nat.card H ∧ v i j = P ∧
      ∀ σ, P.eval₂ embed (A.residueLabel σ) = (r σ).reduction i j := by
    have he : (∑ k, A.mean (g i k) * A.shift (g⁻¹ k j)) = h i j := by
      dsimp only [h, ratio]
      rw [inv_div, div_eq_mul_inv, ← map_inv]
      rfl
    have rz (σ : H) : (∑ k, σ.val (algebraMap D M (g i k)) *
        algebraMap D M (g⁻¹ k j)) = r σ i j := by
      dsimp only [r, jump]
      rw [div_eq_mul_inv, ← map_inv]
      rfl
    have hp := A.interpolation (g i) (fun k => g⁻¹ k j)
    simp only [rz, he, Polynomial.eval_map] at hp
    exact hp fun σ => Unitriangular.norm_le_one_iff.mp (hg _ σ.prop) i j
  have hn : ‖ratio A g‖ ≤ 1 := by
    rw [← Unitriangular.norm_inv]
    exact Unitriangular.norm_le_one_iff.mpr fun i j => (aux i j).1
  choose P hp hv he using fun i j => (aux i j).2
  let R : Unitriangular n (Polynomial (ResidueRing D)) := {
    toMatrix := Matrix.of P
    diag_one i := Polynomial.coe_injective _ (by rw [Matrix.of_apply, ← hv, Unitriangular.diag_one,
      Polynomial.coe_one])
    below_diag_zero h' := Polynomial.coe_injective _ (by rw [Matrix.of_apply, ← hv, v.below_diag_zero h',
      Polynomial.coe_zero])
  }
  rw [← Unitriangular.reduceCoeff_inv hn]
  exact ⟨hn, R, hv, hp, fun σ => Unitriangular.ext (fun i j => he i j σ)⟩

variable [Finite H]

/-- Scalar interpolation: the averaged jump of the separating element,
after reduction and reparametrization, must be exactly `X` as it is `X`
on the nodes. -/
private theorem interpolate_scalar (hh : 1 < Nat.card H)
    (ha : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    PowerSeries.reparam A.cover (reduceCoeff (A.mean a - A.shift a)) = PowerSeries.X := by
  have hi := A.interpolation ![a, 1] ![1, -a]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    mean_one, one_mul, mul_one, ← sub_eq_add_neg, ← A.residueLabel_eq, Polynomial.eval_map] at hi
  obtain ⟨-, P, hd, he, hp⟩ := hi (fun σ => by
    by_cases h : σ.val = 1
    · simp [h]
    · exact (ha _ σ.prop h).le)
  have e : P = Polynomial.X := eq_poly embed A.residueLabel_injective hd
    (by rwa [Polynomial.natDegree_X]) (fun σ => by rw [hp, Polynomial.eval₂_X])
  rw [he, e, Polynomial.coe_X]

variable [Fact p.Prime] [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
  {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z}

/-! ## Conclusion -/

include A in
private theorem card_le_of_interpolation (h : s.CompleteCoordinateBasis X D) (P : CartierFrame s X D)
    (hd : H ≤ automorphisms (s.coordinateRing X) M)
    (hg : ∀ σ ∈ H, ‖jump (Unitriangular.map (algebraMap D M) P.basisChange) σ‖ ≤ 1)
    (ha : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nat.card H ≤ Decimation.degreeBound p P.action (ResidueRing D) P.action.degree := by
  let v := (ratio A P.basisChange).reduceCoeff
  have h0 : PowerSeries.constantCoeff (A.cover : PowerSeries (ResidueRing D)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      A.isAdditive.coeff_zero]
  -- Interpolate, obtaining `FormalAdditiveHom v`.
  obtain ⟨hn, R, he, hdeg, eval⟩ := interpolate A P.basisChange hg
  have hom : FormalAdditiveHom v := by
    refine formalHom A.isAdditive A.linear_ne_zero he hdeg embed A.residueLabel_injective (fun σ η => ?_)
    rw [← A.residueLabel_mul, eval, eval, eval]
    exact reduction_jump_mul (hd σ.prop) (hg _ σ.prop) (hg _ η.prop)
  -- Apply the frame ratio criterion to the shift and the mean.
  have ht (i) : (A.shift ⟨X i, h.mem i⟩).IsTate := by
    rw [← A.mean_eq_shift_of_fixed ⟨X i, h.mem i⟩ (fun σ => (hd σ.prop).2 _ (s.mem_coordinateRing X i))]
    exact A.isTate_mean _
  obtain ⟨poly, criterion⟩ := P.dist_lt_one_and_exists_tate_substitution h _ A.constantCoeff_shift
    (HasTrivialReduction.of_dist_lt_one A.dist_shift_lt_one) ht
    (AdditiveSubstitution.Integral.id p D)
    (mean A P.basisChange) (Unitriangular.ext fun _ _ => A.constantCoeff_mean _)
      (fun _ _ => AdditiveSubstitution.Integral.mem_tateSubring _ (A.isTate_mean _)) hn
  have delta : PolynomialTranslationRatio (Unitriangular.map
    (AdditiveSubstitution.Integral.id p D).reduction.twistedMap v) := by
    have e : Unitriangular.map (AdditiveSubstitution.Integral.id p D).reduction.twistedMap v = v :=
      Unitriangular.ext fun i j => by simp
    exact e.symm ▸ hom.polynomialTranslationRatio
  obtain ⟨-, B, tate, -, bound⟩ := criterion delta
  refine le_trans ?_ (bound _ rfl hom fun i => ?_)
  · -- The substitution degree bounds the order by scalar interpolation.
    rcases le_or_gt (Nat.card H) 1 with hle | hlt
    · exact hle.trans B.toAdditiveSubstitution.natDegree_cover_pos
    have htate := B.tateSubring.sub_mem (B.mem_tateSubring (A.isTate_mean a)) (tate a)
    rw [← B.natDegree_cover_reduction, ← A.degree_eq_card]
    exact le_substitution_degree h0 A.linear_ne_zero (interpolate_scalar A hlt ha)
      (B.reduceCoeff_mem_polynomialSubring htate)
  · -- Required degree bound follows from interpolation and polynomiality.
    apply degree_act h0 (Polynomial.le_natDegree_of_ne_zero A.linear_ne_zero) he (by rwa [A.degree_eq_card])
    rw [AdditiveSubstitution.Integral.reduction_id, AdditiveSubstitution.polynomialSubring_id] at poly
    exact poly i

end

/-- A Cartier frame bounds the order of any finite Galois-stable group of marked
automorphisms with integral frame ratios and distinct residue labels at `a`.
The upper bound depends only on the frame, uniformly in the unramified level. -/
public theorem card_le_degreeBound {p n : ℕ} [Fact p.Prime] {Z : Type u}
    [NormedField Z] [IsUltrametricDist Z] [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}
    (h : s.CompleteCoordinateBasis X D) (P : CartierFrame s X D)
    (M : Subfield Z) [Fact (D ≤ M)] (hM : IsLevel D M)
    (H : Subgroup (M ≃+* M)) [Finite H] (hs : IsGaloisStable D H)
    (hd : H ≤ automorphisms (s.coordinateRing X) M)
    (hg : ∀ σ ∈ H, let g := Unitriangular.map (algebraMap D M) P.basisChange;
      ‖Unitriangular.map σ.toRingHom g / g‖ ≤ 1)
    (a : D) (ha : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nat.card H ≤ Decimation.degreeBound p P.action (ResidueRing D) P.action.degree := by
  obtain ⟨A⟩ := exists_averaging h hM hs hd a ha
  exact card_le_of_interpolation A h P hd hg ha

end OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
