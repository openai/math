module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import OAI.AlgebraicGeometry.Resolution.Arcs.JetCancellation
import Mathlib.Algebra.CharP.Reduced
import OAI.LinearAlgebra.Unitriangular.Superdiagonal

/-!
# Polynomial factors from decimation

For a formal homomorphism v, if v⁻¹ ⋅ w is polynomial, jet cancellation
and a degree count give a factor in the stabilizer of w. To reduce to
this case, we first split a series with polynomial translation ratio
after an additive substitution into a reparametrized homomorphism
and a factor that is polynomial after substitution.

`exists_stabilizer_factor` gives the resulting factorization for a frame
action. For a scalar series we use a matrix of size two to derive
polynomiality from a rational or additive relation.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

universe u

section Stabilizer

variable {p n : ℕ} [Fact p.Prime]

section
variable {R : Type*} [CommRing R]

/-- Polynomiality reflects through Frobenius. -/
theorem isPolynomial_of_frobenius [CharP R p] [IsDomain R] {a : ℕ} {f : R⟦X⟧}
    (h : IsPolynomial (f ^ p ^ a)) : IsPolynomial f := by
  rwa [← reparam_map_iterateFrobenius, isPolynomial_reparam_X_pow (NeZero.ne _),
    isPolynomial_map_iff (iterateFrobenius_inj R p a)] at h

/-- A polynomial is zero if it vanishes through its degree. -/
theorem eq_zero_of_dvd_of_degree_lt {d e : ℕ} {f : R⟦X⟧} (hlt : d < e) (h : HasDegreeLE f d)
    (hd : X ^ e ∣ f) : f = 0 := by
  ext i
  rw [map_zero]
  rcases lt_or_ge i e with hi | hi
  · exact X_pow_dvd_iff.mp hd i hi
  · exact h _ (hlt.trans_le hi)

end

variable {k : Type u} [Field k] [CharP k p] {A : AdditiveSubstitution p k}
    {v f : Unitriangular n k⟦X⟧}

/-! ### Descent

We seek f which is both linked to v and a formal homomorphism.

1. Right multiplication by polynomial components doesn't disturb the
   polynomial translation ratio condition. Use gap splitting to factor
   a series v satisfying this condition into a formal homomorphism in
   X^q and a polynomial right factor. This works at any q = p^a.
2. Apply to α(v), project to find g linked to v.
3. g satisfies the condition too. So do a second gap splitting
   to reach f.
-/

private theorem delta_mul (hv : PolynomialTranslationRatio v) (hf : ∀ i j, IsPolynomial (f i j)) :
    PolynomialTranslationRatio (v * f) := by
  unfold PolynomialTranslationRatio
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ (Unitriangular.map translate v)]
  refine Unitriangular.EntriesIn.mul (s := polynomialSubring)
    (Unitriangular.EntriesIn.inv ?_) (Unitriangular.EntriesIn.mul hv ?_)
  · exact fun i j => (hf i j).map C
  · exact fun i j => (hf i j).translate

private theorem delta_of_frob (a : ℕ)
    (h : PolynomialTranslationRatio (Unitriangular.map (iterateFrobenius _ p a) v)) :
      PolynomialTranslationRatio v := by
  intro i j
  apply isPolynomial_of_frobenius (p := p) (a := a)
  rw [← iterateFrobenius_def, ← Unitriangular.map_apply, map_mul, map_inv,
    ← Unitriangular.map_comp, ← Unitriangular.map_comp,
    ← RingHom.iterateFrobenius_comm, ← RingHom.iterateFrobenius_comm]
  exact h i j

variable (p) in
/-- Split off a homomorphism modulo a polynomial right factor. -/
theorem exists_formal_factor_after_frobenius (h : PolynomialTranslationRatio v) (a : ℕ) :
    ∃ f : Unitriangular n k⟦X⟧, FormalAdditiveHom f ∧
      ∀ i j, IsPolynomial ((v⁻¹ * Unitriangular.map (reparam (X ^ p ^ a)) f) i j) := by
  let c := Unitriangular.map C (Unitriangular.map constantCoeff v)⁻¹
  have hc : ∀ i j, IsPolynomial (c i j) := fun _ _ => isPolynomial_C _
  have hb : Unitriangular.map constantCoeff (v * c) = 1 := by
    rw [map_mul]
    have : Unitriangular.map constantCoeff c = (Unitriangular.map constantCoeff v)⁻¹ := by
      ext; simp only [c, Unitriangular.map_apply, constantCoeff_C]
    rw [this, mul_inv_cancel]
  obtain ⟨t, hcut, ht⟩ := ((eventually_splitsAt p (delta_mul h hc) hb).and
    (Filter.eventually_ge_atTop a)).exists
  obtain ⟨H, hH, he⟩ := hcut.split
  refine ⟨_, formal_expand (p := p) hcut.formal_tail (t - a), ?_⟩
  have eq : (reparam (X ^ p ^ a)).comp (reparam (X ^ p ^ (t - a))) =
      reparam ((X : k⟦X⟧) ^ p ^ t) := by
    ext : 1
    rw [RingHom.comp_apply, reparam_reparam _ (by simp [NeZero.ne p]), map_pow,
      reparam_X (by simp [NeZero.ne p]), ← pow_mul, ← pow_add, Nat.add_sub_of_le ht]
  rw [← Unitriangular.map_comp, eq, eq_mul_inv_of_mul_eq he.symm,
    ← mul_assoc, inv_mul_cancel_left]
  exact Unitriangular.EntriesIn.mul (s := polynomialSubring) hc
    (Unitriangular.EntriesIn.inv (fun i j => (hH i j).isPolynomial))

variable (p) in
include p in
theorem exists_formal_factor (h : PolynomialTranslationRatio v) :
    ∃ f : Unitriangular n k⟦X⟧, FormalAdditiveHom f ∧ ∀ i j, IsPolynomial ((v⁻¹ * f) i j) := by
  simpa using exists_formal_factor_after_frobenius p h 0

private def StabilizerRelation (v f : Unitriangular n k⟦X⟧) (A : AdditiveSubstitution p k) : Prop :=
  ∀ i j, (v⁻¹ * Unitriangular.map (reparam A.coordinate) f) i j ∈ A.polynomialSubring

private theorem StabilizerRelation.trans {e : Unitriangular n k⟦X⟧} {B : AdditiveSubstitution p k}
    (hf : StabilizerRelation v f A) (he : StabilizerRelation f e B) :
    StabilizerRelation v e (A.trans B) := by
  have eq : v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e =
      (v⁻¹ * Unitriangular.map (reparam A.coordinate) f) *
        Unitriangular.map (reparam A.coordinate)
          (f⁻¹ * Unitriangular.map (reparam B.coordinate) e) := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left, A.coordinate_trans]
    congr 1
    ext
    simp [reparam_reparam _ B.constantCoeff_coordinate]
  rw [StabilizerRelation, eq]
  exact Unitriangular.EntriesIn.mul (fun i j => A.polynomialSubring_le_trans B (hf i j))
    (fun i j => (A.reparam_coordinate_mem_trans_iff B _).mpr (he i j))

private theorem twistedMap_coordinate (A : AdditiveSubstitution p k) (f : Unitriangular n k⟦X⟧) :
    Unitriangular.map A.twistedMap (Unitriangular.map (reparam A.coordinate) f) =
      Unitriangular.map (iterateFrobenius _ p A.twist) f :=
  Unitriangular.ext (fun i j => A.twistedMap_reparam_coordinate (f i j))

private theorem StabilizerRelation.delta (hl : StabilizerRelation v f A)
    (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    PolynomialTranslationRatio f := by
  apply delta_of_frob (p := p) A.twist
  rw [← twistedMap_coordinate, ← mul_inv_cancel_left v (Unitriangular.map (reparam A.coordinate) f),
    map_mul]
  exact delta_mul h (fun i j => (A.mem_polynomialSubring_iff _).mp (hl i j))

private theorem exists_link (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    ∃ g, StabilizerRelation v g A := by
  obtain ⟨f, _, hf⟩ := exists_formal_factor_after_frobenius p h A.twist
  let G := Unitriangular.map (reparam (X ^ p ^ A.twist)) f
  -- Project α(v⁻¹) G to get v⁻¹ J.
  obtain ⟨π, h1, hmul, hpoly, hrange, _⟩ := A.exists_projection
  let J : Unitriangular n k⟦X⟧ :=
    { toMatrix := G.toMatrix.map π
      diag_one i := by simp [h1]
      below_diag_zero h := by simp [G.below_diag_zero h] }
  obtain ⟨g, hg⟩ := Unitriangular.exists_map (reparam A.coordinate) (g := J)
    (fun i j => hrange (f i j))
  refine ⟨g, ?_⟩
  rw [StabilizerRelation, hg]
  intro i j
  have := hpoly _ (hf i j)
  rw [← map_inv, Unitriangular.mul_apply, map_sum] at this
  rw [Unitriangular.mul_apply]
  simp only [Unitriangular.map_apply, hmul] at this
  exact this

private theorem descent (h : PolynomialTranslationRatio (Unitriangular.map A.twistedMap v)) :
    ∃ f, FormalAdditiveHom f ∧ StabilizerRelation v f A := by
  obtain ⟨g, hg⟩ := exists_link h
  obtain ⟨f, hf, hgf⟩ := exists_formal_factor p (hg.delta h)
  refine ⟨f, hf, ?_⟩
  rw [← A.trans_id]
  exact hg.trans (by simpa [StabilizerRelation, mem_polynomialSubring] using hgf)

/-! ### Action bounds -/

variable {ι σ : Type} [Fintype ι] [Finite σ]
  {U : FrameAction.{u} n ι} {w : ι → k} {x : σ → k}

theorem degree_twistedMap {d : ℕ} {z : k⟦X⟧}
    (hz : HasDegreeLE z d) (hA : A.cover.natDegree ≤ p ^ A.twist) :
    HasDegreeLE (A.twistedMap z) (d * p ^ A.twist) :=
  (hz.map _).reparam A.constantCoeff_cover (hasDegreeLE_coe.mpr hA)

private theorem deg_act (U : FrameAction.{u} n ι) {H : Unitriangular n k⟦X⟧}
    {d e : ℕ} (hle : e ≤ d) (hH : WeightedDegreeLE H e) {z : ι → k⟦X⟧}
    (hz : ∀ i, HasDegreeLE (z i) d) (i : ι) :
    HasDegreeLE (U.act H z i) (U.degree * d) := by
  let φ := Polynomial.coeToPowerSeries.ringHom (R := k)
  obtain ⟨H, hdeg, rfl⟩ := hH.lift
  choose y hy hy' using fun i => (hz i).exists_polynomial
  rw [show z = φ ∘ y from (funext hy').symm, ← U.map_act_apply]
  exact hasDegreeLE_coe.mpr (U.degree_act (hdeg.mono hle) hy i)

omit [Fintype ι] in
private theorem StabilizerRelation.act (hl : StabilizerRelation v f A)
    (hv : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∀ i, IsPolynomial (U.act f⁻¹ (C ∘ w) i) := by
  intro i
  rw [← A.reparam_coordinate_mem_polynomialSubring_iff, U.map_act_apply, map_inv]
  have hr : reparam A.coordinate ∘ C ∘ w = C ∘ w := funext fun _ => reparam_C ..
  have := U.act_mem A.polynomialSubring (Unitriangular.EntriesIn.inv hl) hv i
  rwa [mul_inv_rev, inv_inv, U.mul_act, U.act_inv_act, ← hr] at this

omit [Fintype ι] in
private theorem dvd_act {e : Unitriangular n k⟦X⟧} {X₀ : k⟦X⟧}
    (hd : ∀ i j, i < j → X₀ ∣ e i j)
    (U : FrameAction.{u} n ι) (z : ι → k⟦X⟧) (i : ι) :
    X₀ ∣ U.act e⁻¹ z i - z i := by
  let φ := Ideal.Quotient.mk (Ideal.span {X₀})
  have he : Unitriangular.map φ e = 1 := by
    apply Unitriangular.ext_lt
    intro i j hij
    rw [Unitriangular.map_apply, Unitriangular.one_apply_ne hij.ne]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd i j hij))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    U.map_act_apply, map_inv, he, inv_one, U.one_act, Function.comp_apply, sub_self]

/-! ### Decimation -/

omit [Fintype ι] in
private def HasStabilizerFactor (U : FrameAction.{u} n ι) (w : ι → k) (v : Unitriangular n k⟦X⟧)
    (A : AdditiveSubstitution p k) : Prop :=
  ∃ e : Unitriangular n k⟦X⟧, Unitriangular.map constantCoeff e = 1 ∧
    U.act e (C ∘ w) = C ∘ w ∧ StabilizerRelation v e A

variable (p n k) in
/-- The cost of cancelling the first `m` jets of a formal additive matrix
homomorphism, measured by the number of Frobenius twists, is at most `b m`. -/
def BoundsJetTwist (b : ℕ → ℕ) : Prop :=
  ∀ {v : Unitriangular n k⟦X⟧}, FormalAdditiveHom v → ∀ m : ℕ,
    ∃ (A : AdditiveSubstitution p k) (e H : Unitriangular n k⟦X⟧),
      A.twist ≤ b m ∧ A.cover.natDegree ≤ p ^ A.twist ∧ FormalAdditiveHom e ∧
      (∀ i j, i < j → X ^ (m + 1) ∣ e i j) ∧ WeightedDegreeLE H (p ^ A.twist) ∧
      Unitriangular.map A.twistedMap v =
        Unitriangular.map (iterateFrobenius _ p A.twist) e * H

private theorem decimate_formal {b : ℕ → ℕ}
    (hb : BoundsJetTwist p n k b) (hv : FormalAdditiveHom v)
    {d : ℕ} (hw : ∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) :
    ∃ (B : AdditiveSubstitution p k), HasStabilizerFactor U w v B ∧
      B.cover.natDegree ≤ p ^ b (U.degree * (d + 1)) := by
  let m := U.degree * (d + 1)
  obtain ⟨B, e, H, hBn, hB, he, hord, hH, heq⟩ := hb hv m
  refine ⟨B, ⟨e, formalAdditiveHom_constantCoeff he, ?_, ?_⟩, ?_⟩
  · -- e fixes w: after taking qth powers, action has degree ≤ m q
    -- and agrees with w (also powered) through that degree.
    suffices hz : U.act e⁻¹ (C ∘ w) = C ∘ w from by
      conv_lhs => rw [← hz]
      rw [U.act_inv_act]
    funext i
    let F := iterateFrobenius k⟦X⟧ p B.twist
    have c : F ∘ C ∘ w = B.twistedMap ∘ C ∘ w := by
      funext j; simp [F, iterateFrobenius_def]
    have h₁ : HasDegreeLE (F (U.act e⁻¹ (C ∘ w) i)) (m * p ^ B.twist) := by
      have inv : Unitriangular.map F e⁻¹ = H * Unitriangular.map B.twistedMap v⁻¹ := by
        rw [map_inv, map_inv, heq, mul_inv_rev, mul_inv_cancel_left]
      rw [U.map_act_apply, inv, c, U.mul_act, ← U.map_act,
        show m * p ^ B.twist = _ from mul_assoc U.degree (d + 1) _]
      exact deg_act U (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hH
        (fun j => degree_twistedMap ((hw j).mono (Nat.le_succ _)) hB) i
    apply iterateFrobenius_inj k⟦X⟧ p B.twist
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) B.q_pos)
      (h₁.sub ?_) ?_
    · rw [Function.comp_apply, iterateFrobenius_def, ← map_pow]
      exact HasDegreeLE.C _
    · rw [← map_sub, iterateFrobenius_def, pow_mul]
      exact pow_dvd_pow_of_dvd (dvd_act hord U (C ∘ w) i) _
  · intro i j
    rw [B.mem_polynomialSubring_iff, ← Unitriangular.map_apply, map_mul, twistedMap_coordinate, map_inv, heq,
      mul_inv_rev, inv_mul_cancel_right]
    exact Unitriangular.EntriesIn.inv (s := polynomialSubring) (fun i j => (hH i j).isPolynomial) i j
  · exact hB.trans (Nat.pow_le_pow_right (NeZero.pos p) hBn)

/-- Any jet bound gives a stabilizer factor. For a formal homomorphism it
also bounds the degree of the required cover in terms of the orbit degree. -/
theorem BoundsJetTwist.exists_stabilizer_factor {b : ℕ → ℕ}
    (hb : BoundsJetTwist p n k b) (hΔ :
    PolynomialTranslationRatio (Unitriangular.map A.twistedMap v))
    (hw : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∃ (B : AdditiveSubstitution p k) (e : Unitriangular n k⟦X⟧),
      Unitriangular.map constantCoeff e = 1 ∧
      U.act e (C ∘ w) = C ∘ w ∧
      (∀ i j, (v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e) i j ∈ (A.trans B).polynomialSubring) ∧
      ∀ d, A = AdditiveSubstitution.id p k → FormalAdditiveHom v →
        (∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) →
        B.cover.natDegree ≤ p ^ b (U.degree * (d + 1)) := by
  let S := {B | HasStabilizerFactor U w v (A.trans B)}
  have h : S.Nonempty := by
    obtain ⟨f, hf, hl⟩ := descent hΔ
    obtain ⟨d, hd⟩ := exists_hasDegreeLE (hl.act hw)
    obtain ⟨B, ⟨e, he, hs, hl'⟩, _⟩ := decimate_formal hb hf hd
    exact ⟨B, e, he, hs, hl.trans hl'⟩
  obtain ⟨B, ⟨e, he, hs, hl⟩, hm⟩ :=
    (measure (fun B : AdditiveSubstitution p k => B.cover.natDegree)).wf.has_min S h
  refine ⟨B, e, he, hs, hl, fun d hA hv hd => ?_⟩
  obtain ⟨B', hs', hb⟩ := decimate_formal hb hv hd
  refine le_trans (le_of_not_gt (hm B' ?_)) hb
  change HasStabilizerFactor ..; rwa [hA, AdditiveSubstitution.id_trans]

/-- If the translation ratio and the orbit of `w` are polynomial after substitution,
a further substitution factors the motion into a based stabilizer of `w` and a
polynomial factor. For a formal homomorphism the orbit degree bounds the degree
of the further cover. -/
theorem exists_stabilizer_factor (hx : IsPBasis p x) (hΔ :
    PolynomialTranslationRatio (Unitriangular.map A.twistedMap v))
    (hw : ∀ i, U.act v⁻¹ (C ∘ w) i ∈ A.polynomialSubring) :
    ∃ (B : AdditiveSubstitution p k) (e : Unitriangular n k⟦X⟧),
      Unitriangular.map constantCoeff e = 1 ∧
      U.act e (C ∘ w) = C ∘ w ∧
      (∀ i j, (v⁻¹ * Unitriangular.map (reparam (A.trans B).coordinate) e) i j ∈ (A.trans B).polynomialSubring) ∧
      ∀ d, A = AdditiveSubstitution.id p k → FormalAdditiveHom v →
        (∀ i, HasDegreeLE (U.act v⁻¹ (C ∘ w) i) d) →
        B.cover.natDegree ≤ degreeBound p U k d := by
  have hb : BoundsJetTwist p n k (jetCount p n k) :=
    fun hv m => exists_jet_factorization hx hv m
  simpa only [degreeBound_eq] using hb.exists_stabilizer_factor hΔ hw

end Stabilizer

/-!
## Scalar decimation

Regard a scalar series as an off-diagonal entry of a unitriangular
matrix of size two. Splitting and jet cancellation then yield the
polynomiality of series satisfying a rational or additive relation.
-/

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {R : Type*} [CommRing R] {z : k⟦X⟧}

/-! ### Additive series as upper triangular matrices -/

private theorem add_entry (x y : Unitriangular 2 R) :
    (x * y) 0 1 = x 0 1 + y 0 1 := by
  simp [Unitriangular.mul_apply, Fin.sum_univ_two, add_comm]

private theorem sub_entry (x y : Unitriangular 2 R) :
    (x⁻¹ * y) 0 1 = y 0 1 - x 0 1 := by
  rw [eq_sub_iff_add_eq', ← add_entry, mul_inv_cancel_left]

private theorem exists_matrix (hz : IsPolynomial (translate z - map C z)) :
    ∃ v : Unitriangular 2 k⟦X⟧, PolynomialTranslationRatio v ∧ v 0 1 = z := by
  let v : Unitriangular 2 k⟦X⟧ := Unitriangular.ofUpper fun _ => z
  have he : v 0 1 = z := Unitriangular.ofUpper_apply _ zero_lt_one
  refine ⟨v, ?_, he⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show i = 0 by omega, show j = 1 by omega, sub_entry,
      Unitriangular.map_apply, Unitriangular.map_apply, he]
    exact hz
  · rw [Unitriangular.diag_one]; exact .one
  · rw [Unitriangular.below_diag_zero _ h]; exact .zero

/-! ### Rational case -/

private theorem isPolynomial_of_coefficientGap {q d : ℕ} {P : k⟦X⟧} (hP : HasDegreeLE P d) (hne : P ≠ 0)
    (hlt : d < q) (hz : CoefficientGap z q d) (h : HasDegreeLE (P * z) (q - 1)) :
      IsPolynomial z := by
  let H : k⟦X⟧ := trunc q z
  have hH : HasDegreeLE H (q - d - 1) := by
    intro i hi
    unfold H
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · exact hz _ (q - i) (by omega) (by omega) (by rw [show i + (q - i)=q by omega])
    · rfl
  have he : z = H := by
    apply mul_left_cancel₀ hne
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (show q - 1 < q by omega)
      (h.sub ((hP.mul hH).mono (by omega))) ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right (X_pow_dvd_iff.mpr fun i hi => ?_) _
    simp [H, coeff_trunc, hi]
  exact he.symm ▸ hH.isPolynomial

/-- A series with polynomial translation difference is a polynomial if a Frobenius
power is rational. -/
theorem isPolynomial_of_mul_pow (hz : IsPolynomial (translate z - map C z))
    {P : k⟦X⟧} (hP : IsPolynomial P) (hne : P ≠ 0) {n : ℕ} (h : IsPolynomial (P * z ^ p ^ n)) :
    IsPolynomial z := by
  have hz' : IsPolynomial (translate (z ^ p ^ n) - map C (z ^ p ^ n)) := by
    rw [map_pow, map_pow, ← sub_pow_char_pow]
    exact hz.pow _
  obtain ⟨v, hv, he⟩ := exists_matrix hz'
  obtain ⟨d, hd⟩ := hP.exists_hasDegreeLE
  obtain ⟨d', hd'⟩ := h.exists_hasDegreeLE
  obtain ⟨t, ht, hge⟩ := ((eventually_coefficientGap p hv d).and
    (Filter.eventually_ge_atTop (max d d'))).exists
  have : t < p ^ t := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hgap := ht 0 1
  rw [he] at hgap
  exact isPolynomial_of_frobenius (isPolynomial_of_coefficientGap hd hne (by omega) hgap (hd'.mono (by omega)))

/-! ### Additive relation -/

private def additiveOperator (p : ℕ) (s : Finset ℕ) (P : ℕ → k⟦X⟧) (f : k⟦X⟧) : k⟦X⟧ :=
  ∑ j ∈ s, P j * f ^ p ^ j

variable {s : Finset ℕ} {P : ℕ → k⟦X⟧}

private theorem additiveOperator_sub (f g : k⟦X⟧) :
    additiveOperator p s P (f - g) = additiveOperator p s P f - additiveOperator p s P g := by
  simp [additiveOperator, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

omit [CharP k p] in
private theorem zero_of_additiveOperator {d n : ℕ} (hlt : d < n)
    (hP : ∀ j ∈ s, HasDegreeLE (P j) d) (hne : ∃ j ∈ s, P j ≠ 0)
    (hz : X ^ n ∣ z) (h : HasDegreeLE (additiveOperator p s P z) d) : z = 0 := by
  -- High order and low degree imply vanishing.
  have he := eq_zero_of_dvd_of_degree_lt hlt h (Finset.dvd_sum (fun j _ =>
    dvd_mul_of_dvd_right (hz.trans (dvd_pow_self z (NeZero.ne (p ^ j)))) _))
  by_contra hzn
  -- Use the lowest relevant exponent to see the same for a nonzero coefficient.
  obtain ⟨i, ⟨hi, hi'⟩, hm⟩ := wellFounded_lt.has_min {j | j ∈ s ∧ P j ≠ 0} hne
  suffices z ∣ P i from hi' (eq_zero_of_dvd_of_degree_lt hlt (hP i hi) (hz.trans this))
  apply (mul_dvd_mul_iff_right (pow_ne_zero (p ^ i) hzn)).mp
  rw [additiveOperator, ← Finset.add_sum_erase _ _ hi] at he
  rw [eq_neg_of_add_eq_zero_left he, dvd_neg, ← pow_succ']
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
  by_cases h0 : P j = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt (hm j ⟨hj, h0⟩)) hji.symm
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (pow_lt_pow_right₀
      (Fact.out : p.Prime).one_lt hlt)) _

private theorem exists_substitution_formal {b : ℕ → ℕ}
    (hb : BoundsJetTwist p 2 k b)
    {v : Unitriangular 2 k⟦X⟧} (hv : FormalAdditiveHom v)
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (additiveOperator p s P (v 0 1))) : ∃ A : AdditiveSubstitution p k,
      v 0 1 ∈ A.polynomialSubring := by
  obtain ⟨d, hd⟩ := exists_hasDegreeLE (v := fun j : s => P j) (fun j => hP j j.prop)
  obtain ⟨d', hd'⟩ := h.exists_hasDegreeLE
  let m := max d' (d + s.sup (p ^ ·))
  obtain ⟨A, e, H, _, hA, _, he, hH, heq⟩ := hb hv m
  have hH' : HasDegreeLE (H 0 1) (p ^ A.twist) := by simpa using hH 0 1
  -- The residual op has high order but low degree.
  let Q := A.twistedMap ∘ P
  have hQ (j) (hj : j ∈ s) : HasDegreeLE (Q j) (d * p ^ A.twist) :=
    degree_twistedMap (hd ⟨_, hj⟩) hA
  have hz : X ^ ((m + 1) * p ^ A.twist) ∣ A.twistedMap (v 0 1) - H 0 1 := by
    rw [pow_mul, ← Unitriangular.map_apply, heq, add_entry, add_sub_cancel_right]
    exact pow_dvd_pow_of_dvd (he 0 1 zero_lt_one) _
  have hdeg : HasDegreeLE (additiveOperator p s Q (A.twistedMap (v 0 1) - H 0 1))
      (m * p ^ A.twist) := by
    rw [additiveOperator_sub]
    refine HasDegreeLE.sub ?_ ?_
    · simpa [additiveOperator, Q] using
        degree_twistedMap (hd'.mono (le_max_left d' (d + s.sup (p ^ ·)))) hA
    · refine HasDegreeLE.sum fun j hj => ((hQ j hj).mul (hH'.pow _)).mono ?_
      rw [mul_comm (p ^ A.twist), ← add_mul]
      exact Nat.mul_le_mul_right _ ((Nat.add_le_add_left (Finset.le_sup hj) _).trans
        (le_max_right ..))
  refine ⟨A, ?_⟩
  have hzero : A.twistedMap (v 0 1) - H 0 1 = 0 := by
    refine zero_of_additiveOperator (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) A.q_pos)
      (fun j hj => (hQ j hj).mono (Nat.mul_le_mul_right _ (by omega))) ?_ hz hdeg
    obtain ⟨j, hj, hj'⟩ := hne
    exact ⟨j, hj, (map_ne_zero_iff _ A.twistedMap_injective).mpr hj'⟩
  rw [A.mem_polynomialSubring_iff, sub_eq_zero.mp hzero]
  exact hH'.isPolynomial

/-- A jet bound for matrices of size two suffices for scalar decimation. -/
theorem BoundsJetTwist.exists_substitution_of_additive_relation {b : ℕ → ℕ}
    (hb : BoundsJetTwist p 2 k b)
    (hz : IsPolynomial (translate z - map C z))
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (∑ j ∈ s, P j * z ^ p ^ j)) :
    ∃ A : AdditiveSubstitution p k, z ∈ A.polynomialSubring := by
  change IsPolynomial (additiveOperator p s P z) at h
  obtain ⟨v, hv, he⟩ := exists_matrix hz
  obtain ⟨f, hf, hvf⟩ := exists_formal_factor p hv
  have hd : IsPolynomial (f 0 1 - z) := by rw [← he, ← sub_entry]; exact hvf ..
  have hd' : IsPolynomial (additiveOperator p s P (f 0 1 - z)) :=
    polynomialSubring.sum_mem (fun j hj => (hP j hj).mul (hd.pow _))
  rw [additiveOperator_sub] at hd'
  obtain ⟨A, hA⟩ := exists_substitution_formal hb hf hP hne
    (by simpa only [sub_add_cancel] using hd'.add h)
  exact ⟨A, by simpa only [sub_sub_cancel] using A.polynomialSubring.sub_mem hA (A.mem_polynomialSubring hd)⟩

/-- Under an additive relation with polynomial coefficients, a series with
polynomial translation difference becomes polynomial after an additive substitution. -/
theorem exists_substitution_of_additive_relation {σ : Type} [Finite σ] {x : σ → k} (hx : IsPBasis p x)
    (hz : IsPolynomial (translate z - map C z))
    (hP : ∀ j ∈ s, IsPolynomial (P j)) (hne : ∃ j ∈ s, P j ≠ 0)
    (h : IsPolynomial (∑ j ∈ s, P j * z ^ p ^ j)) :
    ∃ A : AdditiveSubstitution p k, z ∈ A.polynomialSubring := by
  have hb : BoundsJetTwist p 2 k (jetCount p 2 k) :=
    fun hv m => exists_jet_factorization hx hv m
  exact hb.exists_substitution_of_additive_relation hz hP hne h

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
