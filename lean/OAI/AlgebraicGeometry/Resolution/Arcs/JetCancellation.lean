module

public import OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
import Mathlib.Data.Nat.Choose.Lucas
import OAI.RingTheory.Frobenius.ExtendBasis

/-!
# Cancellation of finite jets

For a formal homomorphism v over a field with a finite p-basis and an
order m, `exists_jet_factorization` constructs an additive substitution that
gives a factorization `α(v) = e^(q) H` with entrywise Frobenius power q.
The factor e agrees with the identity through order m. The weighted degree
of H and the degree of the substitution polynomial are at most q.

We split at several powers of p and combine the resulting tails to
increase the order of vanishing. Counting coordinates over p-power
subfields bounds q in terms of m, the matrix size and the p-rank.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

variable {n : ℕ} {k : Type*} [Field k] {v : Unitriangular n k⟦X⟧}

/-! ### Weighted degree -/

/-- Degree bound weighted by distance from the diagonal. -/
def WeightedDegreeLE (v : Unitriangular n k⟦X⟧) (d : ℕ) : Prop :=
  ∀ i j, HasDegreeLE (v i j) ((j.val - i.val) * d)

variable {d : ℕ}

private theorem weightedDegreeLE_coe (h : Unitriangular n (Polynomial k)) :
    WeightedDegreeLE (Unitriangular.map Polynomial.coeToPowerSeries.ringHom h) d ↔ h.WeightedDegreeLE d :=
  forall_congr' fun _ => forall_congr' fun _ => hasDegreeLE_coe

theorem WeightedDegreeLE.lift (hv : WeightedDegreeLE v d) :
    ∃ h : Unitriangular n (Polynomial k),
      h.WeightedDegreeLE d ∧ Unitriangular.map Polynomial.coeToPowerSeries.ringHom h = v := by
  obtain ⟨h, rfl⟩ := Unitriangular.exists_map (Polynomial.coeToPowerSeries.ringHom (R := k))
    (g := v) (fun i j => (hv i j).isPolynomial)
  exact ⟨_, (weightedDegreeLE_coe h).mp hv, rfl⟩

theorem WeightedDegreeLE.mul {w : Unitriangular n k⟦X⟧} (hv : WeightedDegreeLE v d)
    (hw : WeightedDegreeLE w d) :
    WeightedDegreeLE (v * w) d := by
  obtain ⟨_, hv', rfl⟩ := hv.lift
  obtain ⟨_, hw', rfl⟩ := hw.lift
  rw [← map_mul, weightedDegreeLE_coe]
  exact hv'.mul hw'

theorem weightedDegreeLE_of_entry (hv : ∀ i j, HasDegreeLE (v i j) d) :
    WeightedDegreeLE v d := by
  obtain ⟨_, rfl⟩ := Unitriangular.exists_map (Polynomial.coeToPowerSeries.ringHom (R := k))
    (g := v) (fun i j => (hv i j).isPolynomial)
  rw [weightedDegreeLE_coe]
  exact Unitriangular.WeightedDegreeLE.of_entry fun i j => hasDegreeLE_coe.mp (hv i j)

/-! ### Merging factorizations

Splitting v at q = p^a gives an initial factorization at height a
with c(X) = X. We combine these factorizations to cancel the
coefficients of e through the prescribed order.

For heights a > b with data c₁, e₁, H₁ and c₂, e₂, H₂,
and a scalar r, we can take

* c(X) = c₁(X) + c₂(rX)^s, with s = p^(a-b),
* e(X) = e₂(rX) e₁(X),
* H(X) = H₁(X) H₂(rX)^(s) (entrywise s-power).

This uses the homomorphism identity for e₁ and e₂ and their commutation in
independent variables.
-/

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A factorization at height a. The series e remains a formal homomorphism and
preserves all independent-variable commutations of v. -/
private def JetFactor (p : ℕ) [Fact p.Prime] [CharP k p] (v : Unitriangular n k⟦X⟧)
    (a : ℕ) (e : Unitriangular n k⟦X⟧) : Prop :=
  FormalAdditiveHom e ∧ (∀ z, CommuteInVariables z v → CommuteInVariables z e) ∧
    ∃ (A : AdditiveSubstitution p k) (H : Unitriangular n k⟦X⟧), A.twist = a ∧
      A.cover.natDegree ≤ p ^ a ∧
      WeightedDegreeLE H (p ^ a) ∧
      Unitriangular.map A.twistedMap v = Unitriangular.map (iterateFrobenius _ p a) e * H

variable (p) in
private theorem initial (hv : FormalAdditiveHom v) (a : ℕ) : ∃ e, JetFactor p v a e := by
  have cut := formalAdditiveHom_splitsAt hv (p ^ a)
  obtain ⟨H, hH, hsplit⟩ := cut.split
  let A := {AdditiveSubstitution.id p k with twist := a}
  let φ := map (iterateFrobenius k p a)
  refine ⟨tail p v a, cut.formal_tail, fun z h => h.tail_right _,
    A, Unitriangular.map φ H, rfl, ?_, weightedDegreeLE_of_entry (fun i j =>
      (hH i j).map (iterateFrobenius k p a)), ?_⟩
  · simpa [A] using (show 1 ≤ p ^ a from NeZero.pos (p ^ a))
  · have ea : A.twistedMap = φ := by ext : 1; simp [AdditiveSubstitution.twistedMap_apply, A, φ]
    have hx : constantCoeff ((X : k⟦X⟧) ^ p ^ a) = 0 := by simp [NeZero.ne p]
    have ec : φ.comp (reparam (X ^ p ^ a)) = iterateFrobenius _ p a := by
      ext : 1
      rw [RingHom.comp_apply, map_reparam _ hx, map_pow, map_X, reparam_map_iterateFrobenius]
      rfl
    rw [ea]
    conv_lhs => rw [hsplit]
    rw [map_mul, ← Unitriangular.map_comp, ec]

private theorem deg_rescale {f : k⟦X⟧} (h : HasDegreeLE f d) (r : k) :
    HasDegreeLE (rescale r f) d :=
  fun i hi => by rw [coeff_rescale, h i hi, mul_zero]

/-- Add a lower-height substitution (transformed to match heights). -/
private theorem merge_substitution (A B : AdditiveSubstitution p k)
    (h : B.twist < A.twist) (hA : A.cover.natDegree ≤ p ^ A.twist)
    (hB : B.cover.natDegree ≤ p ^ B.twist)
    (r : k) :
    ∃ D : AdditiveSubstitution p k, D.twist = A.twist ∧ D.cover.natDegree ≤ p ^ A.twist ∧
      (D.cover : k⟦X⟧) = A.cover + rescale r (B.cover : k⟦X⟧) ^ p ^ (A.twist - B.twist) := by
  let t := A.twist - B.twist
  obtain ⟨P, hP, eP⟩ := (deg_rescale (hasDegreeLE_coe.mpr hB) r).exists_polynomial
  have ha : IsAdditivePolynomial p P := fun i hi => B.isAdditive i fun hz =>
    hi (by rw [← Polynomial.coeff_coe, eP, coeff_rescale, Polynomial.coeff_coe, hz, mul_zero])
  refine ⟨⟨A.twist, A.cover + P ^ p ^ t, A.isAdditive.add (ha.pow _), ?_⟩, rfl, ?_, ?_⟩
  · have hnd : ¬ p ^ t ∣ 1 := by
      have : 1 < p ^ t := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
      exact fun hd => this.not_ge (Nat.le_of_dvd Nat.one_pos hd)
    rw [Polynomial.coeff_add, ← Polynomial.coeff_coe (φ := P ^ p ^ t),
      Polynomial.coe_pow, coeff_char_pow_iterate, ite_eq_right hnd, add_zero]
    exact A.linear_ne_zero
  · refine (Polynomial.natDegree_add_le ..).trans (max_le hA ?_)
    rw [Polynomial.natDegree_pow]
    refine (Nat.mul_le_mul_left _ hP).trans ?_
    rw [← pow_add, show t + B.twist = A.twist by omega]
  · simp [eP, t]

private theorem merge (hv : FormalAdditiveHom v)
    {a b : ℕ} (h : b < a) {e f : Unitriangular n k⟦X⟧}
    (ha : JetFactor p v a e) (hb : JetFactor p v b f) (r : k) :
    JetFactor p v a (Unitriangular.map (rescale r) f * e) := by
  obtain ⟨he, hce, A, H, rfl, hA, hH, h₁⟩ := ha
  obtain ⟨hf, hcf, B, K, rfl, hB, hK, h₂⟩ := hb
  obtain ⟨D, hDn, hDd, hDc⟩ := merge_substitution A B h hA hB r
  let t := A.twist - B.twist
  have eQ : p ^ B.twist * p ^ t = p ^ A.twist := by rw [← pow_add, show B.twist + t =
      A.twist by omega]
  let τ := (iterateFrobenius k⟦X⟧ p t).comp (rescale r)
  have cross (z) (hz : CommuteInVariables z v) :
      CommuteInVariables z (Unitriangular.map (rescale r) f) :=
    (hcf z hz).rescale_right r
  refine ⟨formal_mul (formal_rescale hf r) he (cross e (hce v (formalAdditiveHom_commute hv)).symm),
    fun z hz => (cross z hz).mul_right (hce z hz), D, H * Unitriangular.map τ K, hDn, hDd,
    hH.mul ?_, ?_⟩
  · intro i j
    rw [← eQ, ← mul_assoc]
    exact (deg_rescale (hK i j) r).pow _
  · -- α_D(v) = α_A(v) τ(α_B(v)) by formal additivity
    have hτc (x : k) : (τ.comp B.twistedMap) (C x) = C (x ^ p ^ A.twist) := by
      simp [τ, rescale_C, iterateFrobenius_def, ← eQ, pow_mul]
    have hAx : constantCoeff (A.twistedMap X) = 0 := by rw [A.twistedMap_X, A.constantCoeff_cover]
    have hD := formal_eval hv A.twistedMap (τ.comp B.twistedMap) D.twistedMap hAx
      (fun x => by rw [A.twistedMap_C, hτc])
      (adicallySeparated_of_constantCoeff (by rw [D.twistedMap_X, D.constantCoeff_cover]))
      (fun x => by rw [D.twistedMap_C, hDn, hτc])
      (by rw [D.twistedMap_X, A.twistedMap_X, RingHom.comp_apply, B.twistedMap_X]; exact hDc)
    -- Move the second tail to the far left
    have comm := (cross v (formalAdditiveHom_commute hv)).eval A.twistedMap
      (iterateFrobenius k⟦X⟧ p A.twist) hAx (fun x => by simp [iterateFrobenius_def])
    have hτ : τ.comp (iterateFrobenius k⟦X⟧ p B.twist) =
        (iterateFrobenius k⟦X⟧ p A.twist).comp (rescale r) := by
      ext : 1
      simp [τ, iterateFrobenius_def, ← eQ, pow_mul]
    rw [hD, Unitriangular.map_comp, h₂, map_mul, ← Unitriangular.map_comp, hτ,
      Unitriangular.map_comp,
      comm.left_comm, h₁, mul_assoc, map_mul, mul_assoc]

/-! ### Pivoting

Our merge operation behaves like a row operation on the leading
nonconstant coefficients, since their degrees are p-powers.
We make this precise using a general pivoting lemma and coordinates
in bases over a p-power subfield.
-/

/-- Successive row operations cancel the coordinates in order of increasing rank. -/
private theorem pivot {I E : Type*} [Finite I]
    (rank : I → ℕ) (v : E → I → k) (P : ℕ → E → Prop)
    (initialForm : ∀ a, ∃ e, P a e)
    (step : ∀ {a b}, b < a → ∀ {e f}, P a e → P b f → ∀ r : k,
      ∃ g, P a g ∧ ∀ i, (∀ j, rank j < rank i → v e j = 0) →
        v g i = r * v f i + v e i) :
    ∃ a ≤ Nat.card I, ∃ e, P a e ∧ ∀ i, v e i = 0 := by
  -- Break ties.
  let : LinearOrder I :=
    LinearOrder.lift' (fun i => toLex (rank i, Finite.equivFin I i)) (by
      intro i j h
      exact (Finite.equivFin I).injective (congrArg Prod.snd (toLex.injective h)))
  have prior {i j} (h : rank i < rank j) : i < j := Prod.Lex.left _ _ h
  by_contra! bad
  let N := Fin (Nat.card I + 1)
  have first (a : N) (e) (h : P a e) :
      ∃ i, v e i ≠ 0 ∧ ∀ j < i, v e j = 0 := by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | v e i ≠ 0}
      (bad a (Nat.le_of_lt_succ a.isLt) e h)
    exact ⟨i, hi, fun j hj => not_ne_iff.mp (fun h' => hmin j h' hj)⟩
  -- At each height take the furthest reachable slot.
  let S (a : N) : Set I := {i | ∃ e, P a e ∧ ∀ j < i, v e j = 0}
  have nonempty (a : N) : (S a).Nonempty := by
    obtain ⟨e, he⟩ := initialForm a
    obtain ⟨i, _, hi⟩ := first a e he
    exact ⟨i, e, he, hi⟩
  choose i hi max using fun a => wellFounded_gt.has_min (S a) (nonempty a)
  have stuck (a : N) (e) (h : P a e) (he : ∀ j < i a, v e j = 0) :
      v e (i a) ≠ 0 := by
    obtain ⟨j, hj, hj'⟩ := first a e h
    rcases lt_trichotomy j (i a) with hl | rfl | hl
    · exact (hj (he j hl)).elim
    · exact hj
    · exact (max a j ⟨e, h, hj'⟩ hl).elim
  have ne {a b : N} (hlt : b < a) : i b ≠ i a := by
    intro eq
    obtain ⟨e, he, he'⟩ := hi a
    obtain ⟨f, hf, hf'⟩ := hi b
    obtain ⟨g, hg, h⟩ := step hlt he hf (-v e (i a) / v f (i a))
    have nz := stuck b f hf hf'
    rw [eq] at nz hf'
    apply stuck a g hg
    · intro j hj
      rw [h, he' j hj, hf' j hj, mul_zero, add_zero]
      exact fun _ h' => he' _ ((prior h').trans hj)
    · rw [h, div_mul_cancel₀ _ nz, neg_add_cancel]
      exact fun _ h' => he' _ (prior h')
  have inj : Function.Injective i := fun _ _ h =>
    le_antisymm (le_of_not_gt (fun h' => ne h' h.symm))
      (le_of_not_gt (fun h' => ne h' h))
  have := Nat.card_le_card_of_injective i inj
  simp [N] at this

private def VanishesThrough (v : Unitriangular n k⟦X⟧) (d : ℕ) : Prop :=
  ∀ a, 0 < a → a < d → ∀ i j, coeff a (v i j) = 0

private theorem VanishesThrough.coeff_mul {w : Unitriangular n k⟦X⟧}
    (h : VanishesThrough v d) (hd : 0 < d)
    (hv : FormalAdditiveHom v) (hw : FormalAdditiveHom w) (i j) :
    coeff d ((w * v) i j) = coeff d (w i j) + coeff d (v i j) := by
  have term (r) : coeff d (w i r * v r j) =
      coeff d (w i r) * Unitriangular.map constantCoeff v r j +
      Unitriangular.map constantCoeff w i r * coeff d (v r j) := by
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ (show (d, 0) ∈ _ from
      Finset.mem_antidiagonal.mpr (add_zero d)),
      Finset.sum_eq_single_of_mem (0, d) (by simp [hd.ne])]
    · simp [coeff_zero_eq_constantCoeff]
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hab hne
      rw [h b (by omega) (by omega), mul_zero]
  simp [Unitriangular.mul_apply, term, formalAdditiveHom_constantCoeff hv,
    formalAdditiveHom_constantCoeff hw, Unitriangular.one_apply,
    Finset.sum_add_distrib]

private theorem vanishesThrough_of_pow (hv : FormalAdditiveHom v)
    (h : ∀ r < d, ∀ i j, coeff (p ^ r) (v i j) = 0) :
    VanishesThrough v (p ^ d) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha hlt i j
    by_contra hn
    have pow : a = p ^ multiplicity p a := by
      apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat ha
      intro b hb
      rw [Finset.mem_Icc] at hb
      have e := formalAdditiveHom_iff_coeffIdentity.mp hv b (a - b) i j
      simp only [ih b (by omega) (by omega) (by omega), zero_mul, Finset.sum_const_zero,
        show b + (a - b) = a by omega] at e
      rw [← CharP.natCast_eq_natCast k p, Nat.cast_zero]
      exact (mul_eq_zero.mp e).resolve_right hn
    have : multiplicity p a < d :=
      lt_of_not_ge (fun hle => hlt.not_ge (pow.symm ▸ pow_le_pow_right₀
        (Nat.succ_le_of_lt (NeZero.pos p)) hle))
    exact hn (pow.symm ▸ h _ this i j)

/-- For each r < m, index the matrix entries of the p^r coefficient raised
to p^(m-r) and their coordinates in a basis over the p^m-power subfield. -/
private abbrev JetIndex (p n m : ℕ) (σ : Type*) :=
  Fin m × Fin n × Fin n × (σ → Fin (p ^ m))

variable {m : ℕ} {σ : Type*} [Finite σ] {x : σ → k} (hx : IsPBasis p x)

private def jetCoordinate (v : Unitriangular n k⟦X⟧) : JetIndex p n m σ → k
  | (r, i, j, e) =>
    (hx.pow m).coeff ((coeff (p ^ r.val) (v i j)) ^ p ^ (m - r.val)) e

private theorem vanishesThrough_of_jetCoordinate (hv : FormalAdditiveHom v) (hd : d ≤ m)
    (h : ∀ s : JetIndex p n m σ, s.1.val < d → jetCoordinate hx v s = 0) :
    VanishesThrough v (p ^ d) := by
  apply vanishesThrough_of_pow hv
  intro r hr i j
  suffices (coeff (p ^ r) (v i j)) ^ p ^ (m - r) = 0 from by_contra fun hn => pow_ne_zero _ hn this
  apply (hx.pow m).coeff_injective
  rw [(hx.pow m).coeff_zero]
  exact funext fun e => h (⟨r, hr.trans_le hd⟩, i, j, e) hr

private theorem jetCoordinate_mul {w : Unitriangular n k⟦X⟧} (hv : FormalAdditiveHom v)
    (hw : FormalAdditiveHom w)
    (c : k) (s : JetIndex p n m σ)
    (h : ∀ z : JetIndex p n m σ, z.1.val < s.1.val → jetCoordinate hx v z = 0) :
    jetCoordinate hx (Unitriangular.map (rescale c) w * v) s =
      c * jetCoordinate hx w s + jetCoordinate hx v s := by
  obtain ⟨r, i, j, e⟩ := s
  have hs := vanishesThrough_of_jetCoordinate hx hv r.isLt.le h
  rw [jetCoordinate, jetCoordinate, jetCoordinate,
    hs.coeff_mul (NeZero.pos _) hv (formal_rescale hw c),
    Unitriangular.map_apply, coeff_rescale, add_pow_char_pow, (hx.pow m).coeff_add, mul_pow,
    ← pow_mul, ← pow_add, Nat.add_sub_of_le r.isLt.le, (hx.pow m).coeff_pow_mul]
  rfl

include hx in
/-- After an additive substitution of bounded degree, the formal factor
agrees with the identity modulo `X^(m + 1)`. -/
theorem exists_jet_factorization (hv : FormalAdditiveHom v) (m : ℕ) :
    ∃ (A : AdditiveSubstitution p k) (e H : Unitriangular n k⟦X⟧),
      A.twist ≤ jetCount p n k m ∧ A.cover.natDegree ≤ p ^ A.twist ∧ FormalAdditiveHom e ∧
      (∀ i j, i < j → X ^ (m + 1) ∣ e i j) ∧ WeightedDegreeLE H (p ^ A.twist) ∧
      Unitriangular.map A.twistedMap v =
        Unitriangular.map (iterateFrobenius _ p A.twist) e * H := by
  obtain ⟨a, ha, e, hc, he⟩ := pivot (fun s : JetIndex p n m σ => s.1.val)
    (jetCoordinate hx) (JetFactor p v) (initial p hv)
    (fun hlt _ _ he hf c => ⟨_, merge hv hlt he hf c, jetCoordinate_mul hx he.1 hf.1 c⟩)
  obtain ⟨he', _, A, H, rfl, hd, hH, eq⟩ := hc
  refine ⟨A, e, H, ?_, hd, he', ?_, hH, eq⟩
  · simpa [JetIndex, jetCount, hx.pRank_eq, Nat.card_fun] using ha
  · intro i j hij
    rw [X_pow_dvd_iff]
    intro b hb
    rcases b.eq_zero_or_pos with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff, ← Unitriangular.map_apply,
        formalAdditiveHom_constantCoeff he',
        Unitriangular.one_apply_ne hij.ne]
    · have hm : m < p ^ m := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
      exact vanishesThrough_of_jetCoordinate hx he' le_rfl (fun s _ => he s) b hpos (by omega) i j

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
