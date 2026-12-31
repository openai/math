module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Axis
import OAI.AlgebraicGeometry.Langlands.Betti.An.Topology
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.Dimension

/-!
# Generic bounds on fibers by elimination
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open Polynomial

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
variable (z : Fin n → A)

def plug (a : A) : Polynomial (Box n) →ₐ[ℂ] A :=
  Polynomial.aevalTower (MvPolynomial.aeval z) a

variable [Algebra.FiniteType ℂ A] [IsDomain A]

lemma dep (d : AG.PureDim (ofAlg A).left n) (a : A) :
    ∃ f, f ≠ 0 ∧ plug z a f = 0 := by
  have fe : Algebra.FiniteExpansion ℂ A := Algebra.FiniteType.finiteExpansion ℂ A
  have : QuasiSober (ofAlg A).left.Pt := (toSpec A).isOpenEmbedding.quasiSober
  have dim : ringKrullDim A ≤ (n : WithBot ℕ∞) :=
    (dim_spec (A := CommAlgCat.of ℤ A)).symm.trans_le d.dim_le
  rw [fe.ringKrullDim_eq_trdeg, ← WithBot.coe_natCast, WithBot.coe_le_coe] at dim
  by_contra! h
  let e := MvPolynomial.optionEquivLeft ℂ (Fin n)
  let φ := (plug z a).comp e.toAlgHom
  have i : AlgebraicIndependent ℂ (φ ∘ MvPolynomial.X) := by
    have eq : MvPolynomial.aeval (φ ∘ MvPolynomial.X) = φ := by ext; simp
    rw [AlgebraicIndependent, eq]
    exact ((injective_iff_map_eq_zero (plug z a)).mpr
      (fun f hf ↦ by_contra fun hn ↦ h f hn hf)).comp e.injective
  have bad := (Cardinal.toENat.monotone' i.cardinalMk_le_trdeg).trans dim
  refine not_le_of_gt (Nat.cast_lt (α := ℕ∞) |>.mpr (Nat.lt_succ_self n)) ?_
  simpa [Cardinal.mk_fintype] using bad

omit [Algebra.FiniteType ℂ A] [IsDomain A] in
lemma specialize (x : An (ofAlg A)) (a : A) (f : Polynomial (Box n)) :
    f.eval₂ (MvPolynomial.eval (vector z x)) (x.value a) =
    x.value (plug z a f) := by
  have e : MvPolynomial.eval (vector z x) =
      x.value.toRingHom.comp (MvPolynomial.aeval z).toRingHom := by
    ext <;> simp [vector]
  rw [e]
  exact (hom_eval₂ ..).symm

/-- Those with a given nonzero function vanishing project to a polynomial zero set. -/
public lemma bad_values (d : AG.PureDim (ofAlg A).left n) (a : A) (ha : a ≠ 0) :
    ∃ p : Box n, p ≠ 0 ∧
      ∀ x, x.value a = 0 → MvPolynomial.eval (vector z x) p = 0 := by
  obtain ⟨f, hf, r⟩ := dep z d a
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  rw [map_zero, sub_zero] at e hq
  have px : plug z a Polynomial.X = a := eval₂_X ..
  rw [e, map_mul, map_pow, px] at r
  have q0 := (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ ha)
  refine ⟨q.coeff 0, mt X_dvd_iff.mpr hq, fun x hx ↦ ?_⟩
  have := specialize z x a q
  rwa [q0, map_zero, hx, eval₂_at_zero] at this

lemma values_finite (d : AG.PureDim (ofAlg A).left n) (a : A) :
    ∃ (p : Box n) (m : ℕ), p ≠ 0 ∧
      ∀ v, MvPolynomial.eval v p ≠ 0 → ∃ s : Finset ℂ, s.card ≤ m ∧
        ∀ x, vector z x = v → x.value a ∈ s := by
  classical
  obtain ⟨f, hf, r⟩ := dep z d a
  refine ⟨f.leadingCoeff, f.natDegree, leadingCoeff_ne_zero.mpr hf, fun v h ↦ ?_⟩
  let g := f.map (MvPolynomial.eval v)
  have nz : g ≠ 0 := by
    intro e
    apply h
    change MvPolynomial.eval v (f.coeff f.natDegree) = 0
    unfold g at e
    rw [← coeff_map, e, coeff_zero]
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le), ?_⟩
  rintro x rfl
  rw [Multiset.mem_toFinset, mem_roots nz]
  change (f.map (MvPolynomial.eval _)).eval _ = 0
  rw [← eval₂_eq_eval_map, specialize, r, map_zero]

public lemma generic_bound (d : AG.PureDim (ofAlg A).left n) :
    ∃ (p : Box n) (m : ℕ), p ≠ 0 ∧
      ∀ v, MvPolynomial.eval v p ≠ 0 → {x | vector z x = v}.encard ≤ m := by
  classical
  obtain ⟨I, _, a, h⟩ := generators (A := A)
  let := Fintype.ofFinite I
  choose p m hp hm using fun i ↦ values_finite z d (a i)
  refine ⟨∏ i, p i, ∏ i, m i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hp i), fun v nz ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at nz
  choose t c ht using fun i ↦ hm i v (nz i (Finset.mem_univ _))
  refine (Set.encard_le_encard_of_injOn (t := (Fintype.piFinset t : Set (I → ℂ)))
    ?_ (closed_vector h).injective.injOn).trans ?_
  · exact fun x e ↦ Fintype.mem_piFinset.mpr fun i ↦ ht i x e
  · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Nat.cast_le]
    exact Finset.prod_le_prod (fun i _ ↦ c i)

end OAI.AlgebraicGeometry.Langlands.Betti.An
