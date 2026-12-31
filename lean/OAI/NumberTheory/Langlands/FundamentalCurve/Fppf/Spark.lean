module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fppf.Bonfire
public import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Fppf.Hearth
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.MvPolynomial.Funext

/-! Positive finite free quasi-sections near a quasi-finite point; specialization via
Noether normalization for an fppf map. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fppf
open Module
open scoped TensorProduct

private theorem coexist (k L M : Type) [Field k] [Field L] [Field M]
    (x : k →+* L) (y : k →+* M) :
    ∃ (N : Type) (_ : Field N) (u : L →+* N) (v : M →+* N),
      ∀ a, u (x a) = v (y a) := by
  let := x.toAlgebra
  let := y.toAlgebra
  let T := L ⊗[k] M
  obtain ⟨q, _⟩ := Ideal.exists_maximal T
  exact ⟨q.ResidueField, _, (algebraMap T _).comp (algebraMap L T),
    (algebraMap T _).comp Algebra.TensorProduct.includeRight.toRingHom,
    fun a => congrArg (algebraMap T _) ((IsScalarTower.algebraMap_apply k L T a).symm.trans
      (Algebra.TensorProduct.includeRight.commutes a).symm)⟩

variable {R P A S : Type} [CommRing P] [CommRing A] [CommRing S]
    [Algebra P A] [Algebra P S]

private theorem pair (p : Ideal P) (q : Ideal A) (w : Ideal S)
    [p.IsPrime] [q.IsPrime] [w.IsPrime]
    (e : p = q.comap (algebraMap P A)) (d : p = w.comap (algebraMap P S)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra P K)
        (x : A →ₐ[P] K) (y : S →ₐ[P] K),
      p = RingHom.ker (algebraMap P K) ∧ q = RingHom.ker x ∧ w = RingHom.ker y := by
  obtain ⟨K, f, u, v, h⟩ := coexist _ _ _
    (Ideal.ResidueField.map p q _ e) (Ideal.ResidueField.map p w _ d)
  let x := u.comp (algebraMap A _)
  let y := v.comp (algebraMap S _)
  let := (x.comp (algebraMap P A)).toAlgebra
  have t (a) : y (algebraMap P S a) = algebraMap P K a := by
    specialize h (algebraMap P p.ResidueField a)
    rw [Ideal.ResidueField.map_algebraMap, Ideal.ResidueField.map_algebraMap] at h
    exact h.symm
  have ke : q = RingHom.ker x := by
    ext
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  refine ⟨K, f, inferInstance, ⟨x, fun _ => rfl⟩, ⟨y, t⟩,
    e.trans (congrArg _ ke), ke, ?_⟩
  change w = RingHom.ker y
  ext
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]

open Polynomial in
private theorem fan [Nontrivial P] {g : A} (h : IsIntegral P g) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra P S) (_ : Log P S) (ι : Type)
      (s : Finset ι) (α : ι → S), ∀ {V : Type} [CommRing V] [Algebra P V]
      (x : A →ₐ[P] V) (y : S →ₐ[P] V),
      ∏ i ∈ s, (x g - y (α i)) = 0 := by
  classical
  obtain ⟨f, m, e⟩ := h
  obtain ⟨S, r, t, _, _, _, k⟩ := m.exists_splits_map
  obtain ⟨u, z⟩ := splits_iff_exists_multiset.mp k
  rw [(m.map _).leadingCoeff, map_one, one_mul] at z
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    ((finrank_pos_iff_of_free P S).mpr inferInstance).ne'
  rw [← Multiset.map_univ] at z
  change _ = ∏ i : u, (X - C (i : S)) at z
  refine ⟨S, r, t, ⟨n, ⟨finBasisOfFinrankEq _ _ hn⟩⟩, u, Finset.univ, (↑), ?_⟩
  intro V _ _ x y
  let := y.toRingHom.toAlgebra
  have : IsScalarTower P S V := .of_algebraMap_eq fun i => (y.commutes i).symm
  have h' : aeval (x g) (f.map (algebraMap P S)) = 0 := by
    change aeval g f = 0 at e
    rw [aeval_map_algebraMap, aeval_algHom_apply, e, map_zero]
  rw [z, map_prod] at h'
  simpa only [map_sub, aeval_X, aeval_C] using! h'

/-- Produce positive finite free quasi-sections over an open in Spec(P)
around the chosen prime. -/
private theorem flame [CommRing R] [Algebra R P] [Algebra R A] [IsScalarTower R P A]
    [Module.Flat R A] [Algebra.FinitePresentation P A]
    (m : Ideal R) (q : Ideal A) [q.IsPrime] [Algebra.QuasiFiniteAt P q]
    (e : m.map (algebraMap R P) = q.comap (algebraMap P A)) :
    ∃ x ∉ m.map (algebraMap R P), ∀ ⦃D : Type⦄ [CommRing D] (g : P →+* D),
      IsUnit (g x) → Flares (algebraMap R A) (g.comp (algebraMap R P)) := by
  let p := m.map (algebraMap R P)
  have ph : p.IsPrime := by unfold p; rw [e]; infer_instance
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun t =>
    ph.ne_top (Subsingleton.elim _ _)
  obtain ⟨g, z, h, n⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := P) q)
  obtain ⟨L, r, t, l, ι, s, α, d⟩ := fan h
  refine spread (p := p) l fun w hw v => ?_
  obtain ⟨K, f, a, x, y, k, rq, rw⟩ := pair p q w e v.symm
  rw [rw]
  exact kindle m k ⟨h, n⟩ x (show g ∉ RingHom.ker x from rq ▸ z) y s α d

end OAI.NumberTheory.Langlands.FundamentalCurve.Fppf

/-! Noether normalization step of refinement. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fppf

open MvPolynomial

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private theorem normalized {m : Ideal R} [m.IsMaximal] [Algebra.FiniteType R A]
    (ne : m.map (algebraMap R A) ≠ ⊤) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) R →ₐ[R] A),
      let h := (Ideal.Quotient.mk (m.map (algebraMap R A))).comp f.toRingHom
      h.Finite ∧ RingHom.ker h = m.map C := by
  let I := m.map (algebraMap R A)
  let : Field (R ⧸ m) := Ideal.Quotient.field _
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ne
  have := Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ m) (A ⧸ I)
  obtain ⟨n, g, j, l⟩ := exists_finite_inj_algHom_of_fg (R ⧸ m) (A ⧸ I)
  choose x k using fun i => Ideal.Quotient.mk_surjective (g (X i))
  have h : (Ideal.Quotient.mk I).comp (aeval x).toRingHom =
      g.toRingHom.comp (map (Ideal.Quotient.mk m)) := by
    ext
    · simp only [RingHom.comp_apply, map_C]
      change Ideal.Quotient.mk I (aeval x _) = g (algebraMap _ _ _)
      rw [aeval_C, AlgHom.commutes]; rfl
    · simp [k]
  refine ⟨n, aeval x, ?_⟩
  dsimp only
  rw [h]
  exact ⟨RingHom.Finite.comp l (RingHom.Finite.of_surjective _
      (map_surjective _ Ideal.Quotient.mk_surjective)),
    by rw [RingHom.ker_comp_of_injective _ j, ker_map, Ideal.mk_ker]⟩

variable [Algebra.FinitePresentation R A] [Module.Flat R A]

private theorem panel {P : Type} [CommRing P] [Algebra R P] [Algebra.FiniteType R P]
    [Algebra P A] [IsScalarTower R P A] (m : Ideal R)
    [hp : (m.map (algebraMap R P)).IsPrime]
    (h : let v := (Ideal.Quotient.mk (m.map (algebraMap R A))).comp (algebraMap P A)
         v.Finite ∧ RingHom.ker v = m.map (algebraMap R P)) :
    ∃ x ∉ m.map (algebraMap R P), ∀ ⦃D : Type⦄ [CommRing D] (g : P →+* D),
      IsUnit (g x) → Flares (algebraMap R A) (g.comp (algebraMap R P)) := by
  have := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R P A
  let p := m.map (algebraMap R P)
  let J := m.map (algebraMap R A)
  have pe : J.comap (algebraMap P A) = p := by
    unfold p; rw [← h.2]; ext
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; rfl
  obtain ⟨q, s, t, l⟩ := Ideal.exists_ideal_comap_le_prime p J pe.le
  have e : p = q.comap (algebraMap P A) :=
    le_antisymm (pe.ge.trans (Ideal.comap_mono s)) l
  have eq : (q.under P).map (algebraMap P A) = J := by
    rw [Ideal.under, ← e]; unfold p J
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have : Module.Finite P (A ⧸ (q.under P).map (algebraMap P A)) := by
    rw [eq]; exact (RingHom.finite_algebraMap (A := P) (B := A ⧸ J)).mp h.1
  have := Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt (R := P) q
  exact flame m q e

/-- For a maximal ideal in the image with infinite residue field, the map
admits quasi-sections over successive positive finite free and principal
covers of a neighborhood. -/
public theorem spark {m : Ideal R} [m.IsMaximal] [Infinite (R ⧸ m)]
    (ne : m.map (algebraMap R A) ≠ ⊤) :
    ∃ x ∉ m, ∀ ⦃D : Type⦄ [CommRing D] (g : R →+* D),
      IsUnit (g x) → Flares (algebraMap R A) g := by
  obtain ⟨n, f, h⟩ := normalized ne
  let P := MvPolynomial (Fin n) R
  let μ : P →+* _ := map (Ideal.Quotient.mk m)
  have k : RingHom.ker μ = m.map (algebraMap R P) :=
    (ker_map _).trans (by rw [Ideal.mk_ker]; rfl)
  have : (m.map (algebraMap R P)).IsPrime := k ▸ RingHom.ker_isPrime μ
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq fun _ => (f.commutes _).symm
  obtain ⟨p, s, t⟩ := panel (P := P) (A := A) m h
  have v : ∃ x : Fin n → R, eval x p ∉ m := by
    by_contra! e
    rw [← k] at s
    apply s
    rw [RingHom.mem_ker]
    refine MvPolynomial.funext fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left y
    rw [map_zero]; exact (map_eval ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (e x))
  obtain ⟨x, u⟩ := v
  refine ⟨_, u, fun D _ g r => ?_⟩
  rw [show g = (g.comp (eval x)).comp (algebraMap R P) from
    RingHom.ext fun a => congrArg g (eval_C ..).symm]
  exact t _ r

end OAI.NumberTheory.Langlands.FundamentalCurve.Fppf
