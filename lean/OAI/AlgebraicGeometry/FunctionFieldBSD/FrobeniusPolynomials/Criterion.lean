module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.DetSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Recover
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Determinant criterion for crystalline comparison

Any matrix realization of the endomorphism ring recovers the right
trace of Verschiebung divided by q, provided

1. its rank is 2 dim;
2. the determinant for an isogeny is divisible by the degree;
3. Verschiebung characteristic polynomial is σ-invariant.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial

noncomputable section


open scoped TensorProduct

variable {A R : Type*} [Ring A] [CommRing R]

private lemma det_aux {V L : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V]
    (ρ : A →+* Module.End R V) [Field L] [IsAlgClosed L] [Algebra R L]
    (inj : Function.Injective (algebraMap R L))
    (x : A) (f : ℤ[X]) :
    LinearMap.det (ρ (aeval x f)) = (ρ x).charpoly.resultant (test R f) := by
  let bc : Module.End R V →+* Module.End L (L ⊗[R] V) := {
    (LinearMap.baseChangeHom R L V V).toAddMonoidHom with
    map_one' := LinearMap.baseChange_one _ _
    map_mul' := fun _ _ => LinearMap.baseChange_mul _ _
  }
  have e : (ρ (aeval x f)).baseChange L = aeval ((ρ x).baseChange L) (test L f) :=
    map_aeval_eq_aeval_map (ψ := bc.comp ρ) (Subsingleton.elim _ _) f x
  apply inj
  rw [← LinearMap.det_baseChange,e,map_res _ inj,map_test,← LinearMap.charpoly_baseChange]
  rw [Spectral.det_aeval,resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (LinearMap.charpoly_monic _).leadingCoeff,one_pow,one_mul]

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma det_matrix [IsDomain R] (ρ : A →+* Matrix I I R) (x : A) (f : ℤ[X]) :
    (ρ (aeval x f)).det = (ρ x).charpoly.resultant (test R f) := by
  let L := AlgebraicClosure (FractionRing R)
  let := ((algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))).toAlgebra
  rw [← LinearMap.det_toLin', ← Matrix.charpoly_toLin']
  exact det_aux (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.comp ρ) (L := L)
    ((algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective _ _)) x f

private def scale {S : Type*} [Field S] (q : S) (b : S[X]) : S[X] :=
  C (q ^ b.natDegree) * b.comp (C q⁻¹ * X)

private lemma scalar {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (x : Module.End K V) (q : K) (h : q ≠ 0) :
    scale q x.charpoly = (q • x).charpoly := by
  apply Polynomial.funext
  intro t
  rw [scale,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,
    LinearMap.eval_charpoly,LinearMap.eval_charpoly,LinearMap.charpoly_natDegree,
    ← LinearMap.det_smul,smul_sub,map_mul,← Algebra.smul_def,smul_inv_smul₀ h]

variable [IsDomain R] [CharZero R] {S : Type*} [Field S] [CharZero S]
  {p : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}
  [Available] [Determinant] [AGp.IsogenyTheory]

/-- `v` is to realize the Verschiebung on geometric points. -/
public theorem criterion
    (i : ℤ_[p] →+* R) (hi : Function.Injective i)
    (s : R →+* R) (hs : Function.Injective s)
    (fix : ∀ x, s x = x → ∃ y, i y = x)
    (j : R →+* S) (hj : Function.Injective j)
    (a : G.AbVar)
    (rank : Fintype.card I = 2*G.dim)
    (ρ : G.End →+* Matrix I I R)
    (div : ∀ f, AGp.Isogeny f → (f.degree : R) ∣ (ρ f).det)
    (v : G.End) (hv : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω]
      (u : k →+* Ω) (τ : Ω →+* Ω) (ht : ∀ x, (τ x)^Nat.card k = x) (x : G.pt (Sp.pt u)),
      v.pt _ x = Nat.card k • G.map τ (fixes_geo u τ ht) x)
    (sta : (ρ v).charpoly.map s = (ρ v).charpoly) :
    (Nat.card k : S) * (tr G : S) = j (ρ v).trace := by
  obtain ⟨ℓ,_,hl⟩ := exists_ell k
  let q := Nat.card k
  let b := scale (q : ℚ) (poly G)
  let u := algebraMap k (AlgebraicClosure k)
  obtain ⟨τ,ht⟩ := exists_geo u
  let g := G.map τ (fixes_geo u τ ht)
  let r := result a.toGood
  have := r.finiteV u ℓ hl
  let pt : G.End →+* AddMonoid.End (G.pt (Sp.pt u)) :=
    ⟨⟨⟨fun f => f.pt _,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
  let M := (Tate.mapEnd ℓ).comp pt
  have mv : M v = (q : ℚ_[ℓ]) • Tate.map ℓ g := by
    change Tate.map ℓ (v.pt _) = _
    rw [show v.pt _ = q • g from AddMonoidHom.ext (hv u τ ht),map_nsmul,Nat.cast_smul_eq_nsmul]
  let l := algebraMap ℚ ℚ_[ℓ]
  have cp : b.map l = (M v).charpoly := by
    have z : (q : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast Nat.card_pos (α := k) |>.ne'
    rw [mv, ← scalar _ _ z, ← r.geo u ℓ hl τ ht]
    simp [b,l,scale,Polynomial.map_comp]
  have mb : b.Monic := monic_map_iff.mp (cp.symm ▸ (M v).charpoly_monic)
  have geom := Determinant.geometry hl a u a.toGood.rdim_eq
  have deg : (ρ v).charpoly.natDegree = b.natDegree := by
    rw [← natDegree_map (f := l) (p := b),cp,LinearMap.charpoly_natDegree,(geom v).1,
      Matrix.charpoly_natDegree_eq_dim,rank]
  have cp' : (ρ v).charpoly.map j = b.map (algebraMap ℚ S) := by
    refine frobenius_recovery i hi s hs fix (ρ v).charpoly_monic sta mb deg ?_ j hj
    intro f ne
    let w := aeval v f
    have det : l (b.resultant (test ℚ f)) = LinearMap.det (M w) := by
      rw [map_res l l.injective,cp,map_test]
      exact (det_aux M (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).injective v f).symm
    have sur := (geom w).2.1 (det ▸ (map_ne_zero_iff l l.injective).mpr ne)
    have iso := AGp.IsogenyTheory.of_surjective a a w sur le_rfl
    have := iso.finite
    have := iso.flat
    refine ⟨w.degree,l.injective ?_,?_⟩
    · rw [det,map_natCast]
      exact (geom w).2.2 (AGp.IsogenyTheory.finrank a iso)
    · rw [← det_matrix]
      exact div _ iso
  have tb : -b.nextCoeff = q * tr G := by
    apply l.injective
    rw [map_neg, ← nextCoeff_map_eq,cp,← Spectral.trace_eq,mv,map_smul,smul_eq_mul,
      ← r.trace u ℓ hl τ ht,map_mul,map_natCast]
    rfl
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,map_neg,← nextCoeff_map hj,
    cp',nextCoeff_map_eq,← map_neg,tb,map_mul,map_natCast]
  rfl

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
