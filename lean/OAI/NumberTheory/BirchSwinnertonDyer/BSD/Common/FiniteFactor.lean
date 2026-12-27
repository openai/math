module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVWeil

/-!
# Finite-field data

Rational characteristic polynomial of geometric Frobenius, weight,
normalized count and mixed traces. Also records an exponent d measuring
the determinant, used later to detect absence of a unipotent block.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial

namespace BSD.Common

variable {k : Type} [Field k] [Finite k]

section

variable (k)

/-- Arithmetic Frobenius element in the absolute Galois group. -/
def ffArith : GalAbs k :=
  letI := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

lemma ffArith_apply (x) : ffArith k x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

omit [Finite k] in
lemma exists_aux_prime : ∃ p : Nat.Primes, NeZero (p.val : k) := by
  by_cases h : (2 : k) = 0
  · refine ⟨⟨3,by decide⟩,⟨?_⟩⟩
    change ((3:ℕ):k) ≠ 0
    rw [show ((3:ℕ):k) = 2 + 1 by norm_num,h,zero_add]
    exact one_ne_zero
  · exact ⟨⟨2,by decide⟩,⟨show ((2:ℕ):k) ≠ 0 from by simpa⟩⟩

end

namespace GS

variable (G : GS k)

lemma ffArith_smul (x : G.pts (AlgebraicClosure k)) :
    ffArith k • x = G.frob.onPts _ x :=
  G.map_congr (RingHom.ext fun y => (ffArith_apply k y).trans (qfrob_apply _ _).symm) _

lemma ffArith_ρT (p : Nat.Primes) :
    G.ρT p (ffArith k) = G.frob.onTp p := by
  ext x n
  exact G.ffArith_smul _

lemma ffArith_ρV (p : Nat.Primes) :
    G.ρV p (ffArith k) = G.frob.onVp p := by
  rw [ρV, Representation.baseChange_apply, ffArith_ρT]; rfl

def ffGeo (p : Nat.Primes) : Module.End ℚ_[p] (G.Vp p) :=
  G.ρV p (ffArith k)⁻¹

lemma ffGeo_mul_arith (p : Nat.Primes) :
    G.ffGeo p * onVpEnd p G.arith = 1 := by
  change _ * G.frob.onVp p = _
  rw [ffGeo, ← ffArith_ρV, ← map_mul,inv_mul_cancel,map_one]

variable [G.IsSmooth] [G.FiniteType]

structure FiniteFactor (P : ℚ[X]) (d : ℕ) : Prop where
  charpoly (p : Nat.Primes) [NeZero (p.val : k)] :
    (G.ffGeo p).charpoly = P.map (algebraMap ℚ ℚ_[p])
  weight {z : ℂ} (h : aeval z P = 0) :
    (‖z‖ = (Real.sqrt (Nat.card k))⁻¹ ∨ ‖z‖ = (Nat.card k : ℝ)⁻¹) ∧
    IsIntegral ℤ ((Nat.card k : ℂ)*z)
  count : P.eval 1 = Nat.card (G.pts k) / (Nat.card k : ℚ)^G.dim
  det (p : Nat.Primes) [NeZero (p.val : k)] :
    LinearMap.det (G.frob.onVp p) ^ 2 = ((Nat.card k : ℚ_[p]) ^ d) ^ 2
  mixed (x : End G) (n : ℕ) :
    ∃ q : ℚ, ∀ (p : Nat.Primes) [NeZero (p.val : k)],
      LinearMap.trace ℚ_[p] (G.Vp p) (onVpEnd p x * G.ffGeo p ^ n)
        = algebraMap ℚ ℚ_[p] q

variable {G}

lemma FiniteFactor.finrank {P : ℚ[X]} {d : ℕ} (h : G.FiniteFactor P d)
    (p : Nat.Primes) [NeZero (p.val : k)] :
    Module.finrank ℚ_[p] (G.Vp p) = P.natDegree := by
  rw [← (G.ffGeo p).charpoly_natDegree, h.charpoly,
    natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective]

lemma FiniteFactor.monic {P : ℚ[X]} {d : ℕ} (h : G.FiniteFactor P d) :
    P.Monic := by
  obtain ⟨p,_⟩ := exists_aux_prime k
  apply (algebraMap ℚ ℚ_[p]).injective
  rw [map_one, ← leadingCoeff_map_of_injective (algebraMap ℚ ℚ_[p]).injective, ← h.charpoly]
  exact LinearMap.charpoly_monic _

namespace AVWeil

variable {A : GS k} [A.IsAV] (d : AVWeil A)


lemma weight_poly {z : ℂ} (hz : aeval z (d.mixedPoly 1 1) = 0) :
    ‖z‖ = (Real.sqrt (Nat.card k))⁻¹ ∧ IsIntegral ℤ ((Nat.card k : ℂ)*z) := by
  obtain ⟨p,_⟩ := exists_aux_prime k
  exact d.weight (d.isRealization_Vp p) (A.ffGeo_mul_arith p) hz

lemma finiteFactor : A.FiniteFactor (d.mixedPoly 1 1) A.dim where
  charpoly p _ := d.charpoly (d.isRealization_Vp p) (A.ffGeo_mul_arith p)
  weight h := (d.weight_poly h).imp_left Or.inl
  count := by
    obtain ⟨p,_⟩ := exists_aux_prime k
    exact d.eval_one (d.isRealization_Vp p) (A.ffGeo_mul_arith p)
  det p _ := by
    change LinearMap.det (onVpEnd p A.arith) ^ 2 = _
    rw [(d.isRealization_Vp p).det d.toAVDegree, d.deg_arith,map_pow,map_natCast]
  mixed x n := ⟨_,fun p _ => d.trace_mixed (d.isRealization_Vp p) (A.ffGeo_mul_arith p) x n⟩

end AVWeil

lemma finiteFactor_killed {m : ℕ} (hm : m ≠ 0) (hk : m • 𝟙 G = 0)
    (hc : Nat.card (G.pts k) = Nat.card k ^ G.dim) :
    G.FiniteFactor 1 0 := by
  have sub (p : Nat.Primes) : Subsingleton (G.Vp p) := by
    have zero := congrArg (fun x => x.onVp p) hk
    rw [onVp_nsmul,onVp_id,onVp_zero, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at zero
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    have e : (m : ℚ_[p]) • x = 0 := DFunLike.congr_fun zero x
    exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hm)
  exact {
    charpoly := fun p _ => by
      rw [Polynomial.map_one, ← (G.ffGeo p).charpoly_monic.natDegree_eq_zero,
        LinearMap.charpoly_natDegree]
      exact Module.finrank_zero_of_subsingleton
    weight := fun h => by simp at h
    count := by rw [eval_one,hc,Nat.cast_pow,div_self
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
    det := fun p _ => by rw [LinearMap.det_eq_one_of_subsingleton,pow_zero]
    mixed := fun x n => ⟨0,fun p _ => by
      rw [Subsingleton.elim (onVpEnd p x) 0,zero_mul,map_zero,map_zero]⟩
  }

end GS
end BSD.Common

/-!
## Multiplicativity under short exact sequences

Abstract linear algebra used when combining finite factors (and in other
parts of the argument).
-/

namespace BSD.Common

open Module LinearMap Function

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [Module.Finite K U]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- The three factorization formulas for a block triangular endomorphism. -/
structure ExactFactor (r : Module.End K U) (s : Module.End K V)
    (t : Module.End K W) : Prop where
  poly : s.charpoly = r.charpoly * t.charpoly
  det_eq : LinearMap.det s = LinearMap.det r * LinearMap.det t
  trace_eq : trace K V s = trace K U r + trace K W t

lemma exactFactor {r : Module.End K U} {s : Module.End K V} {t : Module.End K W}
    {f : U →ₗ[K] V} {g : V →ₗ[K] W}
    (inj : Injective f) (ex : Function.Exact f g) (surj : Surjective g)
    (left : ∀ x, f (r x) = s (f x)) (right : ∀ y, g (s y) = t (g y)) :
    ExactFactor r s t := by
  obtain ⟨l,hl⟩ := Module.projective_lifting_property g LinearMap.id surj
  obtain ⟨e, ef, eg⟩ := ex.splitSurjectiveEquiv inj ⟨l,hl⟩
  let a := finBasis K U
  let b := finBasis K W
  let c := (a.prod b).map e.symm
  have L (x : U) : e (s (e.symm (x,0))) = (r x,0) := by
    rw [← e.eq_symm_apply]
    exact (ef ▸ left x).symm
  have R (z : W) : (e (s (e.symm (0,z)))).2 = t z := by
    simpa [eg] using right (e.symm (0,z))
  have E : toMatrix c c s = Matrix.fromBlocks (toMatrix a a r)
      ((toMatrix c c s).submatrix Sum.inl Sum.inr) 0 (toMatrix b b t) := by
    ext (i|i) (j|j)
    all_goals simp [toMatrix_apply, c, Basis.prod_apply, L,R]
  constructor
  · rw [← s.charpoly_toMatrix c, E, Matrix.charpoly_fromBlocks_zero₂₁,
      charpoly_toMatrix,charpoly_toMatrix]
  · rw [← det_toMatrix c, E, Matrix.det_fromBlocks_zero₂₁,
      det_toMatrix,det_toMatrix]
  · rw [trace_eq_matrix_trace _ c, trace_eq_matrix_trace _ a, trace_eq_matrix_trace _ b,E]
    simp [Matrix.trace,Fintype.sum_sum_type]

end BSD.Common

namespace BSD.Common.GS

variable {k : Type} [Field k] [Finite k]
    {G H I : GS k}
    [G.IsSmooth] [G.FiniteType] [H.IsSmooth] [H.FiniteType] [I.IsSmooth] [I.FiniteType]

omit [G.IsSmooth] [G.FiniteType] [H.IsSmooth] [H.FiniteType] in
lemma mixed_comm {x : End G} {y : End H} (f : G ⟶ H) (h : x ≫ f = f ≫ y)
    (p : Nat.Primes) (n : ℕ) (v : G.Vp p) :
    f.onVp p ((onVpEnd p x * G.ffGeo p ^ n) v) =
      (onVpEnd p y * H.ffGeo p ^ n) (f.onVp p v) := by
  rw [Module.End.mul_apply, Module.End.mul_apply, onVpEnd_apply, onVpEnd_apply,
    ← LinearMap.comp_apply, ← onVp_comp, h, onVp_comp,LinearMap.comp_apply]
  simp only [ffGeo, ← map_pow, onVp_intertwines]

lemma FiniteFactor.mul {P Q : ℚ[X]} {a b : ℕ}
    (hP : G.FiniteFactor P a) (hQ : I.FiniteFactor Q b)
    (f : G ⟶ H) (g : H ⟶ I)
    (dim : H.dim = G.dim + I.dim)
    (card : Nat.card (H.pts k) = Nat.card (G.pts k) * Nat.card (I.pts k))
    (lift : ∀ y : End H, ∃ (x : End G) (z : End I), x ≫ f = f ≫ y ∧ y ≫ g = g ≫ z)
    (exactVp : ∀ (p : Nat.Primes) [NeZero (p.val : k)],
      Function.Injective (f.onVp p) ∧ Function.Exact (f.onVp p) (g.onVp p) ∧
      Function.Surjective (g.onVp p)) :
    H.FiniteFactor (P*Q) (a+b) where
  charpoly p _ := by
    obtain ⟨u,v,w⟩ := exactVp p
    rw [Polynomial.map_mul, ← hP.charpoly, ← hQ.charpoly]
    exact (exactFactor u v w (onVp_intertwines p f _) (onVp_intertwines p g _)).poly
  weight h := by
    rw [map_mul, mul_eq_zero] at h
    exact h.elim hP.weight hQ.weight
  count := by rw [eval_mul, hP.count, hQ.count, card, dim, pow_add, Nat.cast_mul, div_mul_div_comm]
  det p _ := by
    obtain ⟨u,v,w⟩ := exactVp p
    have d := (exactFactor u v w (onVp_intertwines p f (ffArith k)) (onVp_intertwines p g _)).det_eq
    simp only [ffArith_ρV] at d
    rw [d,mul_pow,hP.det,hQ.det,pow_add,mul_pow]
  mixed y n := by
    obtain ⟨x,z,hx,hz⟩ := lift y
    obtain ⟨r,hr⟩ := hP.mixed x n
    obtain ⟨s,hs⟩ := hQ.mixed z n
    refine ⟨r+s,fun p _ => ?_⟩
    obtain ⟨u,v,w⟩ := exactVp p
    rw [(exactFactor u v w (mixed_comm f hx p n) (mixed_comm g hz p n)).trace_eq,
      hr,hs,map_add]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
