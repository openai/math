module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Finite
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The field of descent
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

namespace Tower

open BSDSpec.P8.VII NumberField Polynomial Module

lemma prime_2297 : Nat.Prime 2297 := by norm_num

lemma irred_int : Irreducible (quintic ℤ) :=
  Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (quintic_monic _)
    (by rw [quintic_map]; exact mod_two)

lemma irred_rat : Irreducible (quintic ℚ) := by
  rw [← quintic_map (algebraMap ℤ ℚ),
    ← (quintic_monic ℤ).irreducible_iff_irreducible_map_fraction_map]
  exact irred_int

structure Model (K : Type) [Field K] [NumberField K] where
  pb : PowerBasis ℚ K
  minimal : minpoly ℚ pb.gen = quintic ℚ

lemma exists_model : ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Model K) := by
  suffices ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (pb : PowerBasis ℚ K),
      minpoly ℚ pb.gen = quintic ℚ by
    obtain ⟨K,k,a,pb,h⟩ := this
    have := pb.finite
    have nf := NumberField.of_module_finite ℚ K
    obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
    exact ⟨K,k,nf,⟨⟨pb,h⟩⟩⟩
  have : Fact (Irreducible (quintic ℚ)) := ⟨irred_rat⟩
  refine ⟨AdjoinRoot (quintic ℚ), inferInstance, _, AdjoinRoot.powerBasis irred_rat.ne_zero, ?_⟩
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root irred_rat.ne_zero,
    (quintic_monic _).leadingCoeff, inv_one, map_one, mul_one]

namespace Model

variable {K : Type} [Field K] [NumberField K] (m : Model K)
include m

lemma degree : finrank ℚ K = 5 := by
  rw [m.pb.finrank, ← m.pb.natDegree_minpoly, m.minimal, quintic_natDegree]

lemma discr_basis : Algebra.discr ℚ m.pb.basis = 2297 := by
  rw [Algebra.discr_powerBasis_eq_norm, m.minimal, ← eval_map_algebraMap,
    ← derivative_map, quintic_map, norm_deriv m.pb m.minimal, m.degree]
  norm_num

lemma root : (quintic K).eval m.pb.gen = 0 := by
  rw [← quintic_map (algebraMap ℚ K), eval_map_algebraMap, ← m.minimal, minpoly.aeval]

def theta (model : Model K) : 𝓞 K := ⟨model.pb.gen, quintic ℤ, quintic_monic _, by
  rw [← aeval_def, ← eval_map_algebraMap, quintic_map, model.root]⟩

lemma theta_root : (quintic _).eval m.theta = 0 := by
  apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  rw [← eval_map_apply, quintic_map, map_zero]
  exact m.root

lemma theta_minpoly : minpoly ℤ m.theta = quintic ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ..)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K m.theta.isIntegral, quintic_map]
  exact m.minimal

lemma maximalOrder : discr K = 2297 ∧ Algebra.adjoin ℤ {m.theta} = ⊤ := by
  classical
  let e := m.pb.basis.indexEquiv (integralBasis K)
  let v := m.pb.basis ∘ e.symm
  let w := fun i => m.theta ^ (e.symm i).val
  let A := (RingOfIntegers.basis K).toMatrix w
  have hw (i) : algebraMap (𝓞 K) K (w i) = v i := by
    simp only [w, v, Function.comp_apply, PowerBasis.basis_eq_pow, map_pow]
    rfl
  have hA : (algebraMap ℤ ℚ).mapMatrix A = (integralBasis K).toMatrix v := by
    ext i j
    rw [Basis.toMatrix_apply, ← hw, integralBasis_repr_apply]
    rfl
  have h : A.det ^ 2 * discr K = 2297 := by
    apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [map_mul, map_pow, RingHom.map_det, hA, map_ofNat]
    change _ * (discr K : ℚ) = 2297
    rw [coe_discr, ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul,
      Algebra.discr_reindex, m.discr_basis]
  have prime : Prime (2297 : ℤ) := Int.prime_iff_natAbs_prime.mpr prime_2297
  have hu : IsUnit A.det := prime.squarefree A.det (by rw [← pow_two, ← h]; exact dvd_mul_right ..)
  constructor
  · have : A.det ^ 2 = 1 := by rcases Int.isUnit_iff.mp hu with E|E <;> simp [E]
    simpa [this] using h
  · have hsp := ((RingOfIntegers.basis K).is_basis_iff_det (v := w) |>.mpr hu).2
    apply top_unique
    change (⊤ : Submodule ℤ (𝓞 K)) ≤ (Algebra.adjoin ℤ {m.theta}).toSubmodule
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (Algebra.adjoin ℤ {m.theta}).pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _

lemma exponent (p : ℕ) (hp : p.Prime) : ¬ p ∣ RingOfIntegers.exponent m.theta := by
  rw [RingOfIntegers.exponent_eq_one_iff.mpr m.maximalOrder.2, Nat.dvd_one]
  exact hp.ne_one

lemma two : Prime (2 : 𝓞 K) := by
  have e := RingOfIntegers.ZModXQuotSpanEquivQuotSpan (m.exponent 2 Nat.prime_two)
  rw [m.theta_minpoly, quintic_map, Nat.cast_ofNat] at e
  rw [← Ideal.span_singleton_prime (by norm_num), ← Ideal.Quotient.isDomain_iff_prime]
  have : (Ideal.span {quintic (ZMod 2)}).IsPrime :=
    (Ideal.span_singleton_prime mod_two.ne_zero).mpr mod_two.prime
  exact e.symm.injective.isDomain _

/-- The map from embeddings to branch points. -/
def branch (model : Model K) {L : Type} [Field L] [Algebra ℚ L] (i : K →ₐ[ℚ] L) :
    Branch L := Branch.map i.toRingHom ⟨model.pb.gen, model.root⟩

lemma branch_injective (L : Type) [Field L] [Algebra ℚ L] :
    Function.Injective (m.branch (L := L)) :=
  fun _ _ h => m.pb.algHom_ext (congrArg Branch.x h)

open InfinitePlace

lemma signature : nrRealPlaces K = 1 := by
  classical
  apply le_antisymm _ (nrRealPlaces_pos_of_odd_finrank (by rw [m.degree]; decide))
  apply Fintype.card_le_one_iff.mpr
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  have hi : StrictMono (fun x => (quintic ℝ).eval x) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [Polynomial.deriv, quintic_derivative]
    simp
    nlinarith [sq_nonneg (2*x+1), sq_nonneg (x^2)]
  have h : (embedding_of_isReal ha).toRatAlgHom = (embedding_of_isReal hb).toRatAlgHom :=
    m.branch_injective ℝ (Branch.ext (hi.injective ((Branch.root _).trans (Branch.root _).symm)))
  congr
  ext x
  rw [← norm_embedding_of_isReal ha, ← norm_embedding_of_isReal hb]
  exact congrArg norm (DFunLike.congr_fun h x)

lemma pid : IsPrincipalIdealRing (𝓞 K) := by
  have hc : nrComplexPlaces K = 2 := by
    have := card_add_two_mul_card_eq_rank K
    rw [m.signature, m.degree] at this
    omega
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I h
  by_cases ht : I.val = ⊤
  · rw [ht]
    infer_instance
  have hn : Ideal.absNorm I.val < 3 := by
    rw [hc, m.degree, m.maximalOrder.1] at h
    norm_num [Nat.factorial] at h
    have hs : Real.sqrt 2297 ≤ 48 := (Real.sqrt_le_iff).mpr (by norm_num)
    have : (Ideal.absNorm I.val : ℝ) < 3 := h.trans_lt (lt_of_le_of_lt
        (b := (4/(3.14 : ℝ))^2 * (24/625 * 48)) (by gcongr; exact Real.pi_gt_d2.le) (by norm_num))
    exact_mod_cast this
  have h2 : Ideal.absNorm I.val = 2 := by
    have := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    rw [← Ideal.absNorm_eq_one_iff] at ht
    omega
  have hp := (Ideal.span_singleton_prime m.two.ne_zero).mpr m.two
  rw [← (hp.isMaximal (by simp)).eq_of_le ht ((Ideal.span_singleton_le_iff_mem _).mpr
    (by simpa [h2] using Ideal.absNorm_mem I.val))]
  exact ⟨2,rfl⟩

lemma branch_bijective (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [IsAlgClosed L] :
    Function.Bijective (m.branch (L := L)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨m.branch_injective L, by rw [AlgHom.card, m.degree, Branch.card]⟩

end Model

/-- The Vandermonde gives a square root of the discriminant in the splitting field. -/
lemma vandermonde (L : Type) [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ z : L, z ^ 2 = 2297 ∧
      ∀ σ : L →+* L, (∀ b : Branch L, σ b.x = b.x) → σ z = z := by
  obtain ⟨K,k,n,⟨m⟩⟩ := exists_model
  let e : Fin m.pb.dim ≃ (K →ₐ[ℚ] L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, m.pb.finrank])
  refine ⟨(Algebra.embeddingsMatrixReindex ℚ L m.pb.basis e).det, ?_, fun σ h => ?_⟩
  · rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, m.discr_basis, map_ofNat]
  rw [RingHom.map_det]
  congr 1
  ext j i
  change σ ((e i) (m.pb.basis j)) = _
  have : σ.toRatAlgHom.comp (e i) = e i := m.pb.algHom_ext (h (m.branch (e i)))
  exact DFunLike.congr_fun this _

namespace Special

local instance fact : Fact (Nat.Prime 2297) := ⟨prime_2297⟩

open UniqueFactorizationMonoid

def A : Polynomial (ZMod 2297) := X + C 740
def B : Polynomial (ZMod 2297) := X + C 469
def D : Polynomial (ZMod 2297) := X^2 + 348*X + 321

lemma factor : quintic (ZMod 2297) = A * (A * (B * D)) := by
  simp only [quintic,A,B,D,map_ofNat]
  have z : (2297 : Polynomial (ZMod 2297)) = 0 := by
    simpa [map_ofNat] using congrArg C (show (2297 : ZMod 2297) = 0 from rfl)
  linear_combination -(X^4 + 836*X^3 + 300204*X^2 + 39082927*X + 35890567)*z

lemma degD : D.degree = 2 := by unfold D; compute_degree!

lemma monicD : D.Monic := by
  unfold D
  monicity!

lemma irD : Irreducible D := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have : D.natDegree = 2 := natDegree_eq_of_degree_eq_some degD
    simp [this]
  intro x hx
  simp [IsRoot,D] at hx
  have he : (x+174)^2 = 29955 := by linear_combination hx
  have hz : x+174 ≠ 0 := by
    intro h
    rw [h] at he
    exact (by decide : (0 : ZMod 2297)^2 ≠ 29955) he
  have := ZMod.pow_card_sub_one_eq_one hz
  rw [show 2297 - 1 = 2*1148 from rfl, pow_mul, he] at this
  exact (by decide +kernel : (29955 : ZMod 2297)^1148 ≠ 1) this

lemma degA : A.degree = 1 := degree_X_add_C _
lemma degB : B.degree = 1 := degree_X_add_C _

lemma factors : normalizedFactors (quintic (ZMod 2297)) =
    A ::ₘ A ::ₘ B ::ₘ {D} := by
  have ia := irreducible_of_degree_eq_one degA
  have ib := irreducible_of_degree_eq_one degB
  have ma : A.Monic := monic_X_add_C _
  have mb : B.Monic := monic_X_add_C _
  have bd := mul_ne_zero ib.ne_zero irD.ne_zero
  rw [factor, normalizedFactors_mul ia.ne_zero (mul_ne_zero ia.ne_zero bd),
    normalizedFactors_mul ia.ne_zero bd, normalizedFactors_mul ib.ne_zero irD.ne_zero,
    normalizedFactors_irreducible ia, normalizedFactors_irreducible ib,
    normalizedFactors_irreducible irD, ma.normalize_eq_self, mb.normalize_eq_self,
    monicD.normalize_eq_self]
  simp only [Multiset.singleton_add]

lemma reducible : ¬ Irreducible (quintic (ZMod 2297)) := by
  intro h
  have := normalizedFactors_irreducible h
  rw [factors] at this
  simpa using congrArg Multiset.card this

lemma exponent_factor (Q : Polynomial (ZMod 2297))
    (hq : Q ∈ normalizedFactors (quintic (ZMod 2297))) :
    multiplicity Q (quintic (ZMod 2297)) = (if Q = A then 2 else 1) := by
  obtain ⟨iq,mq,-⟩ := (Polynomial.mem_normalizedFactors_iff (quintic_monic _).ne_zero).mp hq
  rw [multiplicity_eq_count_normalizedFactors iq (quintic_monic _).ne_zero, mq.normalize_eq_self,
    factors]
  have ab : A ≠ B := by
    simp [A,B]
    decide
  have ad : A ≠ D := fun h => by simpa [degA,degD] using congrArg degree h
  have bd : B ≠ D := fun h => by simpa [degB,degD] using congrArg degree h
  simp [factors] at hq
  rcases hq with rfl|rfl|rfl <;>
    simp [ab,ad,bd,Ne.symm ab,Ne.symm ad,Ne.symm bd]

open RingOfIntegers NumberField.Ideal

lemma ramified {K : Type} [Field K] [NumberField K] (m : Model K) :
    ∃ P : (Ideal.span {((2297 : ℕ) : ℤ)}).primesOver (𝓞 K),
      P.val.ramificationIdx ℤ = 2 ∧ P.val.inertiaDeg ℤ = 1 ∧
        ∀ Q, Q ≠ P → Q.val.ramificationIdx ℤ = 1 := by
  have hp := m.exponent 2297 prime_2297
  let e := (primesOverSpanEquivMonicFactorsMod hp).symm
  have mem (q) : q ∈ monicFactorsMod m.theta 2297 ↔
      q ∈ normalizedFactors (quintic (ZMod 2297)) := by
    rw [monicFactorsMod, Multiset.mem_toFinset, m.theta_minpoly, quintic_map]
  have hA := (mem A).mpr (by simp [factors])
  have ram (q) (hq) : (e ⟨q,hq⟩).val.ramificationIdx ℤ = (if q=A then 2 else 1) := by
    rw [ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply', m.theta_minpoly, quintic_map]
    exact exponent_factor q ((mem q).mp hq)
  refine ⟨e ⟨A,hA⟩, (ram _ _).trans (_root_.ite_eq_left rfl), ?_, fun Q hne => ?_⟩
  · rw [inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply']
    exact natDegree_eq_of_degree_eq_some degA
  obtain ⟨⟨q,hq⟩,rfl⟩ := e.surjective Q
  exact (ram q hq).trans (_root_.ite_eq_right (by rintro rfl; contradiction))

end Special
end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
