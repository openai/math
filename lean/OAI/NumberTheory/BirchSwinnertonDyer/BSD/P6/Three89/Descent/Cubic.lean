module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Roots

/-!
# The common cubic for 389 and twists
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent

open Module NumberField Polynomial

private def f : ℤ[X] := C 1 * X^3 + C 2 * X^2 + C (-8) * X + C 2

private lemma monic_f : f.Monic := leadingCoeff_cubic one_ne_zero
private lemma deg_f : f.natDegree = 3 := natDegree_cubic one_ne_zero

private lemma irred_f : Irreducible f := by
  let p : Ideal ℤ := Ideal.span {2}
  have hp : p.IsPrime := Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0) |>.mpr (by norm_num; decide)
  refine IsEisensteinAt.irreducible ?_ hp monic_f.isPrimitive (by rw [deg_f]; decide)
  refine monic_f.isEisensteinAt_of_mem_of_notMem hp.ne_top ?_ ?_
  · intro n hn
    rw [deg_f] at hn
    interval_cases n <;> norm_num [p,f,Ideal.mem_span_singleton,coeff_C_mul,coeff_X_pow,coeff_X]
  · norm_num [p,f,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

private def g : ℚ[X] := f.map (algebraMap ℤ ℚ)

private instance : Fact (Irreducible g) :=
  ⟨monic_f.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp irred_f⟩
private lemma monic_g : g.Monic := monic_f.map _
private lemma deg_g : g.natDegree = 3 := (monic_f.natDegree_map _).trans deg_f

private structure Seed where
  k : Type
  [field : Field k]
  [cz : CharZero k]
  t : k
  rel : t^3 + 2*t^2 - 8*t + 2 = 0
  b : Basis (Fin 3) ℚ k
  pow : ∀ i, b i = t ^ i.val
  lift : ∀ {F : Type} [Field F] [CharZero F] (x : F), x^3 + 2*x^2 - 8*x + 2 = 0 → ∃ s : k →+* F, s t = x

private lemma eval_g {R : Type} [CommRing R] (i : ℚ →+* R) (x : R) :
    g.eval₂ i x = x^3 + 2*x^2 - 8*x + 2 := by
  simp [g,f,sub_eq_add_neg,eval₂_mul,eval₂_neg]

private opaque seed : Seed := by
  let pb := AdjoinRoot.powerBasis monic_g.ne_zero
  refine { k := AdjoinRoot g, t := AdjoinRoot.root g,
           rel := ?_, b := pb.basis.reindex (finCongr deg_g),
           pow := ?_, lift := ?_ }
  · exact (eval_g (AdjoinRoot.of g) _).symm.trans (AdjoinRoot.eval₂_root g)
  · intro i
    rw [Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  · intro F _ _ x hx
    exact ⟨AdjoinRoot.lift (algebraMap ℚ F) x (by simpa [g,f,sub_eq_add_neg] using hx),
      AdjoinRoot.lift_root ..⟩

public section

/-- The common cubic field. -/
def K : Type := seed.k

@[no_expose] instance : Field K := seed.field
instance : CharZero K := seed.cz

def θ : K := seed.t

def basis : Basis (Fin 3) ℚ K := seed.b

instance : NumberField K where
  to_finiteDimensional := Module.Finite.of_basis basis

lemma rel : θ^3 + 2*θ^2 - 8*θ + 2 = 0 := seed.rel

lemma lift {F : Type} [Field F] [CharZero F] (x : F) (h : x^3 + 2*x^2 - 8*x + 2 = 0) :
    ∃ s : K →+* F, s θ = x := seed.lift x h

lemma finrank : Module.finrank ℚ K = 3 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

@[simp] lemma basis_zero : basis 0 = 1 :=
  (seed.pow 0).trans (pow_zero θ)
@[simp] lemma basis_one : basis 1 = θ :=
  (seed.pow 1).trans (pow_one θ)
@[simp] lemma basis_two : basis 2 = θ^2 := seed.pow 2

def gen : 𝓞 K := ⟨θ, f, monic_f, by simpa [f,sub_eq_add_neg] using rel⟩
@[simp] lemma gen_val : (gen:K) = θ := by rfl

lemma repr (a b c : ℚ) (i) :
    basis.repr (a + b*θ + c*θ^2) i = ![a,b,c] i := by
  rw [show (a:K) + b*θ + c*θ^2 =
    a • basis 0 + b • basis 1 + c • basis 2 by simp [Algebra.smul_def]]
  rw [map_add,map_add,map_smul,map_smul,map_smul,
    basis.repr_self,basis.repr_self,basis.repr_self]
  fin_cases i <;> simp

lemma coords (x : K) :
    x = basis.repr x 0 + (basis.repr x 1)*θ + (basis.repr x 2)*θ^2 := by
  simpa [Fin.sum_univ_succ,Algebra.smul_def,← add_assoc] using (basis.sum_repr x).symm

lemma mul_θ (a b c : ℚ) :
    (a + b*θ + c*θ^2) * θ =
      ((-2*c:ℚ):K) + ((a+8*c:ℚ):K)*θ + ((b-2*c:ℚ):K)*θ^2 := by
  push_cast
  linear_combination (c:K)*rel

lemma fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

lemma leftMul (a b c : ℚ) :
    Algebra.leftMulMatrix basis (a + b*θ + c*θ^2) =
      !![a, -2*c, -2*(b-2*c); b, a+8*c, -2*c+8*(b-2*c); c, b-2*c, a+8*c-2*(b-2*c)] := by
  ext i j
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change basis.repr ((_ + _ + _) * basis j) i = _
  rcases fin_three j with rfl|rfl|rfl
  · rw [basis_zero,mul_one,repr]
    fin_cases i <;> rfl
  · rw [basis_one,mul_θ,repr]
    fin_cases i <;> rfl
  · rw [basis_two, show ∀ x : K, x * θ^2 = x * θ * θ by intro; ring, mul_θ,mul_θ,repr]
    fin_cases i <;> rfl

@[expose]
def mag {R : Type} [CommRing R] (a b c : R) : R :=
  a^3 - 2*a^2*b + 20*a^2*c - 8*a*b^2 + 22*a*b*c + 56*a*c^2
    - 2*b^3 + 4*b^2*c + 16*b*c^2 + 4*c^3

lemma norm (a b c : ℚ) :
    Algebra.norm ℚ (a + b*θ + c*θ^2) = mag a b c := by
  rw [Algebra.norm_eq_matrix_det basis,leftMul,Matrix.det_fin_three]
  simp [mag]
  ring

lemma norm_int (a b c : ℤ) :
    Algebra.norm ℤ (a + b*gen + c*gen^2) = mag a b c := by
  apply (algebraMap ℤ ℚ).injective_int
  rw [← Algebra.norm_localization (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  simpa [mag] using norm a b c

private lemma trace (a b c : ℚ) :
    Algebra.trace ℚ K (a + b*θ + c*θ^2) = 3*a - 2*b + 20*c := by
  rw [Algebra.trace_eq_matrix_trace basis,leftMul]
  simp [Matrix.trace,Fin.sum_univ_succ]
  ring

lemma discr_basis : Algebra.discr ℚ basis = 1556 := by
  have h0 : Algebra.trace ℚ K 1 = 3 := by simpa using trace 1 0 0
  have h1 : Algebra.trace ℚ K θ = -2 := by simpa using trace 0 1 0
  have h2 : Algebra.trace ℚ K (θ^2) = 20 := by simpa using trace 0 0 1
  have h3 : Algebra.trace ℚ K (θ^3) = -62 := by
    convert! trace (-2) 8 (-2) using 1
    · congr 1
      push_cast
      linear_combination rel
    · norm_num
  have h4 : Algebra.trace ℚ K (θ^4) = 288 := by
    convert! trace 4 (-18) 12 using 1
    · congr 1
      push_cast
      linear_combination (θ-2)*rel
    · norm_num
  rw [Algebra.discr_def,Matrix.det_fin_three]
  norm_num [Algebra.traceMatrix_apply,Algebra.traceForm_apply,← pow_add,← sq,← pow_mul,
    ← pow_succ, ← pow_succ',h0,h1,h2,h3,h4]

lemma basis_integral (i) : IsIntegral ℤ (basis i) := by
  rcases fin_three i with rfl|rfl|rfl
  · rw [basis_zero]; exact isIntegral_one
  · rw [basis_one]; exact gen.prop
  · rw [basis_two]; exact gen.prop.pow _

private lemma twice_cramer (x : 𝓞 K) (i) :
    IsIntegral ℤ (389 * (2 * basis.repr x.val i)^2) := by
  let b := Function.update (basis : Fin 3 → K) i x.val
  have hb j : IsIntegral ℤ (b j) := by
    by_cases h : j = i
    · subst j; rw [show b i = x.val by simp [b]]; exact x.prop
    · simpa [b,h] using basis_integral j
  convert! Algebra.discr_isIntegral (K:=ℚ) hb using 1
  rw [← basis.toMatrix_map_vecMul b,Algebra.discr_of_matrix_vecMul,discr_basis]
  dsimp only [b]
  rw [basis.toMatrix_update,basis.toMatrix_self,← Matrix.cramer_apply,Matrix.cramer_one,Module.End.one_apply]
  ring

set_option maxRecDepth 4000 in
private lemma twice_repr (x : 𝓞 K) (i) :
    ∃ a : ℤ, (a:ℚ) = 2 * basis.repr x.val i := by
  let y := 2 * basis.repr x.val i
  have h : IsIntegral ℤ (389*y^2) := twice_cramer x i
  have h' : IsIntegral ℤ (389*y) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [show _ ^ 2 = (389*y^2) * (389:ℚ) by ring]
    exact h.mul (IsIntegrallyClosed.isIntegral_iff.mpr ⟨389,by norm_num⟩)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  have e : n ^ 2 = 389 * m := by
    apply (algebraMap ℤ ℚ).injective_int
    rw [map_pow,map_mul,map_ofNat,hm,hn]; ring
  have hp : Prime (389:ℤ) := by norm_num; decide
  obtain ⟨a,ha⟩ := hp.dvd_of_dvd_pow (Dvd.intro m e.symm)
  rw [ha,map_mul,map_ofNat] at hn
  exact ⟨a, mul_left_cancel₀ (by norm_num : (389:ℚ) ≠ 0) hn⟩

lemma rel_int : gen^3 + 2*gen^2 - 8*gen + 2 = 0 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_add,map_sub,map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat,map_zero,
    show algebraMap (𝓞 K) K gen = θ from gen_val]
  exact rel

lemma norm_gen : Algebra.norm ℤ gen = -2 := by
  simpa [mag] using norm_int 0 1 0

lemma gen_ne : gen ≠ 0 := by
  intro e
  have := norm_gen
  rw [e,Algebra.norm_zero] at this
  contradiction

lemma ram : Associated (gen^3) 2 := by
  rw [show gen^3 = 2*(-1+4*gen+ -1*gen^2) by linear_combination rel_int]
  apply (associated_mul_unit_right _ _ ?_).symm
  have := norm_int (-1) 4 (-1)
  push_cast at this
  rw [isUnit_iff_norm, RingOfIntegers.coe_norm, ← Algebra.coe_norm_int, this]
  norm_num [mag]

-- Peel off the three terms mod θ, using their distinct valuation
-- classes after the discriminant step has cleared other denominators.
private lemma peel {i : ℕ} (hi : i < 3) (a : ℤ) (z : 𝓞 K)
    (h : gen^(i+1) ∣ a + gen*z) : 2 ∣ a ∧ gen^i ∣ z := by
  have hd := (pow_dvd_pow gen hi).trans ram.dvd
  have ha : 2 ∣ a := by
    rcases a.even_or_odd with e|⟨k,rfl⟩
    · exact even_iff_two_dvd.mp e
    exfalso
    have d : gen ∣ (2*k+1:ℤ) := (dvd_add_left (dvd_mul_right _ _)).mp
      ((dvd_pow_self _ (by omega)).trans h)
    push_cast at d
    have dg := (dvd_pow_self gen (by omega)).trans hd
    have hu := isUnit_of_dvd_one ((dvd_add_right (dvd_mul_of_dvd_left dg _)).mp d)
    have := hu.map (Algebra.norm ℤ)
    rw [norm_gen] at this
    norm_num [Int.isUnit_iff] at this
  refine ⟨ha,?_⟩
  have : gen^(i+1) ∣ a := hd.trans (by simpa using map_dvd (algebraMap ℤ (𝓞 K)) ha)
  simpa [pow_succ', mul_dvd_mul_iff_left gen_ne] using (dvd_add_right this).mp h

theorem integral_coords (x : 𝓞 K) :
    ∃ a b c : ℤ, x = a + b*gen + c*gen^2 := by
  obtain ⟨a,ha⟩ := twice_repr x 0
  obtain ⟨b,hb⟩ := twice_repr x 1
  obtain ⟨c,hc⟩ := twice_repr x 2
  have h : 2*x = a + b*gen + c*gen^2 := by
    ext
    have ha' := congrArg (fun t : ℚ => (t:K)) ha
    have hb' := congrArg (fun t : ℚ => (t:K)) hb
    have hc' := congrArg (fun t : ℚ => (t:K)) hc
    push_cast at ha' hb' hc'
    have htwo : ((2:𝓞 K):K) = 2 := map_ofNat (algebraMap _ _) _
    simp [htwo,ha',hb',hc']
    linear_combination 2*(coords x.val)
  have h' : gen^3 ∣ a + gen*(b + gen*(c + gen*0)) := by
    rw [show a + gen*(b + gen*(c + gen*0)) = 2*x by linear_combination -h]
    exact dvd_mul_of_dvd_left ram.dvd x
  obtain ⟨⟨a,rfl⟩,hb'⟩ := peel (by decide) _ _ h'
  obtain ⟨⟨b,rfl⟩,hc'⟩ := peel (by decide) _ _ hb'
  obtain ⟨⟨c,rfl⟩,-⟩ := peel (by decide) _ _ hc'
  refine ⟨a,b,c,mul_left_cancel₀ (by norm_num : (2:𝓞 K) ≠ 0) ?_⟩
  rw [h]
  push_cast
  ring

theorem discr : NumberField.discr K = 1556 := by
  let v (i : Fin 3) : 𝓞 K := ⟨basis i,basis_integral i⟩
  have li : LinearIndependent ℤ v := by
    refine .of_comp (algebraMap (𝓞 K) K).toIntLinearMap ?_
    refine basis.linearIndependent.restrict_scalars ?_
    intro x y
    simp
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro x -
    obtain ⟨a,b,c,rfl⟩ := integral_coords x
    have e : a + b*gen + c*gen^2 = a • v 0 + b • v 1 + c • v 2 := by
      have e0 : v 0 = 1 := Subtype.ext basis_zero
      have e1 : v 1 = gen := Subtype.ext basis_one
      have e2 : v 2 = gen^2 := Subtype.ext basis_two
      rw [e0,e1,e2]
      simp
    rw [e]
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_)
    all_goals exact Submodule.subset_span (Set.mem_range_self _)
  let b := Basis.mk li sp
  have e : ⇑(b.localizationLocalization ℚ (nonZeroDivisors ℤ) K) = basis := by
    funext i
    rw [Basis.localizationLocalization_apply, show (b : Fin 3 → 𝓞 K) = v by simp [b]]
    rfl
  apply (algebraMap ℤ ℚ).injective_int
  rw [← NumberField.discr_eq_discr K b,
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K, e, discr_basis, map_ofNat]

open InfinitePlace

lemma nrComplex : nrComplexPlaces K = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [finrank] at h
  have s := sign_discr K
  rw [discr] at s
  by_contra hn
  rw [show nrComplexPlaces K = 1 by omega] at s
  norm_num at s

lemma cardPlace : Fintype.card (InfinitePlace K) = 3 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [finrank,nrComplex,mul_zero] at h
  rwa [card_eq_nrRealPlaces_add_nrComplexPlaces,nrComplex]

lemma lift_lo : ∃ s : K →+* ℝ, s θ < -4 := by
  obtain ⟨a,b,c,ha,-,-,-,-,-,-,h⟩ := real_roots
  obtain ⟨s,e⟩ := lift (2*a) (by linear_combination 8 * h a)
  exact ⟨s,by linarith⟩

lemma lift_hi : ∃ s : K →+* ℝ, 1 < s θ ∧ s θ < 2 := by
  obtain ⟨a,b,c,-,-,-,-,hc,hc',-,h⟩ := real_roots
  obtain ⟨s,e⟩ := lift (2*c) (by linear_combination 8 * h c)
  exact ⟨s,by linarith,by linarith⟩

end -- public
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
