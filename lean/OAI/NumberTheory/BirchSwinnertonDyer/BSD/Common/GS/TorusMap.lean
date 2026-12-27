module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.GmUnit

/-!
# Homomorphisms of split tori
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {R S : Type} [CommRing R] [CommRing S]

namespace Gm

open LaurentPolynomial

private lemma unit_laurent [IsDomain R] (f : LaurentPolynomial R) (hf : IsUnit f) :
    ∃ r : R, ∃ i : ℤ, f = C r * T i := by
  induction f using induction_on_mul_T with
  | _ f n =>
    have hf' : IsUnit (algebraMap (Polynomial R) (LaurentPolynomial R) f) :=
      isUnit_of_dvd_unit (dvd_mul_right _ _) hf
    obtain ⟨k,hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff Polynomial.X).mp hf'
    obtain ⟨i,-,hi⟩ := (dvd_prime_pow Polynomial.prime_X k).mp hk
    obtain ⟨u,rfl⟩ := hi.symm
    obtain ⟨r,-,hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
    refine ⟨r,i + -(n : ℤ),?_⟩
    rw [← hr, mul_comm _ (Polynomial.C r), Polynomial.toLaurent_C_mul_X_pow, mul_T_assoc]

/-- Universal powers. -/
def univT (R : Type) [CommRing R] : ℤ →+ (Gm R).pt C where
  toFun i := Additive.ofMul (isUnit_T i).unit
  map_zero' := ext_val rfl
  map_add' i j := ext_val (T_add i j)

lemma univT_injective [Nontrivial R] : Function.Injective (univT R) := by
  intro i j h
  have : (T i : LaurentPolynomial R) = T j := congr((unit $(h)).val)
  simpa using congrArg LaurentPolynomial.degree this

private lemma eval_poly (u : Gm R ⟶ Gm R) (a : R →+* S) (x : (Gm R).pt a) :
    eval₂ a (unit x) (unit (u.app C (univT R 1))).val = (unit (u.app a x)).val := by
  have he : (eval₂ a (unit x)).comp C = a := by ext; simp
  have hx : (Gm R).map _ he (univT R 1) = x := by
    apply ext_val
    change eval₂ _ _ (T 1) = _
    simp
  exact congr((unit $((u.naturality _ he _).symm.trans (congrArg (u.app a) hx))).val)

lemma end_injective [Nontrivial R] :
    Function.Injective (fun i : ℤ => i • 𝟙 (Gm R)) := by
  intro i j h
  have := congr($(h).app C (univT R 1))
  apply univT_injective (R := R)
  simpa [← map_zsmul] using this

lemma end_surjective [IsDomain R] (u : Gm R ⟶ Gm R) :
    ∃ i : ℤ, i • 𝟙 (Gm R) = u := by
  obtain ⟨r,i,h⟩ := unit_laurent _ (unit (u.app C (univT R 1))).isUnit
  have hr : r = 1 := by
    simpa [h] using eval_poly u (RingHom.id R) 0
  subst r
  refine ⟨i, hom_ext fun a x => ext_val ?_⟩
  rw [← eval_poly u, h, map_one, one_mul, eval₂_T]
  rfl

end Gm

variable (R) {ι κ τ : Type}

/-- Powers realize all group-scheme endomorphisms of Gm over a domain. -/
def gmEnd [IsDomain R] : ℤ ≃+ (Gm R ⟶ Gm R) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun n : ℤ => n • 𝟙 (Gm R)) (fun _ _ => add_smul ..))
    ⟨Gm.end_injective, Gm.end_surjective⟩

lemma gmEnd_apply [IsDomain R] (n : ℤ) : gmEnd R n = n • 𝟙 (Gm R) := rfl

/-- Character of a split torus with integer exponents. -/
def torusChar [Finite ι] (a : ι → ℤ) : splitTorus R ι ⟶ Gm R :=
  ∑ᶠ i, a i • piπ (fun _ => Gm R) i

lemma torusChar_sum [Fintype ι] (a : ι → ℤ) :
    torusChar R a = ∑ i, a i • piπ (fun _ => Gm R) i := finsum_eq_sum_of_fintype _

lemma torusChar_app [Fintype ι] (a : ι → ℤ) (f : R →+* S) (x : (splitTorus R ι).pt f) :
    (torusChar R a).app f x = ∑ i, a i • x i := by
  rw [torusChar_sum, sum_app]
  rfl

/-- Homomorphism of split tori associated to an integer matrix. -/
def torusMap [Finite ι] [Finite κ] (M : Matrix κ ι ℤ) :
    splitTorus R ι ⟶ splitTorus R κ :=
  piLift (fun j => torusChar R (M j))

lemma torusMap_app [Fintype ι] [Finite κ] (M : Matrix κ ι ℤ)
    (f : R →+* S) (x : (splitTorus R ι).pt f) (j : κ) :
    (torusMap R M).app f x j = ∑ i, M j i • x i :=
  torusChar_app ..

@[simp] lemma torusMap_one [Fintype ι] [DecidableEq ι] :
    torusMap R (1 : Matrix ι ι ℤ) = 𝟙 _ := by
  refine hom_ext (fun f x => funext fun i => ?_)
  simp [torusMap_app, Matrix.one_apply]

lemma torusMap_mul [Finite ι] [Fintype κ] [Finite τ]
    (M : Matrix τ κ ℤ) (N : Matrix κ ι ℤ) :
    torusMap R (M * N) = torusMap R N ≫ torusMap R M := by
  let := Fintype.ofFinite ι
  refine hom_ext (fun f x => funext fun k => ?_)
  simp only [torusMap_app, comp_app, Matrix.mul_apply,
    Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

variable [Finite ι] [Finite κ]

lemma torusChar_add (a b : ι → ℤ) : torusChar R (a + b) = torusChar R a + torusChar R b := by
  let := Fintype.ofFinite ι
  simp [torusChar_sum, add_smul, Finset.sum_add_distrib]

@[simp] lemma torusMap_π (M : Matrix κ ι ℤ) (j : κ) :
    torusMap R M ≫ piπ (fun _ => Gm R) j = torusChar R (M j) := rfl

lemma torusMap_add (M N : Matrix κ ι ℤ) :
    torusMap R (M + N) = torusMap R M + torusMap R N := by
  apply pi_ext
  intro j
  rw [torusMap_π, Preadditive.add_comp, torusMap_π, torusMap_π]
  exact torusChar_add ..

@[simp] lemma ι_torusChar (a : ι → ℤ) (i : ι) :
    piι (fun _ => Gm R) i ≫ torusChar R a = a i • 𝟙 (Gm R) := by
  let := Fintype.ofFinite ι
  rw [torusChar_sum, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Preadditive.comp_zsmul, piι_π_same]
  · intro j _ h
    rw [Preadditive.comp_zsmul, piι_π_ne _ (Ne.symm h), smul_zero]
  · simp

lemma torusChar_injective [Nontrivial R] :
    Function.Injective (torusChar (ι := ι) R) := by
  intro a b h
  funext i
  apply Gm.end_injective (R := R)
  dsimp only
  rw [← ι_torusChar R a, ← ι_torusChar R b, h]

lemma torusMap_injective [Nontrivial R] :
    Function.Injective (torusMap (ι := ι) (κ := κ) R) := by
  intro M N h
  ext j i
  have : M j = N j := by
    apply torusChar_injective R
    rw [← torusMap_π, ← torusMap_π, h]
  exact congrFun this i

lemma torusChar_surjective [IsDomain R] :
    Function.Surjective (torusChar (ι := ι) R) := by
  let := Fintype.ofFinite ι
  intro f
  choose a ha using fun i : ι => Gm.end_surjective (piι (fun _ => Gm R) i ≫ f)
  refine ⟨a,?_⟩
  rw [torusChar_sum]
  conv_rhs =>
    rw [← Category.id_comp f, ← pi_total, Preadditive.sum_comp]
  simp_rw [Category.assoc, ← ha, Preadditive.comp_zsmul, Category.comp_id]

lemma torusMap_surjective [IsDomain R] :
    Function.Surjective (torusMap (ι := ι) (κ := κ) R) := by
  intro f
  choose a ha using fun j : κ => torusChar_surjective R (f ≫ piπ (fun _ => Gm R) j)
  exact ⟨Matrix.of a, pi_ext fun j => ha j⟩

variable (ι κ) in
def torusEquiv [IsDomain R] : Matrix κ ι ℤ ≃+ (splitTorus R ι ⟶ splitTorus R κ) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' _ (torusMap_add R))
    ⟨torusMap_injective R, torusMap_surjective R⟩

variable (ι) in
def torusCharEquiv [IsDomain R] : (ι → ℤ) ≃+ (splitTorus R ι ⟶ Gm R) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' _ (torusChar_add R))
    ⟨torusChar_injective R, torusChar_surjective R⟩

lemma torusEquiv_apply [IsDomain R] (M : Matrix κ ι ℤ) :
    torusEquiv R ι κ M = torusMap R M := rfl

lemma torusCharEquiv_apply [IsDomain R] (a : ι → ℤ) :
    torusCharEquiv R ι a = torusChar R a := rfl

variable {R}

lemma bc_torusChar (f : R →+* S) (a : ι → ℤ) :
    (torusChar R a).bc f = torusChar S a := by
  let := Fintype.ofFinite ι
  refine hom_ext (fun g x => ?_)
  change (torusChar R a).app _ _ = (torusChar S a).app _ _
  rw [torusChar_app, torusChar_app]

lemma bc_torusMap (f : R →+* S) (M : Matrix κ ι ℤ) :
    (torusMap R M).bc f = torusMap S M :=
  pi_ext (J := fun _ : κ => Gm S) fun j => bc_torusChar f (M j)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
