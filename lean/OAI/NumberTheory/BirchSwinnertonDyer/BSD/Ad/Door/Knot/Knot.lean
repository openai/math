module

public import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Gluing étaleness across a parameter

Elementary criterion over a Noetherian ring, for a finite free algebra.
Given étale away from a parameter z, it suffices the reduction at z
be reduced (over a char zero field).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Knot
open TensorProduct

lemma of_reduced (K T : Type*) [Field K] [CharZero K] [CommRing T]
    [Algebra K T] [Module.Finite K T] [IsReduced T] :
    Algebra.FormallyUnramified K T := by
  have : IsArtinianRing T := isArtinian_of_tower K inferInstance
  have (i : MaximalSpectrum T) : Algebra.FormallyUnramified K (T ⧸ i.asIdeal) := by
    let := Ideal.Quotient.field i.asIdeal
    exact .of_isSeparable _ _
  exact .of_equiv ((IsArtinianRing.equivPi T).restrictScalars K).symm

variable {A T : Type*} [CommRing A] [CommRing T] [Algebra A T] (z : A)
variable {M : Type*} [AddCommGroup M] [Module A M]

lemma kernel (x : M) :
    (1 : A ⧸ Ideal.span {z}) ⊗ₜ[A] x = 0 ↔ ∃ y, z • y = x := by
  rw [← (quotTensorEquivQuotSMul M _).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

variable (R : Type*) [CommRing R] [Algebra A R] [IsLocalization.Away z R]

lemma subsingleton [Module.Finite A M] [Subsingleton (R ⊗[A] M)]
    [Subsingleton ((A ⧸ Ideal.span {z}) ⊗[A] M)] : Subsingleton M := by
  have h : Function.Injective (fun x : M => z • x) :=
    OrzechProperty.injective_of_surjective_endomorphism (z • LinearMap.id : M →ₗ[A] M)
      (fun x => (kernel z x).mp (Subsingleton.elim ..))
  constructor
  intro x y
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers z)
    (f := mk A R M 1) (x₁ := x) (x₂ := y) (Subsingleton.elim ..)
  change z ^ n • x = z ^ n • y at hn
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ', mul_smul, mul_smul] at hn
    exact ih (h hn)

lemma reduced (h : ∀ (x : T) (n : ℕ), (∃ y, z • y = x ^ n) → ∃ y, z • y = x) :
    IsReduced ((A ⧸ Ideal.span {z}) ⊗[A] T) := by
  constructor
  intro u
  obtain ⟨x,rfl⟩ := mk_surjective A T _ Ideal.Quotient.mk_surjective u
  rintro ⟨n, hn⟩
  rw [mk_apply, Algebra.TensorProduct.tmul_pow, one_pow] at hn
  exact (kernel z x).mpr (h x n ((kernel ..).mp hn))

omit [IsLocalization.Away z R] in
lemma kahler [Algebra.FormallyUnramified R (R ⊗[A] T)] :
    Subsingleton (R ⊗[A] Ω[T⁄A]) := by
  let : Algebra T (R ⊗[A] T) := Algebra.TensorProduct.rightAlgebra
  exact (KaehlerDifferential.tensorKaehlerEquivBase A R T (R ⊗[A] T)).injective.subsingleton

theorem etale [IsNoetherianRing A] [Module.Finite A T] [Module.Flat A T]
    [(Ideal.span {z}).IsMaximal] [CharZero (A ⧸ Ideal.span {z})]
    [Algebra.FormallyUnramified R (R ⊗[A] T)]
    (h : ∀ (x : T) (n : ℕ), (∃ y, z • y = x ^ n) → ∃ y, z • y = x) :
    Algebra.Etale A T := by
  let := Ideal.Quotient.field (Ideal.span {z})
  have := reduced z h
  let K := A ⧸ Ideal.span {z}
  have := of_reduced K (K ⊗[A] T)
  have := kahler (A := A) (T := T) K
  have := kahler (A := A) (T := T) R
  have : Module.Finite A Ω[T⁄A] := Module.Finite.trans T _
  have : Algebra.FormallyUnramified A T := ⟨subsingleton z R⟩
  have : Algebra.FinitePresentation A T := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact .of_formallyUnramified_of_flat

variable {S : Type*} [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
variable (P : Subalgebra A S)

/-- Localization compatibility for a lattice clearing denominators. -/
lemma push (hp : ∀ x : S, ∃ n : ℕ, z ^ n • x ∈ P) :
    Algebra.IsPushout A R P S := by
  have : IsLocalizedModule (Submonoid.powers z) P.val.toLinearMap := by
    constructor
    · intro c
      have hc : IsUnit (algebraMap A S c) := by
        rw [IsScalarTower.algebraMap_apply A R S]
        exact (IsLocalization.map_units R c).map _
      simpa using hc.map (Algebra.lmul A S)
    · intro x
      obtain ⟨n,hn⟩ := hp x
      exact ⟨(⟨_,hn⟩,⟨_,n,rfl⟩),rfl⟩
    · intro x y h
      exact ⟨1, congrArg _ (Subtype.ext h)⟩
  exact ⟨IsLocalizedModule.isBaseChange (Submonoid.powers z) R P.val.toLinearMap⟩

lemma finite [IsDomain A] [IsPrincipalIdealRing A] [Module.Finite R S]
    (ι : Function.Injective (algebraMap A R))
    (hp : ∀ x : S, ∃ n : ℕ, z ^ n • x ∈ P)
    (tr : S →ₗ[R] R)
    (ht : ∀ x ∈ P, ∃ a, algebraMap A R a = tr x)
    (hn : ∀ x : S, (∀ y, tr (y*x) = 0) → x = 0) :
    Module.Finite A P ∧ Module.Free A P := by
  obtain ⟨l,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  choose n h using fun i => hp (s i)
  let b (i) := z ^ n i • s i
  let g (i) : P →ₗ[A] R :=
    (tr.restrictScalars A).comp ((LinearMap.mulLeft A (b i)).comp P.val.toLinearMap)
  let f : P →ₗ[A] Fin l → A := LinearMap.pi fun i =>
    (g i).codRestrictOfInjective (Algebra.linearMap A R) ι fun x =>
      ht _ (P.mul_mem (h i) x.2)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    refine hn x fun y => ?_
    have hy : y ∈ Submodule.span R (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ h h' => rw [add_mul, map_add, h, h', add_zero]
    | smul c y _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      have e : algebraMap A R (f x i) = tr (b i * x) :=
        (g i).codRestrictOfInjective_comp_apply (Algebra.linearMap A R) ι
          (fun x => ht _ (P.mul_mem (h i) x.2)) x
      unfold b at e
      rw [hx, Pi.zero_apply, map_zero, smul_mul_assoc, ← algebraMap_smul R, map_smul, smul_eq_mul] at e
      have hun := IsLocalization.map_units R (⟨_,n i,rfl⟩ : Submonoid.powers z)
      exact hun.mul_right_eq_zero.mp e.symm
  have := Module.Finite.of_injective f hf
  refine ⟨inferInstance, Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm⟩

theorem fill [IsDomain A] [IsPrincipalIdealRing A] [Module.Finite R S] [Algebra.Etale R S]
    (ι : Function.Injective (algebraMap A R))
    (hp : ∀ x : S, ∃ n : ℕ, z ^ n • x ∈ P)
    (tr : S →ₗ[R] R)
    (ht : ∀ x ∈ P, ∃ a, algebraMap A R a = tr x)
    (hn : ∀ x : S, (∀ y, tr (y*x) = 0) → x = 0)
    {K : Type*} [Field K] [CharZero K] (c : A →+* K) (hc : Function.Surjective c)
    (hz : ∀ a, c a = 0 ↔ z ∣ a)
    (red : ∀ x ∈ P, ∀ n : ℕ, (∃ y ∈ P, z • y = x ^ n) → ∃ y ∈ P, z • y = x) :
    Algebra.IsPushout A R P S ∧ Module.Finite A P ∧ Algebra.Etale A P := by
  have hk : RingHom.ker c = Ideal.span {z} := Ideal.ext fun a => by
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, hz]
  have : (Ideal.span {z}).IsMaximal := hk ▸ RingHom.ker_isMaximal_of_surjective c hc
  have : CharZero (A ⧸ Ideal.span {z}) := by
    let g := Ideal.Quotient.lift (Ideal.span {z}) c (hk ▸ fun _ h => h)
    constructor
    intro m n h
    apply Nat.cast_injective (R := K)
    simpa using congrArg g h
  obtain ⟨_,_⟩ := finite z R P ι hp tr ht hn
  have := push z R P hp
  have : Algebra.Etale R (R ⊗[A] P) := .of_equiv (Algebra.IsPushout.equiv A R P S).symm
  refine ⟨inferInstance,inferInstance,etale z R ?_⟩
  rintro x n ⟨y,hy⟩
  obtain ⟨u,hu,e⟩ := red _ x.2 n ⟨_,y.2,congrArg Subtype.val hy⟩
  exact ⟨⟨u,hu⟩,Subtype.ext e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Knot
