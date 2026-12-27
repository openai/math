module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Cone
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Specialization after normalization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MvPolynomial IsLocalRing

namespace BSD.P4.Disk.Pairs

variable {R B : Type} [CommRing R] [IsDomain R] [ValuationRing R]

private lemma transportGCD {A D : Type} [CommRing A] [IsDomain A] [CommRing D]
    (f : A ≃+* D) [hd : IsGCDMonoid D] : IsGCDMonoid A := by
  classical
  obtain ⟨_⟩ := hd
  refine ⟨gcdMonoidOfExistsGCD (fun a b => ⟨f.symm (GCDMonoid.gcd (f a) (f b)), fun d => ?_⟩)⟩
  conv_rhs => rw [← map_dvd_iff f]
  rw [RingEquiv.apply_symm_apply, dvd_gcd_iff, map_dvd_iff, map_dvd_iff]

private lemma gcdVariables (n : ℕ) : IsGCDMonoid (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact transportGCD (isEmptyAlgEquiv R _).toRingEquiv
  | succ n ih => exact transportGCD (finSuccEquiv R n).toRingEquiv

variable [CommRing B] [IsDomain B] [Algebra R B]

section
variable (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [IsAlgClosed F]

include F in
private lemma trivialIntegral (h : Function.Injective (algebraMap R B))
    [Algebra.IsIntegral R B] : Nonempty (R ≃ₐ[R] B) := by
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr h
  let f : B →ₐ[R] F := IsAlgClosed.lift
  have hinj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply _root_.Ideal.eq_bot_of_under_eq_bot (R := R)
    ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    rw [AlgHom.commutes]
    exact map_eq_zero_iff _ (IsFractionRing.injective R F)
  refine ⟨AlgEquiv.ofBijective (Algebra.ofId R B) ⟨h, ?_⟩⟩
  intro b
  have hf : IsIntegral R (f b) := (Algebra.IsIntegral.isIntegral b).map f
  obtain ⟨x,hx⟩ := (IsIntegralClosure.isIntegral_iff (A := R)).mp hf
  exact ⟨x, hinj (by rw [Algebra.ofId_apply, AlgHom.commutes, hx])⟩

include F in
private lemma descendPoint {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A]
    (f : A →ₐ[R] B) (hf : Function.Injective f) (hi : f.toRingHom.IsIntegral)
    (q : B →ₐ[R] ResidueField R) (p : A →ₐ[R] R)
    (hs : ∀ a, q (f a) = residue R (p a)) :
    ∃ g : B →ₐ[R] R, (∀ b, q b = residue R (g b)) ∧ (∀ a, g (f a) = p a) := by
  let := f.toRingHom.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  have := RingHom.ker_isPrime p
  have := RingHom.ker_isPrime q
  have hle : RingHom.ker p ≤ (RingHom.ker q).under A := by
    intro a ha
    change p a = 0 at ha
    change q (f a) = 0
    rw [hs, ha, map_zero]
  obtain ⟨P,hPQ,hP,hm⟩ := Ideal.exists_ideal_le_liesOver_of_le (RingHom.ker q) hle
  let π := Ideal.Quotient.mkₐ R P
  have hker (a : A) : π (f a) = 0 ↔ p a = 0 := by
    rw [← RingHom.mem_ker, ← RingHom.mem_ker, (Ideal.liesOver_iff ..).mp hm]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hj : Function.Injective (algebraMap R (B ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro x
    simpa using (hker (algebraMap R A x)).mp
  have hsq (a) : π (f a) = algebraMap R (B ⧸ P) (p a) := by
    have t := (hker (a - algebraMap R A (p a))).mpr (by simp)
    simpa [sub_eq_zero] using t
  have : Algebra.IsIntegral R (B ⧸ P) := by
    constructor
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Algebra.IsIntegral.isIntegral b).map_of_comp_eq
      p.toRingHom π.toRingHom (by ext a; exact (hsq a).symm)
  obtain ⟨e⟩ := trivialIntegral F hj
  let g := e.symm.toAlgHom.comp π
  refine ⟨g, fun b => ?_, fun a => ?_⟩
  · have h : π (b - algebraMap R B (g b)) = 0 :=
      e.symm.injective (by simp [g])
    have t : q (b - algebraMap R B (g b)) = 0 :=
      hPQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
    simpa [sub_eq_zero] using t
  · simp [g, hsq]

private lemma manyLifts [Infinite (ResidueField R)] (hm : maximalIdeal R ≠ ⊥)
    (x : ResidueField R) : Set.Infinite {a : R | residue R a = x} := by
  have := Infinite.of_surjective (residue R) residue_surjective
  obtain ⟨b,rfl⟩ := residue_surjective x
  obtain ⟨d,hd,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hi : Function.Injective (fun a => b + d * a) :=
    fun _ _ h => mul_left_cancel₀ hne (add_left_cancel h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨a,rfl⟩
  simp [((residue_eq_zero_iff _).mpr hd)]

include F in
private lemma liftPoint [Infinite (ResidueField R)] (hm : maximalIdeal R ≠ ⊥)
    {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] B)
    (hf : Function.Injective f) (hi : f.toRingHom.IsIntegral)
    (q : B →ₐ[R] ResidueField R) (b : B) (hb : b ≠ 0) :
    ∃ g : B →ₐ[R] R, (∀ y, q y = residue R (g y)) ∧ g b ≠ 0 := by
  obtain ⟨p,hd,hp⟩ : ∃ p, b ∣ f p ∧ p ≠ 0 := by
    let := f.toRingHom.toAlgebra
    have ht : IsIntegral (MvPolynomial (Fin n) R) b := hi b
    obtain ⟨p,hp,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (_root_.Ideal.under_ne_bot_of_integral_mem hb (Ideal.mem_span_singleton.mpr dvd_rfl) ht)
    exact ⟨p,Ideal.mem_span_singleton.mp hp,hne⟩
  let s (i : Fin n) := {a | residue R a = q (f (X i))}
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ Set.univ.pi s, aeval x p ≠ (0 : R) := by
    by_contra! h
    exact hp (MvPolynomial.funext_set s (fun _ => manyLifts hm _) (by simpa using h))
  have hsq : q.comp f = (Algebra.ofId R (ResidueField R)).comp (aeval x) := by
    ext i; simpa using (show residue R (x i) = q (f (X i)) from hx i (Set.mem_univ i)).symm
  have := gcdVariables (R := R) n
  obtain ⟨g,hq,hf⟩ := descendPoint F f hf hi q (aeval x) (DFunLike.congr_fun hsq)
  exact ⟨g,hq,ne_zero_of_dvd_ne_zero (by rwa [hf]) (map_dvd g hd)⟩

omit [IsDomain B] in
private lemma residual [IsAlgClosed (ResidueField R)] [Algebra.FiniteType R B]
    {S : Type} [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (q : B →ₐ[R] S) (t : B) (ht : q t = 1) :
    ∃ r : B →ₐ[R] ResidueField R, r t = 1 := by
  obtain ⟨m,hm,h⟩ := ((maximalIdeal S).comap q).exists_le_maximal
    (Ideal.IsPrime.ne_top inferInstance)
  let := Ideal.Quotient.field m
  have hker : ∀ a ∈ maximalIdeal R, algebraMap R (B ⧸ m) a = 0 := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply h
    rw [Ideal.mem_comap, AlgHom.commutes]
    intro hu
    exact ha (isUnit_of_map_unit _ _ hu)
  let g : ResidueField R →+* B ⧸ m := Ideal.Quotient.lift _ _ hker
  let := g.toAlgebra
  have : IsScalarTower R (ResidueField R) (B ⧸ m) :=
    .of_algebraMap_eq fun _ => rfl
  have := Algebra.FiniteType.of_restrictScalars_finiteType R (ResidueField R) (B ⧸ m)
  have := finite_of_finite_type_of_isJacobsonRing (ResidueField R) (B ⧸ m)
  let l : B ⧸ m →ₐ[ResidueField R] ResidueField R := IsAlgClosed.lift
  refine ⟨(l.restrictScalars R).comp (Ideal.Quotient.mkₐ R m), ?_⟩
  have : t - 1 ∈ m := h (by simp [ht])
  have ht' := Ideal.Quotient.eq_zero_iff_mem.mpr this
  rw [map_sub, map_one, sub_eq_zero] at ht'
  change l (Ideal.Quotient.mk m t) = _
  rw [ht', map_one]

include F in
/-- Specialization for a cone algebra. -/
lemma conePoint [FaithfulSMul R B] [IsAlgClosed (ResidueField R)]
    (hm : maximalIdeal R ≠ ⊥) {L : Type} [Field L] [Algebra R L]
    (j : B →ₐ[R] L) (hj : Function.Injective j)
    {ι : Type} [Finite ι] (v : ι → B) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (scales : ∀ x : L, ∃ f : B →ₐ[R] L, ∀ i, f (v i) = x * j (v i))
    {S : Type} [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (q : B →ₐ[R] S) (t : B) (ht : q t = 1) (b : B) (hb : b ≠ 0) :
    ∃ g : B →ₐ[R] R, IsUnit (g t) ∧ g b ≠ 0 := by
  have : Algebra.FiniteType R B := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range v, hv⟩⟩
  obtain ⟨n,f,hf,hi⟩ := coneProjection j hj v hv scales
  obtain ⟨r,hr⟩ := residual q t ht
  obtain ⟨g,hg,hne⟩ := liftPoint F hm f hf hi r b hb
  exact ⟨g, (residue_ne_zero_iff_isUnit _).mp (by rw [← hg, hr]; exact one_ne_zero), hne⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
