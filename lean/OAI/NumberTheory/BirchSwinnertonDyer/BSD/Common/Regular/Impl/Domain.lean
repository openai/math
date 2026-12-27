module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Invertible
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Regular local rings are domains of finite projective dimension on finite modules

Induct on dimension, choosing an element `t` in a minimal system of generators
which avoids all minimal primes. Its ideal must be prime by induction, hence
strictly contains some minimal prime. Nakayama shows that minimal prime is zero.

Then use the same regular element for a syzygy argument. In particular a finite module
that becomes projective on localization becomes stably free there. Apply this to show
local regular rings (assuming regularity at all primes) are UFDs, using Nagata and
the criterion on primes of height one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Impl

open IsLocalRing

section

variable (R : Type) [CommRing R] [IsRegularLocalRing R]

theorem dim_zero (hd : ringKrullDim R = 0) : IsField R := by
  rw [isField_iff_maximalIdeal_eq, ← Submodule.spanFinrank_eq_zero_iff_eq_bot
    (IsNoetherian.noetherian _)]
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
  exact_mod_cast hd

private lemma avoid (hd : ringKrullDim R ≠ 0) (I : Ideal R) (hI : ¬ maximalIdeal R ≤ I) :
    ∃ t ∈ maximalIdeal R, t ∉ I ∧ ∀ p ∈ minimalPrimes R, t ∉ p := by
  have : ¬ (maximalIdeal R : Set R) ⊆ ⋃ p ∈ insert I (minimalPrimes R), (p : Set R) := by
    rw [Ideal.subset_union_prime_finite ((minimalPrimes.finite_of_isNoetherianRing (R := R)).insert I)
      (f := fun p => p) I I (fun p hp hp' _ => (Or.resolve_left hp hp').1.1)]
    rintro ⟨p, rfl | hp, h⟩
    · exact hI h
    · obtain rfl := h.antisymm' (le_maximalIdeal hp.1.1.ne_top)
      apply hd
      rw [← maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.mpr hp]
      rfl
  simpa [Set.not_subset] using this

private lemma parameter_aux (d : ℕ) (hd : ringKrullDim R = ↑(d+1)) :
    ∃ t ∈ maximalIdeal R, t ≠ (0 : R) ∧ (∀ p ∈ minimalPrimes R, t ∉ p) ∧
    ∃ I : Ideal R, I.spanFinrank ≤ d ∧ Ideal.span {t} ⊔ I = maximalIdeal R := by
  classical
  have hc : (maximalIdeal R).spanFinrank = d+1 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
    exact_mod_cast hd
  obtain ⟨s, c, hs⟩ := (IsNoetherian.noetherian
    (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨x,s,-,rfl,cs⟩ := Finset.card_eq_succ.mp (c.trans hc)
  let I : Ideal R := Ideal.span s
  have cI : I.spanFinrank ≤ d := by
    simpa [cs] using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) s.finite_toSet
  rw [Finset.coe_insert, ← Ideal.span, Ideal.span_insert] at hs
  have hI : I ≤ maximalIdeal R := le_sup_right.trans hs.le
  have hx : x ∈ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hs.le)
  have : ¬ maximalIdeal R ≤ I ⊔ maximalIdeal R * maximalIdeal R := by
    intro h
    rw [hI.antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian _) (jacobson_eq_maximalIdeal _ bot_ne_top).ge h), hc] at cI
    omega
  obtain ⟨t, ht, ht', ha⟩ := avoid R (by rw [hd]; exact_mod_cast Nat.succ_ne_zero d) _ this
  refine ⟨t, ht, by rintro rfl; exact ht' (zero_mem _), ha, I, cI, ?_⟩
  refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ht) hI)
    (hs.ge.trans <| sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hs.ge ht)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hua : IsUnit a := by
    by_contra hn
    apply ht'
    rw [← hyz]
    exact add_mem (Submodule.mem_sup_right (Ideal.mul_mem_mul hx hn))
      (Submodule.mem_sup_left hz)
  rw [← Ideal.unit_mul_mem_iff_mem _ hua, mul_comm, eq_sub_of_add_eq hyz]
  exact sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
    (Submodule.mem_sup_right hz)

theorem parameter (d : ℕ) (hd : ringKrullDim R = ↑(d+1)) :
    ∃ t ∈ maximalIdeal R, t ≠ (0 : R) ∧ (∀ p ∈ minimalPrimes R, t ∉ p) ∧
      IsRegularLocalRing (R ⧸ Ideal.span {t}) ∧ ringKrullDim (R ⧸ Ideal.span {t}) = d := by
  obtain ⟨t,ht,ht0,ha,I,cI,e⟩ := parameter_aux R d hd
  have : Nontrivial (R ⧸ Ideal.span {t}) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (le_sup_left.trans e.le))
  have : IsLocalRing (R ⧸ Ideal.span {t}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hc : ((maximalIdeal (R ⧸ Ideal.span {t})).spanFinrank : WithBot ℕ∞) ≤ d := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective, ← e, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
    exact_mod_cast (Ideal.spanFinrank_map_le_of_fg
      (Ideal.Quotient.mk (Ideal.span {t})) (IsNoetherian.noetherian I)).trans cI
  have hl : (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {t}) := by
    have h := Ideal.height_le_ringKrullDim_quotient_add_one ht
    rw [maximalIdeal_height_eq_ringKrullDim, hd, Nat.cast_succ] at h
    exact ENat.WithBot.add_le_add_one_right_iff.mp h
  exact ⟨t, ht, ht0, ha, .of_spanFinrank_maximalIdeal_le _ (hc.trans hl),
    ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans hc).antisymm hl⟩

public theorem domain : IsDomain R := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ringKrullDim R = d :=
    ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm⟩
  induction d generalizing R with
  | zero => exact (dim_zero R (by simpa using hd)).isDomain
  | succ d ih =>
    obtain ⟨t,ht,-,ha,hreg,eqn⟩ := parameter R d hd
    have : (Ideal.span {t}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp (ih _ eqn)
    obtain ⟨p,hp,le⟩ := Ideal.exists_minimalPrimes_le
      (bot_le : (⊥ : Ideal R) ≤ Ideal.span {t})
    have e : p = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _
        (IsNoetherian.noetherian _) ?_ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      intro y hy
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (le hy)
      exact Ideal.mul_mem_mul ht ((hp.1.1.2 hy).resolve_left (ha p hp))
    exact @IsDomain.of_bot_isPrime _ _ (e ▸ hp.1.1)

/-- Syzygies. -/
inductive Syzygy (A : Type) [CommRing A] :
    ℕ → (M : Type) → [AddCommGroup M] → [Module A M] → Prop
  | zero (M : Type) [AddCommGroup M] [Module A M] : Syzygy A 0 M
  | succ {n : ℕ} {M F N : Type}
    [AddCommGroup M] [AddCommGroup F] [AddCommGroup N]
    [Module A M] [Module A F] [Module A N] [Module.Free A F]
    (i : M →ₗ[A] F) (p : F →ₗ[A] N)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (hN : Syzygy A n N) : Syzygy A (n+1) M

variable {R} {n : ℕ} {M : Type} [AddCommGroup M] [Module R M] {t : R}

private lemma Syzygy.regular (h : Syzygy R (n+1) M) (ht : t ≠ 0) : IsSMulRegular M t := by
  have := domain R
  cases h with
  | succ i _ hi =>
    intro x y hxy
    apply hi
    exact smul_right_injective _ ht (by simpa using congrArg i hxy)

private lemma Syzygy.reduce (h : Syzygy R (n+1) M) (ht : t ≠ 0) :
    Syzygy (R ⧸ Ideal.span {t}) n (QuotSMulTop t M) := by
  induction n generalizing M with
  | zero => exact .zero _
  | succ n ih =>
    cases h with
    | succ i p hi he hp hN =>
      have surj : Function.Surjective (algebraMap R (R ⧸ Ideal.span {t})) :=
        Ideal.Quotient.mk_surjective
      have h0 : Function.Exact (0 : M →ₗ[R] M) i := fun x => by
        simpa [map_eq_zero_iff i hi] using (eq_comm : x = 0 ↔ 0 = x)
      have h0' := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
        h0 he (hN.regular ht)
      rw [map_zero] at h0'
      have hi' : Function.Injective (QuotSMulTop.map t i) :=
        (injective_iff_map_eq_zero _).mpr (fun x hx => by
          obtain ⟨_,rfl⟩ := (h0' x).mp hx
          rfl)
      exact .succ ((QuotSMulTop.map t i).extendScalarsOfSurjective surj)
        ((QuotSMulTop.map t p).extendScalarsOfSurjective surj)
        hi' (QuotSMulTop.map_exact t he hp) (QuotSMulTop.map_surjective t hp) (ih hN)

theorem Syzygy.free (h : Syzygy R n M) [Module.Finite R M]
    (hd : ringKrullDim R = n) : Module.Free R M := by
  induction n generalizing R M with
  | zero =>
    let := (dim_zero R (by simpa using hd)).toField
    infer_instance
  | succ n ih =>
    obtain ⟨t,ht,ht0,-,hreg,eqn⟩ := parameter R n hd
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {t}) (QuotSMulTop t M)
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
    exact (Module.free_quotSMulTop_iff_free R M
      ((jacobson_eq_maximalIdeal _ bot_ne_top).ge ht) (h.regular ht0)).mp
        (ih (h.reduce ht0) eqn)

variable (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]

open scoped TensorProduct

omit [Algebra R S] [Module.Flat R S] in
private lemma stable_step {A B F : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup F]
    [Module S A] [Module S B] [Module S F]
    [Module.Free S F] [Module.Projective S B] [Module.Finite S A]
    (i : A →ₗ[S] F) (p : F →ₗ[S] B) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Function.Surjective p)
    (h : Module.Projective S A → Module.IsStablyFree S A) :
    Module.IsStablyFree S B := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨e,-⟩ := he.splitSurjectiveEquiv hi ⟨s,hs⟩
  have := Module.Free.of_equiv (e.trans (LinearEquiv.prodComm ..))
  have := h (Module.Projective.of_split (LinearMap.inr S B A) (LinearMap.snd ..) rfl)
  obtain ⟨N,a,b,c,d,e'⟩ := Module.IsStablyFree.exist_free_prod S A
  have := Module.Free.of_equiv (LinearEquiv.prodAssoc S B A N)
  exact .of_free_prod S B (A × N)

private lemma stable_aux (m : ℕ) (h : Syzygy R n M) (hd : ringKrullDim R = ↑(n+m))
    [Module.Finite R M] [Module.Projective S (S ⊗[R] M)] :
    Module.IsStablyFree S (S ⊗[R] M) := by
  induction m generalizing n M with
  | zero =>
    have := h.free hd
    infer_instance
  | succ m ih =>
    obtain ⟨_,p,hp⟩ := Module.Finite.exists_fin' R M
    let i := (LinearMap.ker p).subtype
    have hi : Function.Injective i := Subtype.val_injective
    have he : Function.Exact i p := fun x => Subtype.range_coe ▸ Iff.rfl
    exact stable_step S (i.baseChange S) (p.baseChange S)
      (Module.Flat.lTensor_preserves_injective_linearMap (M := S) i hi)
      (Module.Flat.lTensor_exact S he) (LinearMap.lTensor_surjective S hp)
      (fun _ => ih (.succ i p hi he hp h) (by rwa [Nat.succ_add]))

theorem stable (R M : Type) [CommRing R] [IsRegularLocalRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Algebra R S] [Module.Flat R S]
    [Module.Projective S (S ⊗[R] M)] : Module.IsStablyFree S (S ⊗[R] M) :=
  stable_aux S (maximalIdeal R).spanFinrank (.zero _) (by
    rw [zero_add, IsRegularLocalRing.spanFinrank_maximalIdeal])

end

/-! ## Factoriality via the punctured spectrum -/

open scoped TensorProduct
variable (R S : Type) [CommRing R] [CommRing S]

lemma map_equiv [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R) :
    Nonempty (S ⊗[R] I ≃ₗ[S] (I.map (algebraMap R S))) :=
  ⟨((isLocalizedModule_iff_isBaseChange M S (Algebra.idealMap S I)).mp inferInstance).equiv⟩

lemma invertible_height [IsDomain S] [IsNoetherianRing S]
    (loc : ∀ (p : Ideal S) [p.IsMaximal],
      UniqueFactorizationMonoid (Localization.AtPrime p))
    (I : Ideal S) [I.IsPrime] (hI : I.height = 1) : Module.Invertible S I := by
  have : Module.FinitePresentation S I := Module.finitePresentation_of_finite ..
  apply invertible_of_maximal
  intro p hp
  let T := Localization.AtPrime p
  obtain ⟨e⟩ := map_equiv S T p.primeCompl I
  suffices Module.Invertible T (I.map (algebraMap S T)) from .congr e.symm
  by_cases h : I ≤ p
  · have hd : Disjoint (p.primeCompl : Set S) I :=
      Set.disjoint_left.mpr fun _ hx hx' => hx (h hx')
    have := IsLocalization.isPrime_of_isPrime_disjoint _ T I inferInstance hd
    have ht := (IsLocalization.height_map_of_disjoint (S := T) _ I hd).trans hI
    have : UniqueFactorizationMonoid T := loc p
    obtain ⟨⟨x,hx⟩⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ht
    rw [hx] at ht ⊢
    exact .congr (.toSpanNonzeroSingleton T T x (by rintro rfl; simp at ht))
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le _ h]
    exact .congr (Submodule.topEquiv.symm)

lemma ufd_localization [Algebra R S] [IsDomain S] [IsNoetherianRing S] [Module.Flat R S]
    [IsRegularLocalRing R] (M : Submonoid R) [IsLocalization M S]
    (loc : ∀ (p : Ideal S) [p.IsMaximal],
      UniqueFactorizationMonoid (Localization.AtPrime p)) :
    UniqueFactorizationMonoid S := by
  apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
  intro I _ hI
  have := invertible_height S loc I hI
  have e := map_equiv R S M (I.under R)
  rw [IsLocalization.map_under M] at e
  obtain ⟨e⟩ := e
  have := Module.Invertible.congr e.symm
  have := stable S R (I.under R)
  have := Module.IsStablyFree.equiv e
  have := Module.free_of_isStablyFree_of_invertible S I
  exact (Submodule.rank_le_one_iff_isPrincipal _).mp (Module.Invertible.rank_eq_one S I).le

public theorem of_localization [IsRegularRing R] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] : IsRegularRing S := by
  have : IsRegularRing (Localization M) := (isRegularRing_iff).mpr (fun p _ =>
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M p).toRingEquiv)
  exact IsRegularRing.of_ringEquiv (IsLocalization.algEquiv M (Localization M) S).toRingEquiv

variable [IsRegularRing R] [IsLocalRing R]

lemma factor (n : ℕ) (hn : ringKrullDim R ≤ n) : UniqueFactorizationMonoid R := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (R := R)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R = d :=
      ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
    cases d with
    | zero =>
      let := (dim_zero R (by simpa using hd)).toField
      infer_instance
    | succ d =>
      have := domain R
      obtain ⟨t, ht, ht0, -, hreg, -⟩ := parameter R d hd
      have ht' : Prime t := (Ideal.span_singleton_prime ht0).mp
        ((Ideal.Quotient.isDomain_iff_prime _).mp (domain _))
      let M := Submonoid.powers t
      have : IsDomain (Localization M) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ (M := M)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht0))
      have := of_localization R (Localization M) M
      refine (UniqueFactorizationMonoid.iff_localizationAway_of_prime ht').mpr
        (ufd_localization R (Localization M) M ?_)
      intro p hp
      have := of_localization (Localization M) (Localization.AtPrime p) p.primeCompl
      have lt : d < n := by rw [hd] at hn; exact_mod_cast hn
      apply ih d lt
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height (p.comap (algebraMap R _)),
        ← ENat.WithBot.lt_add_one_iff, ← Nat.cast_succ, ← hd]
      refine lt_of_le_of_ne Ideal.height_le_ringKrullDim_of_isPrime (fun e => ?_)
      have hm := Ideal.height_eq_ringKrullDim_iff.mp e
      exact hp.ne_top (p.eq_top_of_isUnit_mem (hm.ge ht)
        (IsLocalization.map_units (Localization M) (⟨t,Submonoid.mem_powers _⟩ : M)))

public theorem factorial : UniqueFactorizationMonoid R :=
  factor R _ (ringKrullDim_le_spanFinrank_maximalIdeal _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Impl
