module

public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! # Triviality of line modules if maximal ideals form a closed subset of Spec -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

variable {R : Type*} [CommRing R]

/-- The maximal ideals are the primes containing I. -/
@[expose] public def CrownIdeal (I : Ideal R) : Prop :=
  ∀ P : Ideal R, P.IsPrime → (I ≤ P ↔ P.IsMaximal)

variable {I : Ideal R}

public lemma CrownIdeal.switch (h : CrownIdeal I) (a : R) :
    ∃ c : R, ∀ P : Ideal R, P.IsMaximal →
      (a ∈ P → c ∈ P) ∧ (a ∉ P → 1 - c ∈ P) := by
  let J := ⨅ (P : Ideal R) (_ : P.IsMaximal) (_ : a ∉ P), P
  let A := Ideal.span ({a} : Set R)
  have jm (x : R) : x ∈ J ↔ ∀ P : Ideal R, P.IsMaximal → a ∉ P → x ∈ P := by
    simp only [J,Ideal.mem_iInf]
  have top : A ⊔ J = ⊤ := by
    by_contra e
    obtain ⟨M,m,l⟩ := Ideal.exists_le_maximal _ e
    let S := M.primeCompl ⊔ Submonoid.powers a
    obtain ⟨P,p,i,d⟩ := I.exists_le_prime_disjoint S (Set.disjoint_left.mpr (by
      intro x i s
      obtain ⟨b,bm,z,⟨n,rfl⟩,rfl⟩ := Submonoid.mem_sup.mp s
      have bj : b ∈ J := by
        apply (jm _).mpr
        intro P p ap
        have v : a^n ∈ P.primeCompl := P.primeCompl.pow_mem ap _
        exact (p.isPrime.mem_or_mem (((h _ p.isPrime).mpr p) i)).resolve_right v
      exact bm ((sup_le_iff.mp l).2 bj)))
    have s1 : M.primeCompl ≤ S := le_sup_left
    have s2 : Submonoid.powers a ≤ S := le_sup_right
    have eq : P = M := ((h _ p).mp i).eq_of_le m.ne_top
      (fun _ u => by_contra fun v => Set.disjoint_left.mp d u (s1 v))
    subst P
    exact Set.disjoint_left.mp d (M.span_singleton_le_iff_mem.mp (sup_le_iff.mp l).1)
      (s2 ⟨1, pow_one _⟩)
  obtain ⟨c,hc,d,hd,e⟩ := Submodule.mem_sup.mp
    (show 1 ∈ A ⊔ J from top.symm ▸ Submodule.mem_top)
  exact ⟨c,fun P p => ⟨fun i => (P.span_singleton_le_iff_mem.mpr i) hc,
    fun i => by rw [← e,add_sub_cancel_left]; exact (jm d).mp hd P p i⟩⟩

variable (M : Type*) [AddCommGroup M] [Module R M]

private lemma test (h : CrownIdeal I) (t : TensorProduct R (Module.Dual R M) M) :
    ∃ f : M →ₗ[R] R, ∀ P : Ideal R, P.IsMaximal → (∀ x, f x ∈ P) →
      contractLeft R M t ∈ P := by
  induction t with
  | tmul f x => exact ⟨f, fun _ _ e => e x⟩
  | add a b i j =>
    obtain ⟨f,hf⟩ := i
    obtain ⟨g,hg⟩ := j
    obtain ⟨c,hc⟩ := h.switch (contractLeft R M a)
    refine ⟨g + c • (f-g), fun P p e => ?_⟩
    change ∀ x, g x + c * (f x - g x) ∈ P at e
    by_cases aP : contractLeft R M a ∈ P
    · rw [map_add]
      refine P.add_mem aP (hg P p fun x => ?_)
      simpa using P.sub_mem (e x) (P.mul_mem_right (f x - g x) ((hc P p).1 aP))
    · exfalso
      refine aP (hf P p fun x => ?_)
      have := P.add_mem (e x) (P.mul_mem_right (f x - g x) ((hc P p).2 aP))
      rwa [add_assoc,← add_mul,add_sub_cancel,one_mul,add_sub_cancel] at this

public theorem CrownIdeal.free (h : CrownIdeal I) [Module.Invertible R M] :
    Nonempty (M ≃ₗ[R] R) := by
  obtain ⟨t,e⟩ := (Module.Invertible.bijective (R := R) (M := M)).2 1
  obtain ⟨f,hf⟩ := test M h t
  refine ⟨LinearEquiv.ofBijective f (Module.Invertible.bijective_of_surjective
    (LinearMap.range_eq_top.mp ?_))⟩
  by_contra l
  obtain ⟨P,p,i⟩ := Ideal.exists_le_maximal _ l
  exact p.ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸ hf P p (fun x => i ⟨x,rfl⟩)))

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

@[expose] public def around (I : Ideal A) : Submonoid A where
  carrier := {a : A | (1 : A) - a ∈ I}
  one_mem' := show (1 : A) - 1 ∈ I by simp
  mul_mem' {a b} ha hb := by
    change 1 - a*b ∈ I
    have e := I.add_mem ha (I.mul_mem_left a hb)
    rwa [mul_sub,mul_one,← add_sub_assoc,sub_add_cancel] at e

variable [Algebra.IsIntegral A B]

public lemma crownIdeal_localization (I : Ideal A)
    (dim : ∀ P : Ideal A, P.IsPrime → I ≤ P → P.IsMaximal)
    (C : Type*) [CommRing C] [Algebra B C]
    [IsLocalization ((around I).map (algebraMap A B)) C] :
    CrownIdeal ((I.map (algebraMap A B)).map (algebraMap B C)) := by
  intro P p
  let S := (around I).map (algebraMap A B)
  let P' := P.under B
  let P'' := P'.under A
  constructor
  · rw [Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap]
    intro l
    have m' : P'.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under _
      (dim P'' inferInstance l)
    obtain ⟨Q,q,e⟩ := P.exists_le_maximal p.ne_top
    have eq : P' = Q.under B := m'.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.comap_mono e)
    rw [← IsLocalization.map_under S C P, show P.under B = _ from eq, IsLocalization.map_under S]
    exact q
  · intro m
    have : I ⊔ P'' ≠ ⊤ := by
      intro e
      obtain ⟨x,hx,y,hy,xy⟩ := Submodule.mem_sup.mp
        (show 1 ∈ I ⊔ P'' from e.symm ▸ Submodule.mem_top)
      have s : algebraMap A B y ∈ S := ⟨y, show 1-y ∈ I by rwa [← xy,add_sub_cancel_right], rfl⟩
      exact p.ne_top (P.eq_top_of_isUnit_mem hy (IsLocalization.map_units C (⟨_,s⟩ : S)))
    obtain ⟨Q,q,l⟩ := Ideal.exists_le_maximal _ this
    obtain ⟨T,g,t,e⟩ := Q.exists_ideal_over_prime_of_isIntegral P' (sup_le_iff.mp l).2
    have dis : Disjoint (S : Set B) T := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,s,rfl⟩ h
      have xq : x ∈ Q := e ▸ h
      have := Q.add_mem ((sup_le_iff.mp l).1 s) xq
      rw [sub_add_cancel] at this
      exact q.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have z := IsLocalization.isPrime_of_isPrime_disjoint S C T t dis
    rw [m.eq_of_le z.ne_top ((IsLocalization.map_under S C P) ▸ Ideal.map_mono g)]
    refine Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr ?_)
    change I ≤ T.under A
    rw [e]
    exact (sup_le_iff.mp l).1

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
