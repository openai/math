module

public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Defs

import OAI.AlgebraicGeometry.Langlands.Affinoid.HeightCompare
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateFactorial
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Pure dimension

An affinoid is pure of dimension d iff every irreducible component is.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

variable {σ : Type} [Finite σ]

lemma pure_of_tate [IsDomain A] (f : TateAlg σ K →ₐ[K] A) (hf : f.Finite)
    (hi : Function.Injective f) : PureDim A (Nat.card σ) := by
  let := f.toAlgebra
  have : Module.Finite (TateAlg σ K) A := hf
  have : FaithfulSMul (TateAlg σ K) A := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  intro m hm
  rw [height_eq_under (TateAlg σ K) m hm.isPrime]
  exact pureDim_tate K σ _ (isMaximal_comap f m hm)

variable (K A) in
include K in
lemma exists_pure [IsDomain A] : ∃ d, PureDim A d := by
  obtain ⟨d,f,hf,hi⟩ := normalization K A
  exact ⟨_,pure_of_tate f hf hi⟩

variable (K) in
include K in
lemma exists_maximal_isolating (p) (hp : p ∈ minimalPrimes A) :
    ∃ m : Ideal A, m.IsMaximal ∧ p ≤ m ∧ ∀ q ∈ minimalPrimes A, q ≤ m → q = p := by
  have := isNoetherianRing K A
  have pp : p.IsPrime := hp.1.1
  let S := minimalPrimes A \ {p}
  let : Fintype S := ((minimalPrimes.finite_of_isNoetherianRing A).sdiff).fintype
  have (q : S) : ∃ a ∈ q.val, a ∉ p := by
    by_contra! h
    have hle : q.val ≤ p := fun _ => h _
    exact q.prop.2 (hle.antisymm (hp.2 q.prop.1.1 hle))
  choose a ha hn using this
  obtain ⟨m,hm,hpm,hne⟩ := exists_max_avoiding K p pp (∏ q, a q)
    (show ∏ q, a q ∈ p.primeCompl from p.primeCompl.prod_mem (fun q _ => hn q))
  refine ⟨m,hm,hpm,fun q hq hqm => ?_⟩
  by_contra h
  let i : S := ⟨q,hq,h⟩
  exact hne (m.mem_of_dvd (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (hqm (ha i)))

private lemma maximal_quot {R : Type*} [CommRing R] {m p : Ideal R}
    (hm : m.IsMaximal) (hle : p ≤ m) : (m.map (Ideal.Quotient.mk p)).IsMaximal :=
  .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

variable (K) in
include K in
lemma maximal_height_iff_component (P : ℕ∞ → Prop) :
    (∀ m : Ideal A, m.IsMaximal → P m.height) ↔
      ∀ p ∈ minimalPrimes A, ∀ m : Ideal (A ⧸ p), m.IsMaximal → P m.height := by
  have := isNoetherianRing K A
  constructor
  · intro h p hp n hn
    have pp : p.IsPrime := hp.1.1
    have := isClosed K p
    obtain ⟨d,hd⟩ := exists_pure K (A ⧸ p)
    obtain ⟨m,hm,hle,hiso⟩ := exists_maximal_isolating K p hp
    obtain ⟨q,hq,hqm,he⟩ := exists_minimal_height m hm.isPrime
    obtain rfl := hiso q hq hqm
    rw [hd _ hn, ← hd _ (maximal_quot hm hle), he]
    exact h m hm
  · intro h m hm
    obtain ⟨q,hq,hqm,he⟩ := exists_minimal_height m hm.isPrime
    rw [← he]
    exact h q hq _ (maximal_quot hm hqm)

variable (K) in
include K in
lemma pureDim_iff_component (d) :
    PureDim A d ↔ ∀ p ∈ minimalPrimes A, PureDim (A ⧸ p) d :=
  maximal_height_iff_component K (· = ↑d)

lemma pureDim_finite_domain [IsDomain A] [IsDomain B] (f : A →ₐ[K] B)
    (hf : f.Finite) (hi : Function.Injective f) (d : ℕ) :
    PureDim A d ↔ PureDim B d := by
  obtain ⟨n,g,hg,hj⟩ := normalization K A
  have ha := pure_of_tate g hg hj
  have hb := pure_of_tate (f.comp g) (hf.comp hg) (hi.comp hj)
  exact ⟨fun h => h.unique ha ▸ hb, fun h => h.unique hb ▸ ha⟩

variable {d : ℕ}

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma PureDim.minimal_comap (h : PureDim A d) (h' : PureDim B d)
    (f : A →ₐ[K] B) (hf : f.Finite) (q) (hq : q ∈ minimalPrimes B) :
    q.comap f ∈ minimalPrimes A := by
  have := isNoetherianRing K B
  obtain ⟨m,hm,-,hiso⟩ := exists_maximal_isolating K q hq
  obtain ⟨p,hp,hle,hmin⟩ := exists_minimal_comap f.toRingHom
    (RingHom.IsIntegral.of_finite hf) m hm.isPrime
    ((h' m hm).trans (h _ (isMaximal_comap f m hm)).symm)
  obtain rfl := hiso _ hp hle
  exact hmin

lemma PureDim.of_finite (h : PureDim A d) (f : A →ₐ[K] B) (hf : f.Finite)
    (hh : ∀ q ∈ minimalPrimes B, q.comap f ∈ minimalPrimes A) :
    PureDim B d := by
  rw [pureDim_iff_component K] at h ⊢
  intro q hq
  have := isClosed K q
  have := isClosed K (q.comap f)
  have : q.IsPrime := hq.1.1
  let g := Ideal.quotientMapₐ (I := q.comap f) q f le_rfl
  have hg : g.Finite := by
    refine AlgHom.Finite.of_comp_finite (f := Ideal.Quotient.mkₐ K _) ?_
    rw [show g.comp _ = (Ideal.Quotient.mkₐ K q).comp f by ext; rfl]
    exact (AlgHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hf
  have hi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show f a ∈ q from Ideal.Quotient.eq_zero_iff_mem.mp hx)
  exact (pureDim_finite_domain g hg hi d).mp (h _ (hh _ hq))

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma PureDim.inj [IsDomain A] (h : PureDim A d) (f : A →ₐ[K] B) (hf : f.Finite)
    (m : Ideal B) (hm : m.IsMaximal) (hle : d ≤ m.height) :
    Function.Injective f := by
  have := isNoetherianRing K B
  have he := h _ (isMaximal_comap f m hm)
  have hint : f.toRingHom.IsIntegral := RingHom.IsIntegral.of_finite hf
  exact injective_of_height _ hint m hm.isPrime
    (le_antisymm (height_le_comap _ hint m hm.isPrime) (he ▸ hle))

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma PureDim.injective [IsDomain A] [Nontrivial B] (h : PureDim A d)
    (h' : PureDim B d) (f : A →ₐ[K] B) (hf : f.Finite) :
    Function.Injective f := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  exact h.inj f hf m hm (h' m hm).ge

lemma PureDim.eq_of_injection [IsDomain A] {e} (h : PureDim A d)
    (h' : PureDim B e) (f : A →ₐ[K] B) (hf : f.Finite) (hi : Function.Injective f) : d = e := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨p,-,pp,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal A) (⊥ : Ideal B)
    (fun a ha => show a = 0 from hi (by rw [map_zero]; exact ha))
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le (show ⊥ ≤ p from bot_le)
  have := isClosed K q
  have : q.IsPrime := hq.1.1
  let g := (Ideal.Quotient.mkₐ K q).comp f
  have hg : g.Finite := (AlgHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hf
  have hgi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    change a ∈ (⊥ : Ideal A)
    rw [←hp]
    exact hqp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  exact ((pureDim_finite_domain g hg hgi _).mp h).unique
    ((pureDim_iff_component K _).mp h' _ hq)

variable (K) in
lemma PureDim.normalization [Nontrivial A] (h : PureDim A d) :
    ∃ f : TateAlg (Fin d) K →ₐ[K] A, f.Finite ∧ Function.Injective f := by
  obtain ⟨n,f,hf,hi⟩ := Affinoid.normalization K A
  obtain rfl : n = d := by simpa using (pureDim_tate K _).eq_of_injection h f hf hi
  exact ⟨_,hf,hi⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
