module

public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
public import OAI.NumberTheory.Langlands.AG.Away

/-!
# Zariski locality

`Near p P` says the property P holds near p, i.e. on all affine points
`φ : A ⟶ B` in some neighborhood of p. `ZLocal A P` says this is true
everywhere locally. The property P need not itself be functorial in B.

Main API: `.of_forall`, `.mono`, `.and`, `.bind`, `.base`.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open PrimeSpectrum Topology

lemma isUnit_iff_primes {R : Type*} [CommRing R] {x : R} :
    IsUnit x ↔ ∀ p : PrimeSpectrum R, x ∉ p.asIdeal := by
  refine ⟨fun h p hp => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hp h), fun h => ?_⟩
  rw [← Ideal.span_singleton_eq_top]
  by_contra hx
  obtain ⟨M, hM, e⟩ := Ideal.exists_le_maximal _ hx
  exact h ⟨M, hM.isPrime⟩ (e (Ideal.subset_span rfl))

lemma isUnit_iff_primeMap {φ : A ⟶ B} {s : A} :
    IsUnit (φ s) ↔ ∀ q, primeMap φ q ∈ basicOpen s :=
  isUnit_iff_primes

lemma range_primeMap_toAway (s : A) :
    Set.range (primeMap (toAway s)) = basicOpen s :=
  localization_away_comap_range (AwayAlg s) s

lemma isOpenEmbedding_primeMap_toAway (s : A) :
    IsOpenEmbedding (primeMap (toAway s)) :=
  localization_away_isOpenEmbedding (AwayAlg s) s


variable {p : PrimeSpectrum A} {q : PrimeSpectrum B}
  {P Q : ∀ {B}, (A ⟶ B) → Prop}

lemma exists_primeMap_toAway {s : A} (hs : s ∉ p.asIdeal) :
    ∃ q, primeMap (toAway s) q = p := by
  change p ∈ Set.range _
  rw [range_primeMap_toAway]
  exact hs

namespace Near

lemma of_forall (h : ∀ {B} (φ : A ⟶ B), P φ) : Near p P :=
  ⟨1, p.isPrime.one_notMem, fun _ φ _ => h φ⟩

lemma mono (h : Near p P) (f : ∀ {B} (φ : A ⟶ B), P φ → Q φ) : Near p Q := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun _ φ hφ => f φ (h φ hφ)⟩

lemma base (h : Near p P) (φ : A ⟶ B) (hq : primeMap φ q = p) :
    Near q (fun ψ => P (φ ≫ ψ)) := by
  subst p
  obtain ⟨s, hs, h⟩ := h
  exact ⟨φ s, hs, fun _ ψ hψ => h _ hψ⟩

lemma of_open {U : Set (PrimeSpectrum A)} (hU : IsOpen U) (hp : p ∈ U)
    (h : ∀ {B} (φ : A ⟶ B), (∀ q, primeMap φ q ∈ U) → P φ) :
    Near p P := by
  obtain ⟨_, ⟨s,rfl⟩, hs, e⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  exact ⟨s, hs, fun _ φ hφ => h φ fun q => e (isUnit_iff_primeMap.mp hφ q)⟩


lemma exists_open (h : Near p P) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ {B} (φ : A ⟶ B), (∀ q, primeMap φ q ∈ U) → P φ := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨basicOpen s, (basicOpen s).isOpen, hs, fun φ hφ => h φ (isUnit_iff_primeMap.mpr hφ)⟩

lemma and (h : Near p P) (k : Near p Q) : Near p (fun φ => P φ ∧ Q φ) := by
  obtain ⟨U, hU, hu, h⟩ := h.exists_open
  obtain ⟨V, hV, hv, k⟩ := k.exists_open
  exact of_open (hU.inter hV) ⟨hu,hv⟩ fun φ hφ =>
    ⟨h φ (fun q => (hφ q).1), k φ (fun q => (hφ q).2)⟩

lemma exists_away (h : Near p P) : ∃ s ∉ p.asIdeal, P (toAway s) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, h _ (isUnit_toAway s)⟩

lemma exists_prime (h : Near p P) :
    ∃ (B : _) (φ : A ⟶ B) (q : _), primeMap φ q = p ∧ P φ := by
  obtain ⟨s, hs, h⟩ := h.exists_away
  obtain ⟨q, e⟩ := exists_primeMap_toAway hs
  exact ⟨_, _, q, e, h⟩


lemma of_away {s : A} (hs : s ∉ p.asIdeal)
    (h : ∀ {B} (ψ : AwayAlg s ⟶ B), P (toAway s ≫ ψ)) : Near p P := by
  refine ⟨s, hs, ?_⟩
  intro B φ hφ
  obtain ⟨ψ, rfl⟩ := exists_liftAway s φ hφ
  exact h ψ

lemma of_near_away {s : A} {r} (hr : primeMap (toAway s) r = p)
    (h : Near r (fun ψ => P (toAway s ≫ ψ))) : Near p P := by
  obtain ⟨U, hU, hu, h⟩ := h.exists_open
  have i := isOpenEmbedding_primeMap_toAway s
  refine of_open (i.isOpenMap U hU) ⟨_,hu,hr⟩ ?_
  intro B φ hφ
  have e : IsUnit (φ s) := by
    rw [isUnit_iff_primeMap]
    intro q
    change _ ∈ (basicOpen s : Set (PrimeSpectrum A))
    rw [← range_primeMap_toAway]
    exact Set.image_subset_range _ _ (hφ q)
  obtain ⟨ψ, rfl⟩ := exists_liftAway s φ e
  refine h ψ fun q => ?_
  obtain ⟨t, ht, e⟩ := hφ q
  rwa [← i.injective (show primeMap _ t = primeMap _ (primeMap ψ q) from e)]

lemma bind (h : Near p P) (f : ∀ {B} (φ : A ⟶ B) q, primeMap φ q = p → P φ →
    Near q (fun ψ => Q (φ ≫ ψ))) : Near p Q := by
  obtain ⟨s, hs, h⟩ := h.exists_away
  obtain ⟨r, hr⟩ := exists_primeMap_toAway hs
  exact of_near_away hr (f _ _ hr h)


lemma localRing [IsLocalRing A] (h : Near (IsLocalRing.closedPoint A) P) :
    P (𝟙 A) := by
  obtain ⟨s, hs, h⟩ := h
  exact h _ (IsLocalRing.notMem_maximalIdeal.mp hs)

lemma isOpen (P : ∀ {B}, (A ⟶ B) → Prop) : IsOpen {p | Near p P} := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨U,hU,hu,h⟩ := Near.exists_open hp
  exact ⟨U, fun _ hq => of_open hU hq h, hU, hu⟩

end Near

namespace ZLocal

lemma of_forall (h : ∀ {B} (φ : A ⟶ B), P φ) : ZLocal A P :=
  fun _ => .of_forall h

lemma mono (h : ZLocal A P) (f : ∀ {B} (φ : A ⟶ B), P φ → Q φ) : ZLocal A Q :=
  fun p => (h p).mono f

lemma base (h : ZLocal A P) (φ : A ⟶ B) : ZLocal B (fun ψ => P (φ ≫ ψ)) :=
  fun _ => (h _).base φ rfl

lemma and (h : ZLocal A P) (k : ZLocal A Q) : ZLocal A (fun φ => P φ ∧ Q φ) :=
  fun p => (h p).and (k p)

lemma bind (h : ZLocal A P) (f : ∀ {B} (φ : A ⟶ B), P φ →
    ZLocal B (fun ψ => Q (φ ≫ ψ))) : ZLocal A Q :=
  fun p => (h p).bind fun φ q _ hφ => f φ hφ q

lemma localRing [IsLocalRing A] (h : ZLocal A P) : P (𝟙 A) :=
  (h _).localRing

end ZLocal


variable {ι : Type*} [Finite ι] {R : ι → ∀ {B}, (A ⟶ B) → Prop}

lemma Near.all (h : ∀ i, Near p (R i)) : Near p (fun φ => ∀ i, R i φ) := by
  have H (s : Set ι) (hs : s.Finite) : Near p (fun φ => ∀ i ∈ s, R i φ) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact .of_forall fun _ _ hi => hi.elim
    | @insert i s _ _ ih =>
      exact ((h i).and ih).mono fun φ hh => Set.forall_mem_insert.2 hh
  exact (H _ Set.finite_univ).mono fun _ h i => h i trivial

lemma ZLocal.all (h : ∀ i, ZLocal A (R i)) : ZLocal A (fun φ => ∀ i, R i φ) :=
  fun p => .all fun i => h i p

end OAI.NumberTheory.Langlands.AG
