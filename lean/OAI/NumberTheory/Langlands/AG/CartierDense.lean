module

public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.Reduced

import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Cartier divisors via local principality and a dense complement -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

public lemma Near.ideal_mem (p : PrimeSpectrum A) (I : Ideal A) (x : A)
    (h : toAt p x ∈ I.map (toAt p).hom) : Near p (fun f => f x ∈ I.map f.hom) := by
  obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    p.asIdeal.primeCompl (atAlg p) I x).mp h
  refine ⟨s, hs, fun _ f hu => (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_⟩
  simpa only [map_mul] using (Ideal.mem_map_of_mem f.hom hsx)

public lemma Near.ideal_le (p : PrimeSpectrum A) (I J : Ideal A) (hf : I.FG)
    (h : I.map (toAt p).hom ≤ J.map (toAt p).hom) :
    Near p (fun f => I.map f.hom ≤ J.map f.hom) := by
  obtain ⟨s, hs⟩ := hf
  change Ideal.span _ = _ at hs
  subst I
  exact (Near.all fun x : s => Near.ideal_mem p J x.val
    (h (Ideal.mem_map_of_mem _ (Ideal.subset_span x.property)))).mono fun _ hf =>
      Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr fun _ hx => hf ⟨_,hx⟩)

public lemma QIdeal.Principal.near_span {I : QIdeal X} (h : I.Principal) (hf : I.FG)
    (x : X A) (p : PrimeSpectrum A) :
    ∃ t ∈ I.val x, Near p (fun f => I.val (X.map f x) = Ideal.span {f t}) := by
  have h₀ := h (X.map (toAt p) x)
  rw [I.naturality] at h₀
  obtain ⟨g, hg⟩ := h₀.principal
  change _ = Ideal.span {g} at hg
  have hg' : g ∈ (I.val x).map (toAt p).hom :=
    hg ▸ Ideal.subset_span rfl
  obtain ⟨⟨⟨t,ht⟩,u⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    p.asIdeal.primeCompl (atAlg p)).mp hg'
  change g * toAt p u = (toAt p).hom t at e
  have hu : IsUnit (toAt p u) := IsLocalization.map_units (atAlg p) u
  refine ⟨t, ht, (Near.ideal_le p _ (Ideal.span {t}) (hf x) ?_).mono ?_⟩
  · rw [hg, Ideal.map_span, Set.image_singleton, ← e, Ideal.span_singleton_mul_right_unit hu]
  · intro B f hf
    rw [I.naturality]
    rw [Ideal.map_span, Set.image_singleton] at hf
    exact le_antisymm hf ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ht))

open PrimeSpectrum in
public lemma QIdeal.isRegular_dense (I : QIdeal X) (hr : Reduced X) (hd : Dense I.good)
    {x : X A} (hx : IsChart x) {t : A} (e : I.val x ≤ Ideal.span {t}) : IsRegular t := by
  have := hx.isReduced hr
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro a ha
  suffices basicOpen a = ⊥ from ((basicOpen_eq_bot_iff _).mp this).eq_zero
  by_contra hn
  obtain ⟨p,hpa,hp⟩ := (hd.preimage hx.point_isOpenEmbedding.isOpenMap).inter_open_nonempty
    _ (basicOpen a).isOpen ((basicOpen a).ne_bot_iff_nonempty.mp hn)
  have ht : t ∈ p.asIdeal :=
    (p.isPrime.mem_or_mem (ha ▸ p.asIdeal.zero_mem : a * t ∈ p.asIdeal)).resolve_left hpa
  exact (I.mem_good x p).mp hp (e.trans ((Ideal.span_singleton_le_iff_mem _).mpr ht))

public lemma QIdeal.cartier_dense [IsScheme X] {I : QIdeal X} (hr : Reduced X)
    (hf : I.FG) (hp : I.Principal) (hd : Dense I.good) : I.Cartier := by
  intro z
  obtain ⟨A,x,hx,p,rfl⟩ := IsScheme.exists_chart z
  obtain ⟨t,-,ht⟩ := hp.near_span hf x p
  obtain ⟨s,hs,e⟩ := ht.exists_away
  obtain ⟨q,rfl⟩ := exists_primeMap_toAway hs
  exact ⟨_,_,hx.away s,⟨q, point_map ..⟩,_,I.isRegular_dense hr hd (hx.away s) e.le,e⟩

end OAI.NumberTheory.Langlands.AG
