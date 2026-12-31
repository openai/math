module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.GoingDown

import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Height comparisons
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {R S : Type*} [CommRing R] [CommRing S]


private lemma strict (f : R →+* S) (hf : f.IsIntegral) :
    StrictMono (PrimeSpectrum.comap f) := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  intro p q h
  change p.asIdeal.under R < q.asIdeal.under R
  exact Ideal.IsIntegral.under_lt_under h

lemma height_le_comap (f : R →+* S) (hf : f.IsIntegral) (m : Ideal S) (hm : m.IsPrime) :
    m.height ≤ (m.comap f).height := by
  let p : PrimeSpectrum S := ⟨m,hm⟩
  change p.asIdeal.height ≤ (PrimeSpectrum.comap f p).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight,PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono _ (strict f hf) p

variable (R) in
lemma height_eq_under [Algebra R S] [Algebra.IsIntegral R S] [Algebra.HasGoingDown R S]
    (m : Ideal S) (hm : m.IsPrime) :
    m.height = (m.under R).height := by
  let p : PrimeSpectrum S := ⟨m,hm⟩
  change p.asIdeal.height = (PrimeSpectrum.comap (algebraMap R S) p).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight,PrimeSpectrum.height_eq_orderHeight]
  refine Order.height_eq_of_strictMono _ (strict _ Algebra.IsIntegral.isIntegral) ?_ p
  intro a b h
  change b.asIdeal < a.asIdeal.under R at h
  obtain ⟨q,hq,hp,hqp⟩ := Ideal.exists_ideal_lt_liesOver_of_lt a.asIdeal h
  exact ⟨⟨q,hp⟩,hq,PrimeSpectrum.ext hqp.over.symm⟩


private lemma head_min (l : LTSeries (PrimeSpectrum R))
    (h : l.length = l.last.asIdeal.height) :
    l.head.asIdeal ∈ minimalPrimes R := by
  rw [PrimeSpectrum.height_eq_orderHeight] at h
  rw [← Ideal.height_eq_zero_iff, PrimeSpectrum.height_eq_orderHeight]
  simpa [RelSeries.head] using Order.height_eq_index_of_length_eq_height_last h 0

lemma exists_minimal_comap (f : R →+* S) (hf : f.IsIntegral) (m : Ideal S)
    [m.FiniteHeight] (hm : m.IsPrime) (he : m.height = (m.comap f).height) :
    ∃ p ∈ minimalPrimes S, p ≤ m ∧ p.comap f ∈ minimalPrimes R := by
  obtain ⟨l,hl,h⟩ := m.exists_ltSeries_length_eq_height
  refine ⟨l.head.asIdeal, head_min _ (by rw [hl]; exact h), ?_,
    head_min (LTSeries.map l _ (strict f hf)) ?_⟩
  · have : l.head ≤ l.last := LTSeries.head_le_last l
    rwa [hl] at this
  · change l.length = (PrimeSpectrum.comap f l.last).asIdeal.height
    rw [hl,h]
    exact he

lemma injective_of_height [IsDomain R] (f : R →+* S) (hf : f.IsIntegral) (m : Ideal S)
    [m.FiniteHeight] (hm : m.IsPrime) (he : m.height = (m.comap f).height) :
    Function.Injective f := by
  obtain ⟨p,hp,-,hp'⟩ := exists_minimal_comap f hf m hm he
  have : (p.comap f).IsPrime := hp'.1.1
  have hb := Ideal.height_eq_zero_iff_eq_bot.mp (Ideal.height_eq_zero_iff.mpr hp')
  rw [injective_iff_map_eq_zero]
  exact fun a ha => show a ∈ (⊥ : Ideal R) by rw [←hb,Ideal.mem_comap,ha]; exact p.zero_mem


open Ideal.Quotient

private lemma qcomap {p m : Ideal R} (hle : p ≤ m) :
    (m.map (mk p)).comap (mk p) = m := by
  rw [Ideal.comap_map_of_surjective _ mk_surjective]
  exact sup_eq_left.mpr (show RingHom.ker _ ≤ m by rw [Ideal.mk_ker]; exact hle)

lemma height_quotient_le {p m : Ideal R} (hm : m.IsPrime) (hle : p ≤ m) :
    (m.map (mk p)).height ≤ m.height := by
  have hp' : (m.map (mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective mk_surjective (by rwa [Ideal.mk_ker])
  exact (height_le_comap (mk p) (RingHom.isIntegral_of_surjective _ mk_surjective) _ hp').trans_eq
    (congrArg _ (qcomap hle))

lemma exists_minimal_height (m : Ideal R) [m.FiniteHeight] (hm : m.IsPrime) :
    ∃ p ∈ minimalPrimes R, p ≤ m ∧ (m.map (mk p)).height = m.height := by
  obtain ⟨l,hl,h⟩ := m.exists_ltSeries_length_eq_height
  let p := l.head.asIdeal
  have hle : p ≤ m := by
    have : l.head ≤ l.last := LTSeries.head_le_last l
    rwa [hl] at this
  refine ⟨p, head_min _ (by rw [hl]; exact h), hle, le_antisymm (height_quotient_le hm hle) ?_⟩
  let r : LTSeries (PrimeSpectrum (R ⧸ p)) :=
    ⟨l.length, fun i => ⟨(l i).asIdeal.map (mk p), Ideal.map_isPrime_of_surjective
      mk_surjective (by rw [Ideal.mk_ker]; exact LTSeries.head_le l i)⟩, fun i => by
      have hi : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
      change Ideal.map (mk p) _ < Ideal.map (mk p) _
      refine lt_of_le_not_ge (Ideal.map_mono hi.le) (fun he => hi.not_ge ?_)
      have := Ideal.comap_mono (f := mk p) he
      rwa [qcomap (show p ≤ _ from LTSeries.head_le l i.succ),
        qcomap (show p ≤ _ from LTSeries.head_le l i.castSucc)] at this⟩
  have he : r.last.asIdeal = m.map (mk p) := by
    change l.last.asIdeal.map _ = _
    rw [hl]
  rw [←he, PrimeSpectrum.height_eq_orderHeight, ← h]
  exact Order.length_le_height_last (p := r)

end OAI.AlgebraicGeometry.Langlands.Affinoid
