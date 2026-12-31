module

public import OAI.NumberTheory.Langlands.AG.ValEnv
public import Mathlib.RingTheory.Noetherian.Basic
import OAI.NumberTheory.Langlands.AG.ValEnv.Dominate
import OAI.NumberTheory.Langlands.AG.ValEnv.Extend
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Noetherian rank-one specialization, local case

Any local Noetherian domain embeds locally in a real valuation ring.
We select a blowup chart where the maximal ideal becomes principal,
then center over a minimal prime above that ideal. The principal ideal
theorem guarantees injectivity from nonvanishing on a generator.
-/

open CategoryTheory IsLocalRing

namespace OAI.NumberTheory.Langlands.AG.ValEnv
variable {k : Type} [CommRing k]

private lemma simple_center (R : CommAlgCat.{0} k) [IsDomain R] [IsNoetherianRing R]
    (t : R) (ht : ¬ IsUnit t) (hne : t ≠ 0) :
    ∃ (A : ValEnv k) (f : R ⟶ A.R), Function.Injective f.hom ∧ ¬ IsUnit (f t) := by
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp ht)
  have : p.IsPrime := hp.1.1
  have hh := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  have hm := hp.1.2 (Ideal.subset_span (Set.mem_singleton t))
  let S := Localization.AtPrime p
  let l : R ⟶ CommAlgCat.of k S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)
  have hu := (IsLocalization.AtPrime.to_map_mem_maximal_iff S p t).mpr hm
  have hn : l t ≠ 0 := (IsLocalization.injective S p.primeCompl_le_nonZeroDivisors).ne hne |>.trans_eq
    (map_zero _)
  obtain ⟨A, g, -, hne, hv⟩ := prescribe (A := CommAlgCat.of k S) (t := l t) hu
    (mt isNilpotent_iff_eq_zero.mp hn) zero_lt_one
  let f := l ≫ g
  refine ⟨A, f, ?_, fun h => zero_ne_one ((A.val_isUnit h).symm.trans hv)⟩
  have hlt : RingHom.ker f.hom < p := by
    refine lt_of_le_not_ge ?_ (fun h => A.ι_eq_zero.not.mp hne (h hm))
    intro x hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p x).mp
      (fun h => (h.map g.hom).ne_zero hx)
  rw [injective_iff_map_eq_zero, ← RingHom.ker_eq_bot_iff_eq_zero, ← Ideal.height_eq_zero_iff_eq_bot]
  have : (RingHom.ker f.hom).IsPrime := Ideal.comap_isPrime _ (⊥ : Ideal A.R)
  exact le_antisymm ((ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by
    simpa [add_comm] using (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hh)) zero_le

public lemma center_noetherian {k : Type} [CommRing k] (R : CommAlgCat.{0} k)
    [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] :
    ∃ (A : ValEnv k) (f : R ⟶ A.R), Function.Injective f.hom ∧ IsLocalHom f.hom.toRingHom := by
  let F := FractionRing R
  have hi := IsFractionRing.injective R F
  by_cases hzero : maximalIdeal R = ⊥
  · refine ⟨Calibrate.trivialField F, CommAlgCat.ofHom (IsScalarTower.toAlgHom k R F), hi,
      ⟨fun x hx => ?_⟩⟩
    have hx' : IsUnit (algebraMap R F x) := hx
    by_contra h
    have : x = 0 := hzero.le h
    subst x
    exact hx'.ne_zero (map_zero _)
  obtain ⟨V, hV, hl⟩ := exists_factor_valuationRing (algebraMap R F)
  let f : R →+* V := (algebraMap R F).codRestrict _ hV
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (maximalIdeal R)
  change Ideal.span (s : Set R) = _ at hs
  have he : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    rintro rfl;exact hzero (by rw [← hs, Finset.coe_empty, Ideal.span_empty]))
  obtain ⟨t, ht, ht'⟩ := s.exists_max_image (fun x => V.valuation (f x)) he
  have hm : t ∈ maximalIdeal R := hs.le (Ideal.subset_span ht)
  have hd (x : s) : f t ∣ f x := by
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (ht' x x.property)
    exact ⟨a, (Subtype.ext ha.symm).trans (mul_comm _ _)⟩
  choose a ha using hd
  let := f.toAlgebra
  let S := Algebra.adjoin R (Set.range a)
  have : Algebra.FiniteType R S := S.fg_iff_finiteType.mp (by
    exact ⟨(Set.finite_range a).toFinset, by rw [Set.Finite.coe_toFinset]⟩)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  let g : R ⟶ CommAlgCat.of k S := CommAlgCat.ofHom ⟨algebraMap R S, fun _ => rfl⟩
  have gi : Function.Injective g.hom := fun _ _ h =>
    hi (congrArg (fun x : S => (x.val : F)) h)
  have gmem : maximalIdeal R ≤ Ideal.comap g.hom (Ideal.span {g t}) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    exact Ideal.mem_span_singleton.mpr
      ⟨⟨a ⟨x, hx⟩, Algebra.subset_adjoin (Set.mem_range_self _)⟩, Subtype.ext (ha ⟨x, hx⟩)⟩
  have hn : g t ≠ 0 := by
    intro e
    apply hzero
    rw [e, Ideal.span_singleton_eq_bot.mpr rfl] at gmem
    exact bot_unique fun x hx => gi ((show g.hom x = 0 from gmem hx).trans (map_zero _).symm)
  obtain ⟨A, u, hu, hnu⟩ := simple_center _ (g t) (fun h => hm (hl.1 _ (h.map S.val))) hn
  refine ⟨A, g ≫ u, hu.comp gi, ⟨fun x hx => ?_⟩⟩
  by_contra h
  exact hnu (isUnit_of_dvd_unit (map_dvd u.hom (Ideal.mem_span_singleton.mp (gmem h))) hx)

end OAI.NumberTheory.Langlands.AG.ValEnv
