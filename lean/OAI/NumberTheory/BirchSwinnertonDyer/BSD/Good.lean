module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Good bases and regular functions

For smooth X over a good base:

* All complex points detect all scheme points and all regular functions.
* On any affine chart every function regular throughout it is a chart coordinate.
* No zero divisors for regular germs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate.GoodBase

open Cardinal

variable {R S : Type} [CommRing R] [CommRing S]

-- Adapted from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.extend_emb` (we need only the case of ℚ).
private lemma field_embed (K : Type) [Field K] [CharZero K] (h : #K ≤ #ℂ) :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have e := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    ht (by simp) (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨i⟩ : Nonempty (s ↪ t) := (mk_subtype_le _).trans (h.trans e.le)
  let A := Algebra.adjoin ℚ (Set.range (Subtype.val : s → K))
  let u := hs.1.aevalEquiv.symm.trans (ht.1.comp i i.injective).aevalEquiv
  let j : A →ₐ[ℚ] ℂ := (Subalgebra.val _).comp u.toAlgHom
  let := j.toRingHom.toAlgebra
  have : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (show Function.Injective j from Subtype.val_injective.comp u.injective)
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[A] ℂ).toRingHom⟩

variable (R) [h : GoodBase R]

include h

lemma rat : Nonempty (ℚ →+* R) := by
  obtain ⟨k, _, j, a, _⟩ := h.witness
  have := j.charZero
  exact ⟨a.comp (algebraMap ℚ k)⟩

lemma size : #R ≤ #ℂ := by
  obtain ⟨k, _, j, a, ha⟩ := h.witness
  let := a.toAlgebra
  have : Algebra.Smooth k R := ha
  obtain ⟨n, _, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k R)
  have hc : ℵ₀ ≤ #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum.le
  exact (mk_le_of_surjective hf).trans (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le (mk_le_of_injective j.injective)
      ((lt_aleph0_of_finite _).le.trans hc)) hc))

lemma noeth : IsNoetherianRing R := by
  obtain ⟨k, _, _, a, ha⟩ := h.witness
  let := a.toAlgebra
  have : Algebra.Smooth k R := ha
  exact Algebra.FiniteType.isNoetherianRing k R

lemma reduced : _root_.IsReduced R := by
  obtain ⟨k, _, _, a, ha⟩ := h.witness
  have : Smooth (spMap a) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ha
  exact (affine_isReduced_iff (.of R)).mp (SmoothIntegral.reduced (spMap a))

lemma domain [ConnectedSpace (PrimeSpectrum R)] : IsDomain R := by
  obtain ⟨k, _, _, a, ha⟩ := h.witness
  have : Smooth (spMap a) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ha
  have : ConnectedSpace (Spec (.of R)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  exact (affine_isIntegral_iff (.of R)).mp (SmoothIntegral.integral (spMap a))

variable {R}

/-- Every prime has a complex point (allowing all maps from R). -/
lemma exists_ker (p : Ideal R) [p.IsPrime] : ∃ i : R →+* ℂ, RingHom.ker i = p := by
  let A := R ⧸ p
  let K := FractionRing A
  let q : R →+* K := (algebraMap A K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_injective_ringHom (q.comp (rat R).some).injective
  obtain ⟨j⟩ := field_embed K ((mk_fractionRing A).le.trans (mk_quotient_le.trans (size R)))
  refine ⟨j.comp q, ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero]
  exact (map_eq_zero_iff _ (IsFractionRing.injective A K)).trans Ideal.Quotient.eq_zero_iff_mem

lemma exists_comap (p : PrimeSpectrum R) :
    ∃ i : R →+* ℂ, PrimeSpectrum.comap i (IsLocalRing.closedPoint ℂ) = p := by
  obtain ⟨i, hi⟩ := exists_ker p.asIdeal
  refine ⟨i, PrimeSpectrum.ext ?_⟩
  rw [← hi]
  ext x
  change ¬IsUnit (i x) ↔ i x = 0
  rw [isUnit_iff_ne_zero, not_not]

lemma radical (p : Ideal R) (x : R)
    (hx : ∀ i : R →+* ℂ, (∀ y ∈ p, i y = 0) → i x = 0) :
    x ∈ p.radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro q ⟨hq, _⟩
  obtain ⟨i, rfl⟩ := exists_ker q
  exact hx i (fun _ hy => hq hy)

lemma eq_of_image (x y : R) (hxy : ∀ i : R →+* ℂ, i x = i y) : x = y := by
  have e : x - y ∈ nilradical R := radical ⊥ _ fun i _ => by rw [map_sub, hxy, sub_self]
  have := reduced R
  rw [nilradical_eq_bot_iff.mpr this] at e
  exact sub_eq_zero.mp e

lemma ideal_top (p : Ideal R) (hp : ∀ i : R →+* ℂ, ∃ x ∈ p, i x ≠ 0) : p = ⊤ := by
  by_contra ne
  obtain ⟨q, hq, h⟩ := Ideal.exists_le_maximal p ne
  obtain ⟨i, rfl⟩ := exists_ker q
  obtain ⟨x, hx, hx'⟩ := hp i
  exact hx' (h hx)

end BSD.Plate.GoodBase

namespace BSD.Common.Sch

open BSD.Plate
variable {R : Type} [CommRing R] {X : Sch R} [GoodBase R] [Smooth X.scheme.hom]

lemma AffChart.goodBase (c : X.AffChart) : GoodBase c.S :=
  GoodBase.smooth _ c.smooth

lemma All.surjective_support : Function.Surjective (support (X := X)) := by
  intro p
  obtain ⟨c, q, rfl⟩ := X.exists_affChart p
  have := c.goodBase
  obtain ⟨i, rfl⟩ := GoodBase.exists_comap (R := c.S) q
  refine ⟨c.allPoint i, ?_⟩
  unfold support Sch.support AffChart.allPoint
  rw [probe_map]
  rfl

lemma All.dense_support_preimage {s : Set X.scheme.left} (hs : Dense s) :
    Dense (All.support ⁻¹' s) := by
  rw [dense_iff_inter_open]
  rintro _ ⟨u, hu, rfl⟩ ⟨x, hx⟩
  obtain ⟨p, hp⟩ := dense_iff_inter_open.mp hs u hu ⟨x.support, hx⟩
  obtain ⟨y, rfl⟩ := All.surjective_support p
  exact ⟨y, hp⟩

namespace AffChart
variable (c : X.AffChart)

lemma region_subset_iff (d : X.AffChart) : c.region ⊆ d.region ↔ c ≤ d := by
  refine ⟨?_, region_mono⟩
  intro h p hp
  obtain ⟨x, rfl⟩ := All.surjective_support p
  exact (d.mem_region' x).mp (h ((c.mem_region' x).mpr hp))

lemma support_image : All.support '' c.region = c.opens := by
  rw [show c.region = All.support ⁻¹' c.opens from Set.ext c.mem_region']
  exact Set.image_preimage_eq _ All.surjective_support

lemma isCompact_region : IsCompact c.region := by
  rw [All.inducing_support.isCompact_iff, support_image]
  exact c.isAffineOpen.isCompact

lemma eq_of_value {a b : c.S} (h : Set.EqOn (c.value a) (c.value b) c.region) : a = b := by
  have := c.goodBase
  refine GoodBase.eq_of_image a b fun i => ?_
  simpa only [value_allPoint] using h (c.allPoint_mem i)

lemma dvd_pow_of_value {a b : c.S}
    (h : ∀ x ∈ c.region, c.value b x ≠ 0 → c.value a x ≠ 0) :
    ∃ n : ℕ, a ∣ b ^ n := by
  have := c.goodBase
  have e : b ∈ (Ideal.span {a}).radical := GoodBase.radical _ _ fun i hi => by
    have hh := h _ (c.allPoint_mem i)
    rw [value_allPoint, value_allPoint] at hh
    exact not_not.mp (fun hb => hh hb (hi a (Ideal.subset_span rfl)))
  obtain ⟨n, hn⟩ := e
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

lemma one_of_local (P : c.S → Prop) (zero : P 0)
    (add : ∀ {a b}, P a → P b → P (a + b))
    (smul : ∀ (a) {b}, P b → P (a * b))
    (h : ∀ x ∈ c.region, ∃ a, P a ∧ c.value a x ≠ 0) :
    P 1 := by
  have := c.goodBase
  let I : Ideal c.S := {
    carrier := {a | P a}
    zero_mem' := zero
    add_mem' := add
    smul_mem' := smul
  }
  change 1 ∈ I
  rw [GoodBase.ideal_top I]
  · exact Submodule.mem_top
  intro i
  obtain ⟨a, ha, h'⟩ := h _ (c.allPoint_mem i)
  rw [value_allPoint] at h'
  exact ⟨a, ha, h'⟩

omit [GoodBase R] [Smooth X.scheme.hom] in
lemma value_pow {x} (hx : x ∈ c.region) (a : c.S) (n : ℕ) :
    c.value (a ^ n) x = c.value a x ^ n := by
  rw [c.value_eq hx, c.value_eq hx, map_pow]

omit [GoodBase R] [Smooth X.scheme.hom] in
lemma extend_away (s : c.S) (a : (c.away s).S) :
    ∃ (n : ℕ) (b : c.S), ∀ x ∈ (c.away s).region,
      (c.away s).value a x * c.value s x ^ n = c.value b x := by
  obtain ⟨n, b, e⟩ := IsLocalization.Away.surj s (S := Localization.Away s) a
  rw [← res_away] at e
  refine ⟨n, b, fun x hx => ?_⟩
  rw [← c.value_res (c.away_le s) s hx, ← value_pow _ hx,
    ← Pi.mul_apply, ← value_mul, ← c.value_res (c.away_le s) b hx]
  exact congrArg (fun z => (c.away s).value z x) e

/-- Sections on the whole chart are actual coordinates. -/
lemma exists_value (f : X.All → ℂ) (hf : ∀ x ∈ c.region, AlgAt f x) :
    ∃ a, Set.EqOn f (c.value a) c.region := by
  suffices h : ∃ a, ∀ x ∈ c.region, f x * c.value 1 x = c.value a x by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, fun x hx => by rw [← ha x hx, value_one _ hx, mul_one]⟩
  apply c.one_of_local (fun s => ∃ a, ∀ x ∈ c.region, f x * c.value s x = c.value a x)
  · exact ⟨0, by simp⟩
  · rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun x hx => by rw [value_add, Pi.add_apply, mul_add, ha x hx, hb x hx,
      value_add, Pi.add_apply]⟩
  · rintro s t ⟨a, ha⟩
    exact ⟨s * a, fun x hx => by rw [value_mul, Pi.mul_apply, mul_left_comm, ha x hx, value_mul, Pi.mul_apply]⟩
  intro x hx
  obtain ⟨s, a, hs, ha⟩ := (hf x hx).exists_away c hx
  obtain ⟨n, b, hb⟩ := c.extend_away s a
  exact ⟨s ^ (n + 1), ⟨b * s, fun y hy => by
    rw [value_pow _ hy, pow_succ, ← mul_assoc, value_mul, Pi.mul_apply]
    by_cases h : c.value s y = 0
    · rw [h, mul_zero, mul_zero]
    have hy' := (c.mem_region_away _ _).mpr h
    rw [ha hy', hb y hy']⟩, by
    rw [value_pow _ hx]
    exact pow_ne_zero _ ((c.mem_region_away _ _).mp hs)⟩

lemma exists_away_domain {x : X.All} (hx : x ∈ c.region) :
    ∃ s, x ∈ (c.away s).region ∧ IsDomain (c.away s).S := by
  have := c.goodBase
  have := GoodBase.noeth c.S
  obtain ⟨s, hs, hc⟩ := SmoothIntegral.exists_connected_away
    (PrimeSpectrum.comap (c.lift hx) (IsLocalRing.closedPoint ℂ))
  have : ConnectedSpace (PrimeSpectrum (c.away s).S) := hc
  have := (c.away s).goodBase
  exact ⟨s, (c.contains_away_iff s hx).mpr (not_not.mp hs), GoodBase.domain _⟩

end AffChart

open AffChart

namespace AlgAt
variable {x : X.All} {f g : X.All → ℂ}

/-- No zero divisors in regular germs. -/
lemma or_of_mul (hf : AlgAt f x) (hg : AlgAt g x) (h : f * g =ᶠ[𝓝 x] 0) :
    f =ᶠ[𝓝 x] 0 ∨ g =ᶠ[𝓝 x] 0 := by
  obtain ⟨c, hc, he⟩ := exists_region ((hf.eventually.and hg.eventually).and h)
  obtain ⟨s, hs, _⟩ := c.exists_away_domain hc
  let d := c.away s
  have hcd : d.region ⊆ c.region := region_mono (c.away_le _)
  obtain ⟨a, ha⟩ := d.exists_value f fun y hy => (he y (hcd hy)).1.1
  obtain ⟨b, hb⟩ := d.exists_value g fun y hy => (he y (hcd hy)).1.2
  have e : a * b = 0 := d.eq_of_value fun y hy => by
    rw [value_mul, Pi.mul_apply, ← ha hy, ← hb hy, value_zero]
    exact (he y (hcd hy)).2
  rcases mul_eq_zero.mp e with rfl | rfl
  · rw [value_zero] at ha
    exact .inl ((d.region_mem hs).mono fun _ hy => ha hy)
  · rw [value_zero] at hb
    exact .inr ((d.region_mem hs).mono fun _ hy => hb hy)

/-- Local divisibility up to power from zero loci containment. -/
lemma dvd_pow (hf : AlgAt f x) (hg : AlgAt g x)
    (h : ∀ᶠ y in 𝓝 x, g y ≠ 0 → f y ≠ 0) :
    ∃ (n : ℕ) (a : X.All → ℂ), AlgAt a x ∧ f * a =ᶠ[𝓝 x] g ^ n := by
  obtain ⟨c, hc, he⟩ := exists_region ((hf.eventually.and hg.eventually).and h)
  obtain ⟨a, ha⟩ := c.exists_value f fun y hy => (he y hy).1.1
  obtain ⟨b, hb⟩ := c.exists_value g fun y hy => (he y hy).1.2
  obtain ⟨n, k, hk⟩ := c.dvd_pow_of_value (a := a) (b := b) fun y hy => by
    rw [← ha hy, ← hb hy]
    exact (he y hy).2
  exact ⟨n, _, c.algAt hc k, (c.region_mem hc).mono fun y hy => by
    show f y * c.value k y = g y ^ n
    rw [ha hy, hb hy, ← value_pow _ hy, hk, value_mul, Pi.mul_apply]⟩

end AlgAt

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
