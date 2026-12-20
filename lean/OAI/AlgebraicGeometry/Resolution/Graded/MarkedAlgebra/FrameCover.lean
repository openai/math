module

public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Tilt
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.AlgebraicGeometry.Resolution.Graded.Weight.BasisShift
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
import OAI.RingTheory.CommonField.Denominators
import OAI.RingTheory.Frobenius.RegularLocalRing

/-!
# Initial p-basis frames covering the boundary complement

This file proves `MarkedAlgebra.exists_frame_cover_off_boundary`. At each prime avoiding some mark,
use smoothness to choose a p-basis among the homogeneous generators,
on the local ring. Clearing denominators for the Cartier operations
gives a frame; it can also be done homogeneously. The resulting frames
are orthogonal at the weight. For every valuation centered off the boundary, one
such frame in a fixed finite list has denominator of tilted value
equal to its weight.
-/

open OAI.RingTheory
open OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LocalAlgebra

namespace OAI.AlgebraicGeometry.Resolution.Graded

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

-- Any union of principal opens admits a finite subcover.
private theorem thin {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    (s : Set ι) (d : ι → R) :
    ∃ t : Finset ι, (t : Set ι) ⊆ s ∧ ∀ q : Ideal R,
      (∃ i ∈ s, d i ∉ q) → ∃ i ∈ t, d i ∉ q := by
  obtain ⟨r, hr, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Ideal.span (d '' s)))
  obtain ⟨t, ht, hfin, him⟩ := r.finite_toSet.exists_subset_finite_image_eq hr
  refine ⟨hfin.toFinset, by simpa using ht, ?_⟩
  rw [← him] at heq
  intro q
  simpa [Submodule.span_le, Set.not_subset] using (congrArg (¬· ≤ q) heq).mp

variable [PerfectField k] [Fact (ringChar k).Prime]

namespace MarkedAlgebra

variable (s : MarkedAlgebra k K)

private def HomogeneousFrame (f : Simultaneous.CartierFrame s.A) : Prop :=
  (∀ i, s.weight.Homogeneous (f.coord i)) ∧ s.weight.Homogeneous f.denominator ∧
    f.Orthogonal s.weight.valuation

private def frameDenominator (f : Simultaneous.CartierFrame s.A) :
    s.A := ⟨f.denominator, f.denominator_mem⟩

open OAI.RingTheory.CommonField

-- A homogeneous frame regular (denominator invertible) at one point.
private theorem frame_at
    (q : Ideal s.A) [q.IsPrime] (z : s.A) (hz : (z : K) ∈ s.mark) (hq : z ∉ q) :
    ∃ f : Simultaneous.CartierFrame s.A, s.HomogeneousFrame f ∧ s.frameDenominator f ∉ q := by
  let R := primeLocalization s.A q
  have loc := localizationOf_primeLocalization q
  let : Algebra s.A R := inclusionAlgebra loc.le
  have := inclusionAlgebra_tower_right loc.le
  have := loc.essFiniteType
  have := isLocalization_primeLocalization q
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl R K
  have : Algebra.EssFiniteType k K := by
    have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors s.A)
    exact Algebra.EssFiniteType.comp k s.A K
  have : Algebra.FormallySmooth k R := by
    apply s.smoothOff R loc
    apply unitSpan_of_mem_unitIn ?_ (mem_ringSpan s.A hz) ((unitIn_primeLocalization q z).mpr hq)
    exact fun _ h ↦ loc.le ((stable_self s.A).ringSpan_le.mpr (fun _ h ↦ s.mark_mem h) h)

  let p := ringChar k
  have := charP_of_injective_algebraMap (algebraMap k s.A).injective p
  have := charP_of_injective_algebraMap (algebraMap k K).injective p

  -- Choose generator-subtuple giving a p-basis on R, hence on K.
  let gen (z : s.generators) : s.A := ⟨z, s.generator_mem z.prop⟩
  have span : IsPSpanning p gen :=
    Simultaneous.CartierFrame.isPSpanning_of_adjoin (R := k) _ (by
      apply Subalgebra.map_injective (f := s.A.val) Subtype.val_injective
      rw [← Algebra.adjoin_image, ← Set.range_comp]
      simpa [gen, Function.comp_def, Subalgebra.range_val] using s.adjoin_generators)
  obtain ⟨n, σ, hb⟩ := OAI.RingTheory.Frobenius.exists_isPBasis_of_formallySmooth k
    (span.localization q.primeCompl R)
  let y (i : Fin n) := gen (σ i)
  have basis : IsPBasis p (fun i ↦ (y i : K)) :=
    hb.localization (nonZeroDivisors R) K
  have hn : n = (enatTrdeg k K).toNat := by
    simp [enatTrdeg_eq_card (basis.isTranscendenceBasis k)]
  subst n
  have homogeneous (i) : s.weight.Homogeneous (y i) := s.generator_homogeneous (σ i).prop

  -- Clear finitely many Cartier coefficients, those of the generator
  -- p-monomials; this suffices. Then pick a homogeneous component.
  let c := fun j ↦ basis.coeff (pMonomial (p := p) gen (Prod.fst j) : s.A) j.2
  have coeff_mem (f : s.A) (e) : basis.coeff f e ∈ R :=
    hb.map_coeff R.val basis ⟨f, loc.le f.prop⟩ e ▸ (hb.coeff _ _).prop
  obtain ⟨a, ha, ua, ca⟩ := loc.exists_common_denominator (Set.finite_range c)
    (Set.range_subset_iff.mpr fun _ ↦ coeff_mem _ _)
  have clear : Simultaneous.CartierFrame.IsDenominator s.A basis a :=
    Simultaneous.CartierFrame.isDenominator_of_isPSpanning span (fun e i ↦ ca _ ⟨(e, i), rfl⟩)
  obtain ⟨d, hd, hd', hq'⟩ :=
    s.weight.exists_homogeneous_denominator homogeneous clear
      ((unitIn_primeLocalization q ⟨a, ha⟩).mp ua)
  have dne : d ≠ 0 := fun h ↦ hq' (h ▸ q.zero_mem)
  let f : Simultaneous.CartierFrame s.A := {
    coord := fun i ↦ y i
    denominator := d
    coord_mem := fun i ↦ (y i).prop
    denominator_mem := d.prop
    denominator_ne_zero := fun h ↦ dne (Subtype.ext h)
    basis := basis
    isDenominator := hd'
  }
  have horth := s.weight.orthogonalPMonomials_of_homogeneous homogeneous basis.independent
  exact ⟨f, ⟨homogeneous, hd, horth⟩, hq'⟩

/-- Finite homogeneous frame cover: over each point of depth zero some
frame denominator has tilted value equal to its weight. -/
public theorem exists_frame_cover_off_boundary :
    ∃ m : Finset (Simultaneous.CartierFrame s.A),
      (∀ f ∈ m, (∀ i, s.weight.Homogeneous (f.coord i)) ∧
        s.weight.Homogeneous f.denominator ∧ f.Orthogonal s.weight.valuation) ∧
      ∀ x : s.CenteredValuation, x.depth = 0 → ∃ f ∈ m, s.tilt x f.denominator =
        s.weight.valuation f.denominator := by
  have := Algebra.FiniteType.isNoetherianRing k s.A
  obtain ⟨m, hm, cov⟩ := thin {f | s.HomogeneousFrame f} s.frameDenominator
  refine ⟨m, fun _ h ↦ hm h, fun x hx ↦ ?_⟩

  -- The center q of x is outside the boundary.
  let V := x.valuation.toValuation.valuationSubring
  let ι := (algebraMap s.A K).codRestrict V (fun a ↦ x.map_nonpos a.prop)
  let q := (IsLocalRing.maximalIdeal V).comap ι
  have mem (a : s.A) : a ∉ q ↔ x.valuation a = 0 := by
    rw [show a ∈ q ↔ x.valuation a < 0 from Valuation.mem_maximalIdeal_iff K _ (a := ι a)]
    rw [not_lt, ← (x.map_nonpos a.prop).ge_iff_eq]
  obtain ⟨z, hz, he⟩ := x.exists_eq_neg_depth
  have hv : x.valuation z = 0 := by
    rw [x.valuation.eq_value (s.mark_ne_zero hz), he, hx, neg_zero, WithBot.coe_zero]
  obtain ⟨f, hf, hd⟩ := cov q (s.frame_at q ⟨z, s.mark_mem hz⟩ hz ((mem _).mpr hv))
  refine ⟨f, hf, ?_⟩
  have : x.valuation f.denominator = 0 := (mem _).mp hd
  rw [s.tilt_apply, (hm hf).2.1.lead_eq, this, add_zero]

end MarkedAlgebra

end OAI.AlgebraicGeometry.Resolution.Graded
