module

public import OAI.AlgebraicGeometry.Resolution.Graded.Center.AmplePresentation
public import OAI.AlgebraicGeometry.Resolution.Graded.Presentation
import OAI.AlgebraicGeometry.Blowup.LocalRings
import OAI.AlgebraicGeometry.Resolution.Graded.Center.Blowup
import OAI.AlgebraicGeometry.Resolution.Graded.Center.FrobeniusGenerators
import OAI.RingTheory.CommonField.FiniteGeneration
import OAI.RingTheory.CommonField.Ideal
import OAI.RingTheory.Frobenius.Etale
import OAI.RingTheory.Frobenius.RegularLocalRing
import OAI.RingTheory.Frobenius.Span

/-!
# Regular parameters on the blowup

At each blowup point the ring of invariant monomials satisfies the saturation condition.
Apply the componentwise degree bounds to find generators over its `p`-th powers, including
all nonunit auxiliary coordinates. There are at most as many generators as the transcendence
degree. They form a `p`-basis, giving smoothness. The boundary ideal is a monomial in the
nonunit auxiliary coordinates, which extend to a regular system of parameters.
-/

open OAI.RingTheory
open OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center

open OAI.RingTheory.CommonField

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}

namespace Coordinates.CharacterLift

variable {J T : Type u} [Fintype J] [Fintype T] {F : Coordinates K J T} {s : Set J}
  (g : F.CharacterLift s)

/-- Normalized coordinates, as elements of the ring. -/
@[expose] public def coord (h : F.Saturated s R) (i : J) : R := ⟨g.invariant i, g.invariant_mem h i⟩

variable (h : F.Saturated s R)

public lemma unit_iff (i : J) : IsUnit (g.coord h i) ↔ i ∈ s := by
  rw [← UnitIn.coe_iff, ← g.inv_invariant_mem_iff h]
  exact ⟨fun hi => hi.inv_mem, fun hi => ⟨g.invariant_mem h _, hi, g.invariant_ne_zero _⟩⟩

lemma isPSpanning {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k] [CharP R p]
    {Q : Set J} (hgen : g.Generates p R Q) :
    IsPSpanning p (fun i : Q => g.coord h i) := by
  let x (i : Q) := g.coord h i
  -- Take as test algebra the p-span itself, via the inclusion.
  let S := (pSpan p x).map R.val.toRingHom
  have hpow : ∀ y ∈ R, y ^ p ∈ S :=
    fun y hy => Subring.mem_map.mpr ⟨_, pow_mem_pSpan p x ⟨y, hy⟩, rfl⟩
  have halg (a : k) : algebraMap k K a ∈ S := by
    obtain ⟨b, rfl⟩ := surjective_frobenius k p a
    rw [frobenius_def, map_pow]
    exact hpow _ (R.algebraMap_mem b)
  let U : Subalgebra k K := { S with algebraMap_mem' := halg }
  have hle : U ≤ R := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Subring.mem_map.mp (show y ∈ S from hy)
    exact a.prop
  have hcoord : ∀ i ∈ Q, g.invariant i ∈ U :=
    fun i hi => Subring.mem_map.mpr ⟨_, mem_pSpan_self p x ⟨i, hi⟩, rfl⟩
  intro y
  obtain ⟨a, ha, he⟩ := Subring.mem_map.mp
    (show (y : K) ∈ S from hgen U hle hpow hcoord y.prop)
  rw [← show a = y from Subtype.ext he]
  exact mem_pSpan.mp ha

end Coordinates.CharacterLift

namespace AmplePresentation

open Blowup Cox

variable {s : MarkedAlgebra k K} (c : AmplePresentation s) {x : s.CenteredValuation}

/-- Factor a marked coordinate. -/
lemma factor_marked_coordinate (g : c.coordinates.CharacterLift (c.active x))
    {j : c.presentation.Index}
    {b : c.Axis → ℤ}
    (hb : b ≤ 0) (hj : c.frame.degree j = b) :
    c.presentation.coord j = g.invariant (.inl j) * ∏ t, g.invariant (.inr t) ^ (-b t).toNat := by
  have hw : c.coordinates.weight (Sum.elim (unit j) (-b)) = 0 := by
    rw [weight_elim, unit_dot, hj, add_neg_cancel]
  rw [← laurentMonomial_unit c.presentation.coord j, ← c.monomial_elim _ (-b),
    g.monomial_eq_prod hw, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (laurentMonomial_unit (fun i => g.invariant (.inl i)) j) ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr (hb t))]
  rfl

public lemma boundary_eq_monomial_ideal (hAR : s.A ≤ R) (g : c.coordinates.CharacterLift (c.active x))
    (h : c.coordinates.Saturated (c.active x) R) :
    ∃ e : c.Axis → ℕ, ideal R s.boundary =
      Ideal.span {∏ t, g.coord h (.inr t) ^ e t} := by
  obtain ⟨b, hb, hmark⟩ := c.compatible.marked
  refine ⟨fun t => (-b t).toNat, ?_⟩
  rw [← ideal_principalSpan]
  apply ideal_congr
  change extendSpan R (ringSpan s.A s.mark) = _
  rw [extendSpan_principalSpan le_rfl, extendSpan_ringSpan hAR,
    ← c.presentation.image_mark]
  change _ = principalSpan R (R.val _)
  simp only [map_prod, map_pow]
  change _ = principalSpan R (∏ t, g.invariant (.inr t) ^ (-b t).toNat)
  apply le_antisymm
  · refine (stable_principalSpan ..).ringSpan_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact mem_principalSpan.mpr
      ⟨_, g.invariant_mem h _, (c.factor_marked_coordinate g hb (hmark j hj)).symm⟩
  · refine (stable_ringSpan ..).principalSpan_le.mpr ?_
    obtain ⟨j, hj, hjact⟩ := c.compatible.exists_active x
    rw [← inv_mul_cancel_left₀ (g.invariant_ne_zero (.inl j)) (∏ t, _),
      ← c.factor_marked_coordinate g hb (hmark j hj)]
    exact (stable_ringSpan ..).mul_mem ((g.inv_invariant_mem_iff h _).mpr hjact)
      (mem_ringSpan R ⟨j, hj, rfl⟩)

variable [PerfectField k] [Fact (ringChar k).Prime]

theorem formallySmooth_and_isMonomial [IsLocalRing R] [Algebra.EssFiniteType k R]
    (hb : c.presentation.VectorBounds c.frame) (hAR : s.A ≤ R)
    (h : c.coordinates.Saturated (c.active x) R) :
    Algebra.FormallySmooth k R ∧ IsMonomial (ideal R s.boundary) := by
  classical
  have : CharP R (ringChar k) := charP_of_injective_algebraMap' k _
  obtain ⟨P, hT, hP, hcert⟩ := c.exists_cartierExpansion hb x
  obtain ⟨g, Q, hPQ, hQ, hgen⟩ :=
    Coordinates.exists_frobenius_generators (c.characterLift x) h hcert
  have hcard : (Nat.card Q : ℕ∞) ≤ enatTrdeg k R := calc
    _ ≤ ((enatTrdeg k K).toNat : ℕ∞) := by
      exact_mod_cast (show Nat.card Q ≤ _ from
        Nat.le_of_add_le_add_right (hQ.trans hP))
    _ ≤ enatTrdeg k K := ENat.natCast_toNat_le_self _
    _ = enatTrdeg k s.A := enatTrdeg_of_isFractionRing k s.A K
    _ ≤ _ := enatTrdeg_le_of_injective (Subalgebra.inclusion hAR)
      (Subalgebra.inclusion_injective hAR)
  have hbasis := OAI.RingTheory.Frobenius.isPBasis_of_isPSpanning k (g.isPSpanning h hgen) hcard
  refine ⟨hbasis.formallySmooth k, ?_⟩

  -- Discard the active (unit) auxiliary coordinates from the boundary monomial.
  let act (t : c.Axis) := Sum.inr t ∈ c.active x
  obtain ⟨e, he⟩ := c.boundary_eq_monomial_ideal hAR g h
  have hunit : IsUnit (∏ t : { t // act t }, g.coord h (.inr t) ^ e t) :=
    IsUnit.prod_univ_iff.mpr fun t => IsUnit.pow _ ((g.unit_iff h _).mpr t.prop)
  rw [he, ← Fintype.prod_subtype_mul_prod_subtype act, Ideal.span_singleton_mul_left_unit hunit]

  -- The other auxiliary coordinates are parameters since they are in the p-basis.
  let σ (t : { t // ¬ act t }) : Q := ⟨.inr t, hPQ ⟨hT _, t.prop⟩⟩
  have hσ : Function.Injective σ :=
    fun _ _ h' => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h'))
  have hparams : PartialParameters (fun t : { t // ¬ act t } => g.coord h (.inr t)) :=
    hbasis.partialParameters σ hσ fun t => (g.unit_iff h _).not.mpr t.prop
  exact IsMonomial.of_params hparams _

/-- The ample character cuts out a homogeneous center with the prescribed support.
At each local ring of its blowup, saturation gives smoothness and monomiality. -/
public theorem resolves_boundary [Algebra.EssFiniteType k K] (c : AmplePresentation s)
    (hb : c.presentation.VectorBounds c.frame) :
    s.HasResolvingCenter := by
  obtain ⟨S, hS, hne, hsupp, hbl⟩ := c.exists_saturated_blowup
  refine ⟨S, hS, hne, ⟨hsupp, ?_⟩⟩
  intro R _ hpt
  have : Algebra.EssFiniteType k R := hpt.essFiniteType
    (finitelyGenerated_ringSpan _ S.finite_toSet)
  obtain ⟨x, hsat⟩ := hbl R hpt
  exact c.formallySmooth_and_isMonomial hb hpt.le hsat

end AmplePresentation

end

end OAI.AlgebraicGeometry.Resolution.Graded.Center
