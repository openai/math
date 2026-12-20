module

public import OAI.AlgebraicGeometry.Resolution.Atlas.CoxSystem
import OAI.RingTheory.CommonField.Denominators
import OAI.RingTheory.CommonField.FiniteGeneration
import OAI.RingTheory.LocalAlgebra.Factorial

/-!
# Coherent pairs indexed by the atlas

For each affine chart, choose finitely many algebra generators (including 1) of its
coordinate ring in the function field.
Form on the atlas the sheaf of their common denominators and its polar. The product
is the unit ideal on the smooth part by unique factorization, and the polar contains
the generators everywhere while it is just the unit ideal on that affine chart.
Together with the marking itself, these pairs provide a `CoxSystem`.
-/

open OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded
namespace PolarIdeal

section Polar

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M : Submodule k K}

/-- The polar: multiply a (possibly fractional) submodule into the algebra. -/
def polar (A : Subalgebra k K) (M : Submodule k K) : Submodule k K :=
  A.toSubmodule / M

theorem mem_polar {x : K} : x ∈ polar A M ↔ ∀ y ∈ M, x * y ∈ A :=
  Submodule.mem_div_iff_forall_mul_mem

theorem mul_polar_le : M * polar A M ≤ A.toSubmodule := by
  rw [mul_comm]
  exact Submodule.le_div_iff_mul_le.mp le_rfl

theorem le_polar_polar : M ≤ polar A (polar A M) :=
  Submodule.le_div_iff_mul_le.mpr mul_polar_le

theorem one_mem_polar : 1 ∈ polar A M ↔ M ≤ A.toSubmodule :=
  Submodule.one_mem_div

theorem polar_le (h : 1 ∈ M) : polar A M ≤ A.toSubmodule := by
  intro x hx
  change x ∈ A
  simpa only [mul_one] using mem_polar.mp hx 1 h

theorem mem_of_relPrime [UniqueFactorizationMonoid A]
    {r s : A} (hrs : IsRelPrime r s) (hr : r ≠ 0)
    {x : K} (hrx : (r : K) * x ∈ A) (hsx : (s : K) * x ∈ A) :
    x ∈ A := by
  have hrsx : (⟨_, hrx⟩ : A) * s = r * ⟨_, hsx⟩ := by
    apply Subtype.ext
    change (r : K) * x * s = r * ((s : K) * x)
    ac_rfl
  obtain ⟨y, hy⟩ := hrs.dvd_of_dvd_mul_right ⟨_, hrsx⟩
  have : x = (y : K) := mul_left_cancel₀ (mt A.coe_eq_zero.mp hr) (congrArg Subtype.val hy)
  rw [this]
  exact y.property

/-- In a UFD a nonzero denominator ideal has a generator. A minimal denominator
divides every other denominator, since a gcd of denominators is a denominator. -/
theorem denominator_dvd [UniqueFactorizationMonoid A]
    (hm : 1 ∈ M) (h : polar A M ≠ 0) :
    ∃ d : A, (d : K) ∈ polar A M ∧ d ≠ 0 ∧
      ∀ y : A, (y : K) ∈ polar A M → d ∣ y := by
  obtain ⟨x, hx, h0⟩ := Submodule.ne_bot_iff _ |>.mp h
  obtain ⟨d, ⟨hd, hd0⟩, min⟩ := wellFounded_dvdNotUnit.has_min
    {d : A | (d : K) ∈ polar A M ∧ d ≠ 0}
    ⟨⟨x, polar_le hm hx⟩, hx, mt A.coe_eq_zero.mpr h0⟩
  refine ⟨d, hd, hd0, ?_⟩
  intro y hy
  obtain ⟨r, s, g, hrs, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors d hd0 y
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hd0
  have hg : (g : K) ∈ polar A M := by
    rw [mem_polar]
    intro z hz
    apply mem_of_relPrime hrs (right_ne_zero_of_mul hd0)
    · rw [← mul_assoc, mul_comm (r : K)]
      exact mem_polar.mp hd z hz
    · rw [← mul_assoc, mul_comm (s : K)]
      exact mem_polar.mp hy z hz
  have hu : IsUnit r := by
    by_contra hnu
    exact min g ⟨hg, hg0⟩ ⟨hg0, r, hnu, rfl⟩
  exact mul_dvd_mul_left g hu.dvd

/-- Here is the product criterion we need locally over the smooth open. -/
theorem one_mem_product [UniqueFactorizationMonoid A]
    (hm : 1 ∈ M) (h : polar A M ≠ 0) :
    1 ∈ polar A M * polar A (polar A M) := by
  obtain ⟨d, hd, hd0, dvd⟩ := denominator_dvd hm h
  have hd0' : (d : K) ≠ 0 := mt A.coe_eq_zero.mp hd0
  rw [← mul_inv_cancel₀ hd0']
  refine Submodule.mul_mem_mul hd (mem_polar.mpr ?_)
  intro y hy
  obtain ⟨z, hz⟩ := dvd ⟨y, polar_le hm hy⟩ hy
  rw [show y = (d : K) * z from congrArg Subtype.val hz, inv_mul_cancel_left₀ hd0']
  exact z.property

theorem stable_polar : Stable A (polar A M) :=
  (stable_self A).div M

theorem polar_extendSpan : polar A (extendSpan A M) = polar A M :=
  (stable_self A).div_extendSpan M

theorem finite_polar [IsNoetherianRing A] (h : M ≠ 0) :
    FinitelyGenerated A (polar A M) :=
  (finitelyGenerated_self A).div h

theorem extendSpan_polar (h : LocalizationOf A B) (hm : FinitelyGenerated A M) :
    extendSpan B (polar A M) = polar B M := by
  apply le_antisymm
  · apply stable_polar.extendSpan_le.mpr
    intro x hx
    exact mem_polar.mpr fun y hy ↦ h.le (mem_polar.mp hx y hy)
  · intro x hx
    obtain ⟨s, hs, hf, hs'⟩ := hm.exists_generators
    have hsub : (x * ·) '' s ⊆ B :=
      Set.image_subset_iff.mpr fun y hy ↦ mem_polar.mp hx _ (hs hy)
    obtain ⟨d, -, hu, hdr⟩ := h.exists_common_denominator (hf.image _) hsub
    apply ((stable_extendSpan ..).unit_mul_mem_iff hu).mp
    apply mem_extendSpan
    rw [← polar_extendSpan, hs', mem_polar]
    intro y hy
    induction hy using ringSpan_induction with
    | mem y hy =>
        rw [mul_assoc]
        exact hdr _ (Set.mem_image_of_mem _ hy)
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ih ih' => rw [mul_add]; exact add_mem ih ih'
    | mul _ hr _ _ ih => rw [mul_left_comm]; exact mul_mem hr ih

theorem ne_zero_mem_one (h : 1 ∈ M) : M ≠ 0 :=
  (Submodule.ne_bot_iff _).mpr ⟨_, h, one_ne_zero⟩

theorem polar_ne [IsFractionRing A K] (hm : FinitelyGenerated A M) :
    polar A M ≠ 0 := by
  have h : LocalizationOf A ⊤ := by
    refine ⟨le_top, fun x _ ↦ ?_⟩
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) x
    refine ⟨(d.val : K), d.val.prop, ⟨trivial, trivial, (IsLocalization.map_units K d).ne_zero⟩, ?_⟩
    rw [mul_comm, show x * (d.val : K) = a from hd]
    exact a.prop
  rw [← extendSpan_ne_zero (A := ⊤), extendSpan_polar h hm]
  exact ne_zero_mem_one (one_mem_polar.mpr (fun _ _ ↦ trivial))

theorem polar_polar_eq (h : 1 ∈ M) (hle : M ≤ A.toSubmodule) :
    polar A (polar A M) = A.toSubmodule := by
  apply le_antisymm (polar_le <| one_mem_polar.mpr hle)
  rw [← extendSpan_one]
  exact stable_polar.extendSpan_le.mpr <| Submodule.one_le.mpr <| le_polar_polar h

theorem unitSpan_pair [IsNoetherianRing A] [IsFractionRing A K]
    [UniqueFactorizationMonoid B] (h : LocalizationOf A B)
    (hm : FinitelyGenerated A M) (h1 : 1 ∈ M) :
    UnitSpan B (polar A M * polar A (polar A M)) := by
  refine unitSpan_iff.mpr ⟨?_, fun _ hx ↦ h.le (mul_polar_le hx)⟩
  rw [extendSpan_mul, extendSpan_polar h hm, extendSpan_polar h (finite_polar (ne_zero_mem_one h1))]
  rw [← polar_extendSpan (M := polar A M), extendSpan_polar h hm]
  apply one_mem_product h1
  rw [← extendSpan_polar h hm, extendSpan_ne_zero]
  exact polar_ne hm

end Polar

/-! ## The atlas construction -/

variable {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  {A : ι → Subalgebra k K} {a : ι → Submodule k K}

theorem polar_compatible (hA : IsBirational A)
    (ha : Compatible A a) (haf : ∀ i, FinitelyGenerated (A i) (a i)) :
    Compatible A (fun i ↦ polar (A i) (a i)) := by
  refine ⟨fun i j ↦ extendSpan_eq_of_localizationOf fun R _ h ↦ ?_⟩
  have hi := (hA.overlap i j).localization R h
  have hj := (hA.overlap j i).localization R (by rw [sup_comm]; exact h)
  have eq : extendSpan R (a i) = extendSpan R (a j) := by
    rw [← extendSpan_trans h.le, ha.agree i j, extendSpan_trans h.le]
  rw [extendSpan_polar hi (haf i), extendSpan_polar hj (haf j), ← polar_extendSpan, eq, polar_extendSpan]

theorem exists_generators (hA : IsBirational A) (j : ι) :
    ∃ V : Submodule k K, 1 ∈ V ∧ V ≤ (A j).toSubmodule ∧
      A j ≤ Algebra.adjoin k (V : Set K) ∧ ∀ i, FinitelyGenerated (A i) V := by
  obtain ⟨s, hs, he⟩ := Subalgebra.fg_def.mp ((A j).fg_iff_finiteType.mpr (hA.finiteType j))
  refine ⟨Submodule.span k (insert 1 s), Submodule.subset_span (Set.mem_insert ..),
    ?_, ?_, fun _ ↦ finitelyGenerated_span _ (hs.insert _)⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, ← he]
    exact ⟨one_mem (Algebra.adjoin k s), Algebra.subset_adjoin⟩
  · exact he.ge.trans (Algebra.adjoin_mono
      (fun _ hx ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hx)))

end PolarIdeal
open PolarIdeal

/-- Existence of a family as in `CoxSystem`. -/
public theorem exists_coxSystem
    {k K ι : Type u} [Field k] [Field K] [Algebra k K] [Fintype ι]
    {A : ι → Subalgebra k K} {a : ι → Submodule k K}
    [PerfectField k] [Fact (ringChar k).Prime] (hA : IsBirational A) (ha : IsMarking A a)
    (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ (J : Type u) (_ : Fintype J) (M : ι → J → Submodule k K) (δ : ι → J),
      CoxSystem A a M δ := by
  choose V hv1 hv hvgen hvf using exists_generators hA
  have finiteType := hA.finiteType
  have fractionRing := hA.fractionRing
  have noeth (i) : IsNoetherianRing (A i) := Algebra.FiniteType.isNoetherianRing k _
  let D i j := polar (A i) (V j)
  let F i j := polar (A i) (D i j)
  let M (i : ι) : Option (ι ⊕ ι) → Submodule k K := fun q ↦ q.elim (a i) (Sum.elim (D i) (F i))
  have prod (i) : (∏ q, M i q) = a i * ∏ j, (D i j * F i j) := by
    rw [Fintype.prod_option, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    rfl
  have fd (j i) : FinitelyGenerated (A i) (D i j) := finite_polar (ne_zero_mem_one (hv1 j))
  have nd (i j) : D i j ≠ 0 := polar_ne (hvf j i)
  have cd (j) : Compatible A (fun i ↦ D i j) :=
    polar_compatible hA (Compatible.const ..) (hvf j)
  refine ⟨_, inferInstance, M, fun i ↦ some (.inr i), {
    ne_zero := ?_
    stable := ?_
    finitelyGenerated := ?_
    compatible := ?_
    prod_le := ?_
    prod_unit := ?_
    diagonal := fun i ↦ polar_polar_eq (hv1 i) (hv i)
    one_mem := fun i _ ↦ le_polar_polar (hv1 i)
    generates_chart := fun i ↦ (hvgen i).trans (Algebra.adjoin_mono fun _ hx _ ↦ le_polar_polar hx)
  }⟩
  · rintro i (_ | j | j)
    · exact ha.ne_zero i
    · exact nd i j
    · exact polar_ne (fd j i)
  · rintro i (_ | j | j)
    · exact ha.stable i
    · exact stable_polar
    · exact stable_polar
  · rintro i (_ | j | j)
    · exact finitelyGenerated_of_le (ha.le i)
    · exact fd j i
    · exact finite_polar (nd i j)
  · rintro (_ | j | j)
    · exact ha.toCompatible
    · exact cd j
    · exact polar_compatible hA (cd j) (fd j)
  · intro i
    rw [prod]
    exact (ha.stable i).mul_le (prod_le_toSubmodule fun _ _ ↦ mul_polar_le)
  · intro i R _ hle hu
    obtain ⟨S, _, h, hd⟩ := exists_localizationOf_dominatedBy hle
    have hus : UnitSpan S (a i) := hd.of_unitSpan (fun _ hx ↦ h.le (ha.le i hx)) hu
    have := h.essFiniteType
    have := factorial_of_formallySmooth k S (hs i S h hus)
    rw [prod]
    exact hu.mul (UnitSpan.prod fun j _ ↦ (unitSpan_pair h (hvf j i) (hv1 j)).extend hd.le)

end OAI.AlgebraicGeometry.Resolution.Atlas
