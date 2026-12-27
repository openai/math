module

public import Mathlib.LinearAlgebra.Unimodular
import Mathlib.RingTheory.Ideal.Operations

/-!
# Proportionality of unimodular vectors

Two tuples whose entries generate the unit ideal differ by a unit precisely when
they satisfy $x_i y_j = x_j y_i$ for all $i, j$. In particular, it suffices to test proportionality
after embedding the coefficient semiring into a larger one.

For finite tuples the hypothesis is Mathlib's `Module.IsUnimodular`, by its
basis criterion. For arbitrary index sets we need only the implication from
generating the unit ideal to the existence of a functional taking the value one.
-/

namespace OAI.LinearAlgebra.Unimodular

public section

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

section Module

variable {v w : M}

theorem of_span_apply_eq_top (f : ι → M →ₗ[R] R)
    (h : Ideal.span (Set.range fun i => f i v) = ⊤) : Module.IsUnimodular R v := by
  rw [Module.isUnimodular_iff]
  change (1 : R) ∈ (LinearMap.range (LinearMap.applyₗ v) : Ideal R)
  refine (Ideal.span_le.mpr ?_ :
    Ideal.span (Set.range fun i => f i v) ≤ LinearMap.range (LinearMap.applyₗ v)) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  · rw [h]
    exact Submodule.mem_top

theorem isUnit_of_smul_eq (hw : Module.IsUnimodular R w) {a : R} (h : a • v = w) :
    IsUnit a := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hw
  exact isUnit_iff_exists_inv.mpr ⟨f v, by rwa [← smul_eq_mul, ← map_smul, h]⟩

/-- It suffices to prove proportionality after multiplying by generators of the unit ideal. -/
theorem exists_unit_smul_of_span_eq_top (hw : Module.IsUnimodular R w)
    {s : Set R} (hs : Ideal.span s = ⊤) (h : ∀ a ∈ s, ∃ b : R, b • v = a • w) :
    ∃ u : Rˣ, u • v = w := by
  have t := (R ∙ v).mem_of_span_top_of_smul_mem s hs w fun a =>
    Submodule.mem_span_singleton.mpr (h a a.prop)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp t
  exact ⟨(isUnit_of_smul_eq hw ha).unit, ha⟩

end Module

variable {x y : ι → R}

theorem of_span_range_eq_top (h : Ideal.span (Set.range x) = ⊤) :
    Module.IsUnimodular R x :=
  of_span_apply_eq_top LinearMap.proj h

theorem iff_span_range_eq_top [Finite ι] :
    Module.IsUnimodular R x ↔ Ideal.span (Set.range x) = ⊤ := by
  cases nonempty_fintype ι
  have e : ((Pi.basisFun R ι).repr x : ι → R) = x := by ext; simp
  rw [Module.Basis.isUnimodular_iff_span_repr_eq_top (b := Pi.basisFun R ι), e]

theorem span_range_unit_smul (u : Rˣ) (x : ι → R) :
    Ideal.span (Set.range (u • x)) = Ideal.span (Set.range x) := by
  rw [Ideal.span_range_eq_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun i => Ideal.span_singleton_mul_left_unit u.isUnit (x i)

theorem ne_zero [Nontrivial R] (h : Ideal.span (Set.range x) = ⊤) : x ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp (of_span_range_eq_top h)
  exact zero_ne_one ((map_zero f).symm.trans hf)

theorem exists_unit_smul_iff (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) :
    (∃ u : Rˣ, u • x = y) ↔ ∀ i j, x i * y j = x j * y i := by
  constructor
  · rintro ⟨u, rfl⟩ i j
    change x i * (↑u * x j) = x j * (↑u * x i)
    ac_rfl
  · intro h
    apply exists_unit_smul_of_span_eq_top (of_span_range_eq_top hy) hx
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, funext fun j => (mul_comm ..).trans (h j i)⟩

theorem span_range_comp_eq_top {S : Type*} [CommSemiring S]
    (hx : Ideal.span (Set.range x) = ⊤) (f : R →+* S) :
    Ideal.span (Set.range (f ∘ x)) = ⊤ := by
  rw [Set.range_comp, ← Ideal.map_span, hx, Ideal.map_top]

theorem exists_unit_smul_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (h : ∃ u : Rˣ, u • x = y) : ∃ u : Sˣ, u • (f ∘ x) = f ∘ y := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨Units.map f.toMonoidHom u, funext fun i => (map_mul f (u : R) (x i)).symm⟩

theorem exists_unit_smul_map_iff {S : Type*} [CommSemiring S] (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) {f : R →+* S} (hf : Function.Injective f) :
    (∃ u : Sˣ, u • (f ∘ x) = f ∘ y) ↔ ∃ u : Rˣ, u • x = y := by
  rw [exists_unit_smul_iff hx hy, exists_unit_smul_iff (span_range_comp_eq_top hx f)
    (span_range_comp_eq_top hy f)]
  simp only [Function.comp_apply, ← map_mul, hf.eq_iff]

/-- When does a tuple normalized at $i$ lift from the coefficient semiring? For a tuple
proportional to a unimodular family over the subsemiring, the answer depends only on whether
the corresponding entry of that family is a unit there. -/
theorem exists_lift_iff_isUnit {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) (hx : Ideal.span (Set.range x) = ⊤)
    {y : ι → S} {i : ι} (hy : y i = 1) (h : ∃ u : Sˣ, u • y = f ∘ x) :
    (∃ z : ι → R, f ∘ z = y) ↔ IsUnit (x i) := by
  constructor
  · rintro ⟨z, rfl⟩
    have hi : z i = 1 := hf (hy.trans (map_one f).symm)
    have hz : Ideal.span (Set.range z) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_self : z i ∈ _) (hi.symm ▸ isUnit_one)
    obtain ⟨u, hu⟩ := (exists_unit_smul_map_iff hz hx hf).mp h
    have e : ↑u * z i = x i := congrFun hu i
    rw [← e, hi, mul_one]
    exact u.isUnit
  · intro hi
    obtain ⟨u, hu⟩ := h
    have e : ↑u * y i = f (x i) := congrFun hu i
    rw [hy, mul_one] at e
    choose z hz using fun j => hi.dvd (a := x j)
    refine ⟨z, funext fun j => u.isUnit.mul_left_cancel ?_⟩
    have hj : ↑u * y j = f (x j) := congrFun hu j
    change ↑u * f (z j) = ↑u * y j
    rw [hj, e, hz j, map_mul]

end

end OAI.LinearAlgebra.Unimodular
