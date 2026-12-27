module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Generic freeness with monomial basis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common



namespace GenericFree

open scoped TensorProduct
open Submodule

variable (R : Type) {A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {n : ℕ} (x : Fin n → A)


def mon (e : Fin n → ℕ) : A := ∏ i, x i ^ e i

lemma mon_add (e f : Fin n → ℕ) : mon x (e + f) = mon x e * mon x f := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

lemma span_mon (hx : Algebra.adjoin R (Set.range x) = ⊤) :
    span R (Set.range (mon x)) = ⊤ := by
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← hx, Algebra.adjoin_eq_span]
  refine span_mono ?_
  intro a h
  change a ∈ Submonoid.closure _ at h
  induction h using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    refine ⟨fun j ↦ if i = j then 1 else 0, ?_⟩
    simp [mon, apply_ite]
  | one => exact ⟨0, by simp [mon]⟩
  | mul a b _ _ ia ib =>
    obtain ⟨e, rfl⟩ := ia
    obtain ⟨f, rfl⟩ := ib
    exact ⟨_, mon_add ..⟩

def lower (e : Fin n → ℕ) : Submodule R A :=
  span R (mon x '' {f | toLex f < toLex e})

def Bad (e : Fin n → ℕ) : Prop := ∃ r : R, r ≠ 0 ∧ r • mon x e ∈ lower R x e


lemma mem_lower_mono {r : R} {e f : Fin n → ℕ} (h : r • mon x e ∈ lower R x e) (hef : e ≤ f) :
    r • mon x f ∈ lower R x f := by
  obtain ⟨g, rfl⟩ := exists_add_of_le hef
  have H : lower R x e ≤ (lower R x (e + g)).comap (LinearMap.mulRight R (mon x g)) := by
    refine span_le.mpr ?_
    rintro _ ⟨d, hd, rfl⟩
    change mon x d * mon x g ∈ lower R x _
    rw [← mon_add]
    refine subset_span ⟨_, ?_, rfl⟩
    exact add_lt_add_left (show toLex d < toLex e from hd) (toLex g)
  rw [mon_add, ← smul_mul_assoc]
  exact H h

lemma independent :
    LinearIndependent R (fun e : {e // ¬Bad R x e} ↦ mon x e.val) := by
  rw [linearIndependent_iff]
  intro l h
  by_contra hl
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image l.support (fun e ↦ toLex e.val)
    (Finsupp.support_nonempty_iff.mpr hl)
  apply e.property
  refine ⟨l e, Finsupp.mem_support_iff.mp he, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ he] at h
  rw [eq_neg_of_add_eq_zero_left h]
  refine neg_mem (Submodule.sum_mem _ ?_)
  intro d hd
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
  apply Submodule.smul_mem
  exact subset_span ⟨_, lt_of_le_of_ne (hmax d hd)
    (fun heq ↦ hne (Subtype.ext (toLex.injective heq))), rfl⟩


lemma uniform [IsDomain R] :
    ∃ r : R, r ≠ 0 ∧ ∀ e, Bad R x e → r • mon x e ∈ lower R x e := by
  let s := {e | Minimal (Bad R x) e}
  have hfin : s.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro e he d hd hne hle
    exact hne (Minimal.eq_of_le hd he.1 hle)
  let := hfin.fintype
  choose r hne hr using fun e : s ↦ e.property.1
  refine ⟨∏ d, r d, Finset.prod_ne_zero_iff.mpr (fun d _ ↦ hne d), fun e he ↦ ?_⟩
  obtain ⟨d, ⟨hd, hle⟩, hmin⟩ := wellFounded_lt.has_min {d | Bad R x d ∧ d ≤ e} ⟨e, he, le_rfl⟩
  have hd' : d ∈ s := ⟨hd, fun f hf hfd ↦ by
    by_contra h
    exact hmin f ⟨hf, hfd.trans hle⟩ (lt_of_le_not_ge hfd h)⟩
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ ⟨d, hd'⟩)
  rw [ha, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (mem_lower_mono R x (hr _) hle)


variable [IsDomain R]

lemma exists_basis_mon (hx : Algebra.adjoin R (Set.range x) = ⊤) :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
      ∃ b : Module.Basis {e // ¬Bad R x e} S (S ⊗[R] A),
        ∀ e, b e = 1 ⊗ₜ mon x e.val := by
  obtain ⟨r, hne, hr⟩ := uniform R x
  refine ⟨r, hne, ?_⟩
  intro S _ _ _
  let f := TensorProduct.mk R S A 1
  refine ⟨Module.Basis.mk ((independent R x).of_isLocalizedModule S (Submonoid.powers r) f) ?_,
    fun e ↦ Module.Basis.mk_apply ..⟩
  set M : Submodule S (S ⊗[R] A) := span S _
  rw [← span_eq_top_of_isLocalizedModule S (Submonoid.powers r) f (span_mon R x hx), span_le]
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
  change f (mon x e) ∈ M
  induction e using (InvImage.wf (toLex (α := Fin n → ℕ)) wellFounded_lt).induction with
  | _ e ih =>
    by_cases he : Bad R x e
    · apply (M.smul_mem_iff_of_isUnit (IsLocalization.Away.algebraMap_isUnit r)).mp
      rw [algebraMap_smul, ← map_smul]
      have H : lower R x e ≤ (M.restrictScalars R).comap f := by
        refine span_le.mpr ?_
        rintro _ ⟨d, hd, rfl⟩
        exact ih d hd
      exact H (hr e he)
    exact subset_span ⟨⟨_, he⟩, rfl⟩

variable [Algebra.FiniteType R A]

omit [IsDomain R] in
lemma exists_fin_generators (M : Submonoid A) (h : Algebra.adjoin R (M : Set A) = ⊤) :
    ∃ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ M) ∧ Algebra.adjoin R (Set.range x) = ⊤ := by
  suffices h : ∃ T : Set A, T.Finite ∧ T ⊆ M ∧ Algebra.adjoin R T = ⊤ by
    obtain ⟨T, hT, hsub, hgen⟩ := h
    have := hT.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
    refine ⟨_, Subtype.val ∘ e.symm, fun i ↦ hsub (e.symm i).property, ?_⟩
    rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_val]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have H := congrArg Subalgebra.toSubmodule h
  rw [Algebra.adjoin_eq_span, M.closure_eq, Algebra.top_toSubmodule] at H
  choose t ht ht' using fun i : s ↦ mem_span_finite_of_mem_span
    (show i.val ∈ span R (M : Set A) by rw [H]; trivial)
  let T := ⋃ i, (t i : Set A)
  have hfin : T.Finite := Set.finite_iUnion fun i ↦ Finset.finite_toSet _
  refine ⟨T, hfin, Set.iUnion_subset ht, ?_⟩
  rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
  intro a ha
  exact Algebra.span_le_adjoin R T (span_mono (Set.subset_iUnion (fun i ↦ (t i : Set A)) ⟨a, ha⟩) (ht' ⟨a, ha⟩))

lemma exists_basis (M : Submonoid A) (h : Algebra.adjoin R (M : Set A) = ⊤) :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
      ∃ (ι : Type) (b : Module.Basis ι S (S ⊗[R] A)),
        ∀ i, ∃ x ∈ M, b i = 1 ⊗ₜ x := by
  obtain ⟨n, y, hmem, hy⟩ := exists_fin_generators R M h
  obtain ⟨r, hr, h⟩ := exists_basis_mon R y hy
  refine ⟨r, hr, fun S _ _ _ ↦ ?_⟩
  obtain ⟨b, hb⟩ := h S
  exact ⟨_, b, fun e ↦ ⟨_, M.prod_mem (fun i _ ↦ M.pow_mem (hmem i) _), hb e⟩⟩

variable (A)

lemma exists_free :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
      Module.Free S (S ⊗[R] A) := by
  obtain ⟨r, hr, h⟩ := exists_basis R (⊤ : Submonoid A) (Algebra.adjoin_univ R A)
  refine ⟨r, hr, fun S _ _ _ ↦ ?_⟩
  obtain ⟨_, b, _⟩ := h S
  exact Module.Free.of_basis b


lemma exists_faithfullyFlat (h : Function.Injective (algebraMap R A)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
      Module.FaithfullyFlat S (S ⊗[R] A) := by
  obtain ⟨r, hr, hfree⟩ := exists_free R A
  refine ⟨r, hr, fun S _ _ _ ↦ ?_⟩
  have := hfree S
  have := (IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr)).nontrivial
  have := IsLocalization.flat S (Submonoid.powers r)
  have := (Algebra.TensorProduct.includeLeft_injective (S := S) (A := S) h).nontrivial
  infer_instance

end GenericFree

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
