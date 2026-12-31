module

import Mathlib.Algebra.CharP.Algebra

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Representations of p-torsion groups

The fixed-vector argument uses trace and a small version of the density theorem.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Module Set Function

universe u
variable {k : Type} [Field k] {Γ : Type} [Group Γ] {V : Type u} [AddCommGroup V] [Module k V]

def orbitSpan (ρ : Γ →* End k V) (v : V) := Submodule.span k (range (ρ · v))

lemma mem_orbitSpan (ρ : Γ →* End k V) (v : V) (g : Γ) :
    ρ g v ∈ orbitSpan ρ v :=
  Submodule.subset_span (mem_range_self g)

lemma self_mem_orbitSpan (ρ : Γ →* End k V) (v : V) : v ∈ orbitSpan ρ v := by
  simpa using mem_orbitSpan ρ v 1

lemma maps_orbitSpan (ρ : Γ →* End k V) (v : V) (g : Γ) :
    MapsTo (ρ g) (orbitSpan ρ v) (orbitSpan ρ v) := by
  change Submodule.span k _ ≤ (orbitSpan ρ v).comap (ρ g)
  rw [Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  exact Submodule.mem_comap.mpr (by simpa [End.mul_apply] using mem_orbitSpan ρ v (g*h))

def orbitRep (ρ : Γ →* End k V) (v : V) : Γ →* End k (orbitSpan ρ v) where
  toFun g := (ρ g).restrict (maps_orbitSpan ρ v g)
  map_one' := by
    ext x
    change ρ 1 x = x.val
    rw [map_one, End.one_apply]
  map_mul' g h := by
    ext x
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul, End.mul_apply]

namespace FixedVector

private def D (ρ : Γ →* End k V) : Submodule k (End k V) :=
  Submodule.span k {x | ∃ g h, x = ρ g - ρ h}

variable {ρ : Γ →* End k V} {A B : End k V}

private lemma diff_mem (ρ : Γ →* End k V) (g h : Γ) : ρ g - ρ h ∈ D ρ :=
  Submodule.subset_span ⟨g, h, rfl⟩

private lemma right_mem (h : A ∈ D ρ) (g : Γ) : A * ρ g ∈ D ρ := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, _, rfl⟩ := h
    rw [sub_mul, ← map_mul, ← map_mul]
    exact diff_mem _ _ _
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

private lemma prod_mem (h : A ∈ D ρ) (h' : B ∈ D ρ) : A * B ∈ D ρ := by
  induction h' using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨_, _, rfl⟩ := h'
    rw [mul_sub]
    exact sub_mem (right_mem h _) (right_mem h _)
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

variable [Nontrivial V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
private lemma trace_zero (p : ℕ) [Fact p.Prime] [CharP k p]
    (ht : ∀ g : Γ, ∃ n : ℕ, g ^ (p ^ n) = 1) (h : A ∈ D ρ) :
    LinearMap.trace k V A = 0 := by
  have : CharP (End k V) p := charP_of_injective_algebraMap
    (algebraMap k (End k V)).injective p
  have e (g) : LinearMap.trace k V (ρ g) = LinearMap.trace k V 1 := by
    obtain ⟨n, hn⟩ := ht g
    have nil : IsNilpotent (ρ g - 1) :=
      ⟨p^n, by rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), ← map_pow,
        hn, map_one, one_pow, sub_self]⟩
    rw [← sub_eq_zero, ← map_sub]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have le : D ρ ≤ LinearMap.ker (LinearMap.trace k V) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, g', rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, e, e, sub_self])
  exact le h

private lemma trivial [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (ht : ∀ g : Γ, ∃ n : ℕ, g ^ (p ^ n) = 1)
    (h : ∀ v : V, v ≠ 0 → orbitSpan ρ v = ⊤) (g : Γ) :
    ρ g = 1 := by
  by_contra hn
  -- Maximize kernel (minimize rank) among nonzero elements in augmentation image.
  obtain ⟨_, ⟨A, ⟨ha, hne⟩, rfl⟩, max⟩ := wellFounded_gt.has_min
    (LinearMap.ker '' {A | A ∈ D ρ ∧ A ≠ 0})
    ⟨_, _, ⟨diff_mem ρ g 1, by simpa [sub_eq_zero]⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, A x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  have scalar (g : Γ) : ∃ c : k, A (ρ g (A x)) = c • A x := by
    have : Nontrivial (LinearMap.range A) := ⟨⟨⟨A x, x, rfl⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩
    let C := A.rangeRestrict.comp ((ρ g).comp (LinearMap.range A).subtype)
    obtain ⟨c, hc⟩ := End.exists_eigenvalue C
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := hc.exists_hasEigenvector
    let B := A * ρ g * A - c • A
    have zero : B = 0 := by
      by_contra hb
      have le : LinearMap.ker A < LinearMap.ker B := by
        constructor
        · intro z hz
          simp [B, End.mul_apply, LinearMap.mem_ker.mp hz]
        · intro hle
          have hby : y ∈ LinearMap.ker B :=
            LinearMap.mem_ker.mpr (show A (ρ g (A y)) - c • A y = 0 from
              sub_eq_zero.mpr (congrArg Subtype.val hy.apply_eq_smul))
          exact hy.2 (Subtype.ext (LinearMap.mem_ker.mp (hle hby)))
      have hd := prod_mem (right_mem ha g) ha
      exact max _ ⟨B, ⟨sub_mem hd (Submodule.smul_mem _ _ ha), hb⟩, rfl⟩ le
    exact ⟨c, LinearMap.congr_fun (sub_eq_zero.mp zero) x⟩
  -- A has rank one.
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one k hx
  let f := φ.comp A
  have span : Submodule.span k (range (ρ · (A x))) = ⊤ := h _ hx
  have e : A = f.smulRight (A x) := by
    apply LinearMap.ext_on span
    rintro _ ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := scalar g
    change _ = φ (A _) • A x
    rw [hc, map_smul, hφ, smul_eq_mul, mul_one]
  apply hne
  apply LinearMap.ext_on span
  rintro _ ⟨g, rfl⟩
  have prod : A * ρ g = (f.comp (ρ g)).smulRight (A x) :=
    congrArg (· * ρ g) e
  have tr := trace_zero p ht (right_mem ha g)
  rw [prod, LinearMap.trace_smulRight] at tr
  have tr' : f (ρ g (A x)) = 0 := tr
  exact (LinearMap.congr_fun e _).trans
    (show f (ρ g (A x)) • A x = 0 from by rw [tr', zero_smul])

lemma fixed [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (ht : ∀ g : Γ, ∃ n : ℕ, g ^ (p ^ n) = 1) (ρ : Γ →* End k V) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  induction he : finrank k V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h : ∀ v : V, v ≠ 0 → orbitSpan ρ v = ⊤
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun g => by rw [trivial p ht h, End.one_apply]⟩
    push Not at h
    obtain ⟨v, hv, hlt⟩ := h
    have : Nontrivial (orbitSpan ρ v) := ⟨⟨⟨_, self_mem_orbitSpan ρ v⟩, 0,
      fun e => hv (congrArg Subtype.val e)⟩⟩
    obtain ⟨w, hw, e⟩ := ih _ (he ▸ Submodule.finrank_lt hlt) (orbitRep ρ v) rfl
    exact ⟨w, fun h => hw (Subtype.ext h), fun g => congrArg Subtype.val (e g)⟩

end FixedVector

private def fixedSpace (ρ : Γ →* End k V) (N : Subgroup Γ) : Submodule k V where
  carrier := {v | ∀ g ∈ N, ρ g v = v}
  zero_mem' := fun g _ => map_zero _
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' c _ hx g hg := by rw [map_smul, hx g hg]

private lemma fixed_avoid [Infinite k] (ρ : Γ →* End k V) (N : Subgroup Γ) (hn : N.Normal)
    [Finite (Γ ⧸ N)] {v} (hv : v ∈ fixedSpace ρ N) (U : Submodule k V) (hu : v ∉ U) :
    ∃ w, (range (ρ · w)).Finite ∧ ∀ g, ρ g w ∉ U := by
  have norm (a : Γ) : ρ (a⁻¹) v ∈ fixedSpace ρ N := by
    intro g hg
    have h := hv _ (hn.conj_mem g hg a)
    calc
      _ = ρ (a⁻¹) (ρ (a * g * a⁻¹) v) := by
        rw [← End.mul_apply, ← map_mul, ← End.mul_apply (ρ _), ← map_mul]
        group
      _ = _ := by rw [h]
  let f (i : Γ ⧸ N) := (ρ i.out).comp (fixedSpace ρ N).subtype
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => U.comap (f i)) (by
    intro i he
    have : (⟨_, norm i.out⟩ : fixedSpace ρ N) ∈ U.comap (f i) := by rw [he]; trivial
    change ρ i.out (ρ (i.out⁻¹) v) ∈ U at this
    rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply] at this
    exact hu this)
  have rep (g : Γ) : ρ g w = f (g : Γ ⧸ N) w := by
    let a := (g : Γ ⧸ N).out
    have he : ρ (a⁻¹ * g) w = (w : V) :=
      w.prop _ (QuotientGroup.eq.mp (Quotient.out_eq (g : Γ ⧸ N)))
    have := congrArg (ρ a) he
    rw [← End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    exact this
  refine ⟨w, (finite_range (fun i => f i w)).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, (rep g).symm⟩),
    fun g => ?_⟩
  rw [rep g]
  exact hw _

lemma fixed_then_avoid [IsAlgClosed k] (ρ : Γ →* End k V)
    (p : ℕ) [Fact p.Prime] [CharP k p] (N : Subgroup Γ) (hn : N.Normal)
    [Finite (Γ ⧸ N)] (ht : ∀ g ∈ N, ∃ n : ℕ, g ^ (p ^ n) = 1)
    {s : V} (hs : s ≠ 0) (hf : (orbitSpan ρ s).FG) :
    ∃ v ∈ orbitSpan ρ s, v ≠ 0 ∧ ∀ U : Submodule k V, v ∉ U →
      ∃ w ∈ orbitSpan ρ s, (range (ρ · w)).Finite ∧ ∀ g, ρ g w ∉ U := by
  let R := orbitRep ρ s
  have : Nontrivial (orbitSpan ρ s) := ⟨⟨⟨_, self_mem_orbitSpan ρ s⟩, 0,
      fun e => hs (congrArg Subtype.val e)⟩⟩
  have := Module.Finite.iff_fg.mpr hf
  obtain ⟨v, hv, e⟩ := FixedVector.fixed p (fun g : N => by
    obtain ⟨n, hn⟩ := ht g g.prop
    exact ⟨n, Subtype.ext hn⟩) (R.comp N.subtype)
  refine ⟨v, v.prop, fun h => hv (Subtype.ext h), fun U hu => ?_⟩
  obtain ⟨w, hw, hh⟩ := fixed_avoid R N hn (v := v) (fun g hg => e ⟨g, hg⟩)
    (U.comap (orbitSpan ρ s).subtype) hu
  refine ⟨w, w.prop, (hw.image Subtype.val).subset ?_, hh⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨_, mem_range_self g, rfl⟩

end OAI.NumberTheory.Langlands.AG
