module

public import OAI.AlgebraicTopology.AugmentedComplex.DirectSum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! The Euler characteristic is the stable alternating sum of the dimensions of homology groups. -/

namespace OAI

@[expose] public section

/-!
# Computing Euler characteristic via homology, not triangulation

Internal chain invariant. Well-definedness requires finite-dimensional homology in bounded above
degrees proved alongside. Slots inclusive: tally from `0` through parameter `m`.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedComplex
open LinearMap Filter Function Module
universe u v w w'
variable {k : Type u} [Field k]
variable {A : AugmentedComplex.{u, v} k} {B : AugmentedComplex.{u, w} k} {C : AugmentedComplex.{u, w'} k}
variable {n : ℕ}

structure FiniteHomology (A : AugmentedComplex k) : Prop where
 finite : ∀ n, FiniteDimensional k (A.H n)
 eventually_vanishes : ∀ᶠ n in atTop,A.Vanishes n

def partialEulerSum (A : AugmentedComplex k) : ℕ → ℤ
 | 0 => Module.finrank k (A.H 0)
 | n+1 => partialEulerSum A n+(-1)^(n+1)*(Module.finrank k (A.H (n+1)))

structure HasEulerCharacteristic (A : AugmentedComplex k) (e : ℤ) :
    Prop extends FiniteHomology A where
 eventually_eq : ∀ᶠ n in atTop, A.partialEulerSum n=e

namespace HasEulerCharacteristic
variable {d e g l : ℤ}
lemma partialSum_stabilizes (Q : ∀ i ≥ n+1, A.Vanishes i) :
    ∀ i ≥ n, A.partialEulerSum i = A.partialEulerSum n := by
 intro i hi; induction i, hi using Nat.le_induction with
 | base => rfl
 | succ i hi ih =>
   let _ := vanishes_iff.mp (Q (i+1) (Nat.succ_le_succ hi)); rw [partialEulerSum]; simp [finrank_zero_of_subsingleton, ih]
lemma of_vanishing_above (Q : ∀ i ≥ n+1, A.Vanishes i) (f : ∀ n, FiniteDimensional k (A.H n)) :
    HasEulerCharacteristic A (A.partialEulerSum n) :=
 ⟨⟨f, eventually_atTop.mpr ⟨_, Q⟩⟩, eventually_atTop.mpr ⟨n, partialSum_stabilizes Q⟩⟩
lemma exists_characteristic (h : FiniteHomology A) : ∃ z : ℤ, A.HasEulerCharacteristic z := by
 obtain ⟨i, h'⟩ := eventually_atTop.mp h.eventually_vanishes
 exact ⟨_, of_vanishing_above (n := i) (fun n j => h' n (by omega)) h.finite⟩
lemma unique (p : A.HasEulerCharacteristic d) (q : A.HasEulerCharacteristic e) :
    d = e := by obtain ⟨i, a, b⟩ := (p.eventually_eq.and q.eventually_eq).exists; exact a.symm.trans b

lemma finite_of_equiv (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) (h : FiniteHomology A) :
    FiniteHomology B where
 finite n := by let _ := h.finite n; exact Module.Finite.equiv (Nonempty.some (p _))
 eventually_vanishes := by filter_upwards [h.eventually_vanishes] with n hn; let _ := vanishes_iff.mp hn; exact vanishes_iff.mpr (Nonempty.some (p n)).surjective.subsingleton
lemma partialSum_congr (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) (n) :
    A.partialEulerSum n=B.partialEulerSum n := by
 induction n with | zero => rw [partialEulerSum, partialEulerSum, (Nonempty.some (p _)).finrank_eq] | succ n ih => rw [partialEulerSum, partialEulerSum, (Nonempty.some (p _)).finrank_eq, ih]
lemma transport (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) (h : HasEulerCharacteristic A d) :
    HasEulerCharacteristic B d :=
 ⟨finite_of_equiv p h.toFiniteHomology, h.eventually_eq.mono (fun n hn => (partialSum_congr p n).symm.trans hn)⟩
lemma iff_quasiIso {f : A.Hom B} (q : f.QuasiIso) :
    HasEulerCharacteristic A d ↔ HasEulerCharacteristic B d :=
 ⟨transport (fun n => ⟨f.equiv (q n)⟩), transport (fun n => ⟨(f.equiv (q n)).symm⟩)⟩
lemma of_acyclic (p : ∀ n, A.Vanishes n) : HasEulerCharacteristic A 0 := by
 let f (n) : FiniteDimensional k (A.H n) := by let _ := vanishes_iff.mp (p n); infer_instance
 let _ := vanishes_iff.mp (p 0); exact (show partialEulerSum A 0 = 0 by simp [partialEulerSum, finrank_zero_of_subsingleton]) ▸ of_vanishing_above (n := 0) (fun i _ => p i) f

lemma finite_directSum (p : FiniteHomology A) (q : FiniteHomology B) : FiniteHomology
    (AugmentedComplex.directSum A B) := by
 refine ⟨fun n => ?_, ?_⟩
 · let _ := p.finite n; let _ := q.finite n; exact Module.Finite.equiv (directSum.homologyEquiv A B n).symm
 filter_upwards [p.eventually_vanishes, q.eventually_vanishes] with n hn en
 let _ := vanishes_iff.mp hn; let _ := vanishes_iff.mp en; exact vanishes_iff.mpr (directSum.homologyEquiv _ _ _).injective.subsingleton
lemma directSum (p : HasEulerCharacteristic A d) (q : HasEulerCharacteristic B e) :
    HasEulerCharacteristic (AugmentedComplex.directSum A B) (d+e) := by
 refine ⟨finite_directSum p.toFiniteHomology q.toFiniteHomology, ?_⟩
 have W (n) : (AugmentedComplex.directSum A B).partialEulerSum n = A.partialEulerSum n+B.partialEulerSum n := by
   have w (n : ℕ) : finrank k ((AugmentedComplex.directSum A B).H n) = finrank k (A.H n)+finrank k (B.H n) := by
     let _ := p.finite n; let _ := q.finite n; rw [(directSum.homologyEquiv ..).finrank_eq, Module.finrank_prod]
   induction n with
   | zero => rw [partialEulerSum, partialEulerSum, partialEulerSum, w]; push_cast; abel
   | succ n ih => rw [partialEulerSum, partialEulerSum, partialEulerSum, w, ih]; push_cast; ring
 filter_upwards [p.eventually_eq, q.eventually_eq] with n h u; rw [W, h, u]

variable {f : A.Hom B} {g : B.Hom C}
lemma finiteDimensional_of_exact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
 [Module k X] [Module k Y] [Module k Z] {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (e : Function.Exact f g)
 (a : FiniteDimensional k X) (b : FiniteDimensional k Z) : FiniteDimensional k Y := by
 rw [LinearMap.exact_iff] at e
 have : FiniteDimensional k (LinearMap.ker g) := by rw [e]; infer_instance
 have : FiniteDimensional k (Y ⧸ (LinearMap.ker g)) := Module.Finite.equiv g.quotKerEquivRange.symm
 exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
lemma vanishes_middle {X : AugmentedComplex.{u, v} k} {Y : AugmentedComplex.{u, w} k}
    {Z : AugmentedComplex.{u, w'} k}
 {n m l : ℕ} {f : X.H n →ₗ[k] Y.H m} {g : Y.H m→ₗ[k] Z.H l} (p : Function.Exact f g)
 (x : X.Vanishes n) (z : Z.Vanishes l) : Y.Vanishes m := vanishes_iff_zero.mpr fun y => by
   obtain ⟨a, rfl⟩ := (p y).mp (vanishes_iff_zero.mp z _); rw [vanishes_iff_zero.mp x a, map_zero]

variable (s : ShortExact f g)
include s
lemma finite_left (p : FiniteHomology B) (q : FiniteHomology C) : FiniteHomology A := by
 refine ⟨fun n => finiteDimensional_of_exact s.exact_left (q.finite (n+1)) (p.finite n), ?_⟩
 obtain ⟨a, H⟩ := eventually_atTop.mp q.eventually_vanishes
 filter_upwards [p.eventually_vanishes, eventually_ge_atTop a] with n u e; exact vanishes_middle s.exact_left (H (n+1) (by omega)) u
lemma finite_middle (p : FiniteHomology A) (q : FiniteHomology C) : FiniteHomology B :=
    ⟨fun n => finiteDimensional_of_exact s.exact_middle (p.finite n) (q.finite n), by filter_upwards [p.eventually_vanishes, q.eventually_vanishes] with n h u; exact vanishes_middle s.exact_middle h u⟩
lemma finite_right (p : FiniteHomology A) (q : FiniteHomology B) : FiniteHomology C := by
 refine ⟨?_,?_⟩
 · rintro (_|n); exacts [by let _ := q.finite 0; exact Module.Finite.of_surjective _ s.surjective_degree_zero,
   finiteDimensional_of_exact s.exact_right (q.finite (n+1)) (p.finite n)]
 obtain ⟨a, H⟩ := eventually_atTop.mp p.eventually_vanishes
 filter_upwards [eventually_ge_atTop (a+1), q.eventually_vanishes] with n e u; cases n with | zero => omega | succ n => exact vanishes_middle s.exact_right u (H n (by omega))

lemma partialSum_shortExact (A' : FiniteHomology A) (B' : FiniteHomology B)
    (C' : FiniteHomology C) (n : ℕ) :
    A.partialEulerSum n+C.partialEulerSum n = B.partialEulerSum n+(-1)^n*(finrank k (LinearMap.range (s.δ n))) := by
 let _ := A'.finite; let _ := B'.finite; let _ := C'.finite
 have J (n) : finrank k (A.H n) = finrank k (LinearMap.range (f.homologyMap n))+finrank k (LinearMap.range (s.δ n)) := by rw [← LinearMap.finrank_range_add_finrank_ker (f.homologyMap n), (exact_iff.mp s.exact_left)]
 have K (n) : finrank k (B.H n) = finrank k (LinearMap.range (f.homologyMap n))+finrank k (LinearMap.range (g.homologyMap n)) := by rw [← LinearMap.finrank_range_add_finrank_ker (g.homologyMap n), (exact_iff.mp s.exact_middle), add_comm]
 induction n with
 | zero => rw [partialEulerSum, partialEulerSum, partialEulerSum, J, K, LinearMap.range_eq_top.mpr s.surjective_degree_zero]; simp; abel
 | succ n ih =>
    rw [partialEulerSum, partialEulerSum, partialEulerSum, J, K,← LinearMap.finrank_range_add_finrank_ker (s.δ n), (LinearMap.exact_iff.mp s.exact_right)]; push_cast; ring_nf at ih ⊢; omega
lemma additive (x : HasEulerCharacteristic A d) (y : HasEulerCharacteristic B e)
    (z : HasEulerCharacteristic C l) : d+l = e := by
 obtain ⟨i, a, b, c, P⟩ := (x.eventually_eq.and (y.eventually_eq.and (z.eventually_eq.and x.eventually_vanishes))).exists
 let _ := vanishes_iff.mp P; have V := partialSum_shortExact s x.toFiniteHomology y.toFiniteHomology z.toFiniteHomology i; rwa [a, b, c, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero] at V
lemma middle_of_shortExact (x : HasEulerCharacteristic A d) (y : HasEulerCharacteristic C e) :
    HasEulerCharacteristic B (d+e) := by
 obtain ⟨g, c⟩ := exists_characteristic (finite_middle s x.toFiniteHomology y.toFiniteHomology); exact additive s x c y ▸ c
lemma left_of_shortExact (x : HasEulerCharacteristic B d) (y : HasEulerCharacteristic C e) :
    HasEulerCharacteristic A (d-e) := by
 obtain ⟨g, c⟩ := exists_characteristic (finite_left s x.toFiniteHomology y.toFiniteHomology); exact eq_sub_of_add_eq (additive s c x y) ▸ c
lemma right_of_shortExact (x : HasEulerCharacteristic A d) (y : HasEulerCharacteristic B e) :
    HasEulerCharacteristic C (e-d) := by
 obtain ⟨g, c⟩ := exists_characteristic (finite_right s x.toFiniteHomology y.toFiniteHomology); exact eq_sub_of_add_eq ((add_comm ..).trans (additive s x y c)) ▸ c
-- Recover a factor.Good.
omit s
lemma vanishes_left {n} (D : (AugmentedComplex.directSum A B).Vanishes n) : A.Vanishes n := by
 let _ := vanishes_iff.mp D; exact vanishes_iff.mpr (Function.Injective.subsingleton ( (directSum.homologyEquiv A B n).symm.injective.comp (LinearMap.inl_injective (R := k))))
lemma left_of_directSum (x : HasEulerCharacteristic (AugmentedComplex.directSum A B) d)
    (y : HasEulerCharacteristic B e) : HasEulerCharacteristic A (d-e) := by
 have a : FiniteHomology A := ⟨fun n => ?_, x.eventually_vanishes.mono fun n W => vanishes_left W⟩
 · obtain ⟨z, H⟩ := exists_characteristic a; exact eq_sub_of_add_eq (unique (directSum H y) x) ▸ H
 let _ := x.finite n; let _ := Module.Finite.equiv (directSum.homologyEquiv A B n)
 exact Module.Finite.of_surjective (fst k _ (B.H n)) LinearMap.fst_surjective
end HasEulerCharacteristic
end AlgebraicTopology.AugmentedComplex

end

end

end OAI
