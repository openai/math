import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.AlgebraicTopology.NatChainComplex

/-!
For finite-dimensional, eventually vanishing homology, the alternating sum of dimensions is additive
in short exact sequences.
-/

/-!
## Computing Euler characteristic via homology, not triangulation

Internal chain invariant.
-/

namespace OAI.AlgebraicTopology.NatChainComplex

noncomputable section

open LinearMap Filter Function Module
universe u v w w'
variable {k : Type u} [Field k]
variable {A : NatChainComplex.{u, v} k} {B : NatChainComplex.{u, w} k}
  {C : NatChainComplex.{u, w'} k}
variable {n : ℕ}

structure FiniteHomology (A : NatChainComplex k) : Prop where
 finite : ∀ n, FiniteDimensional k (A.H n)
 eventually_exactAt : ∀ᶠ n in atTop, A.ExactAt n

def partialEulerChar (A : NatChainComplex k) : ℕ → ℤ
 | 0 => Module.finrank k (A.H 0)
 | n+1 => partialEulerChar A n+(-1)^(n+1)*(Module.finrank k (A.H (n+1)))

structure HasEulerChar (A : NatChainComplex k) (e : ℤ) : Prop extends FiniteHomology A where
 eventually_eq : ∀ᶠ n in atTop, A.partialEulerChar n = e

namespace HasEulerChar
variable {d e g l : ℤ}

lemma partialEulerChar_stable (Q : ∀ i ≥ n+1, A.ExactAt i) :
    ∀ i ≥ n, A.partialEulerChar i = A.partialEulerChar n := by
 intro i hi; induction i, hi using Nat.le_induction with
 | base => rfl
 | succ i hi ih =>
   let _ := exactAt_iff_subsingleton.mp (Q (i+1) (Nat.succ_le_succ hi)); rw [partialEulerChar]; simp [finrank_zero_of_subsingleton, ih]

lemma of_vanishing (Q : ∀ i ≥ n+1, A.ExactAt i) (f : ∀ n, FiniteDimensional k (A.H n)) :
    HasEulerChar A (A.partialEulerChar n) :=
 ⟨⟨f, eventually_atTop.mpr ⟨_, Q⟩⟩, eventually_atTop.mpr ⟨n, partialEulerChar_stable Q⟩⟩

lemma exists_eulerChar (h : FiniteHomology A) : ∃ z : ℤ, A.HasEulerChar z := by
 obtain ⟨i, h'⟩ := eventually_atTop.mp h.eventually_exactAt
 exact ⟨_, of_vanishing (n := i) (fun n j => h' n (by omega)) h.finite⟩

lemma unique (p : A.HasEulerChar d) (q : A.HasEulerChar e) : d = e := by
  obtain ⟨i, a, b⟩ := (p.eventually_eq.and q.eventually_eq).exists; exact a.symm.trans b

lemma finiteHomology_of_equiv (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) (h : FiniteHomology A) :
    FiniteHomology B where
 finite n := by let _ := h.finite n; exact Module.Finite.equiv (Nonempty.some (p _))
 eventually_exactAt := by filter_upwards [h.eventually_exactAt] with n hn; let _ := exactAt_iff_subsingleton.mp hn; exact exactAt_iff_subsingleton.mpr (Nonempty.some (p n)).surjective.subsingleton

lemma partialEulerChar_eq (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) (n) :
    A.partialEulerChar n = B.partialEulerChar n := by
 induction n with | zero => rw [partialEulerChar,partialEulerChar, (Nonempty.some (p _)).finrank_eq] | succ n ih => rw [partialEulerChar,partialEulerChar, (Nonempty.some (p _)).finrank_eq,ih]

lemma transport (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) (h : HasEulerChar A d) : HasEulerChar B d :=
 ⟨finiteHomology_of_equiv p h.toFiniteHomology, h.eventually_eq.mono
     (fun n hn => (partialEulerChar_eq p n).symm.trans hn)⟩

lemma iff_of_quasiIso {f : A.Hom B} (q : f.QuasiIso) : HasEulerChar A d ↔ HasEulerChar B d :=
 ⟨transport (fun n => ⟨f.equiv (q n)⟩), transport (fun n => ⟨(f.equiv (q n)).symm⟩)⟩

lemma of_acyclic (p : ∀ n, A.ExactAt n) : HasEulerChar A 0 := by
 let f (n) : FiniteDimensional k (A.H n) := by let _ := exactAt_iff_subsingleton.mp (p n); infer_instance
 let _ := exactAt_iff_subsingleton.mp (p 0); exact (show partialEulerChar A 0 = 0 by simp [partialEulerChar, finrank_zero_of_subsingleton]) ▸ of_vanishing (n := 0) (fun i _ => p i) f

lemma finiteHomology_biprod (p : FiniteHomology A) (q : FiniteHomology B) :
    FiniteHomology (biprod A B) := by
 refine ⟨fun n => ?_, ?_⟩
 · let _ := p.finite n; let _ := q.finite n; exact Module.Finite.equiv (biprod.homologyEquiv A B n).symm
 filter_upwards [p.eventually_exactAt, q.eventually_exactAt] with n hn en
 let _ := exactAt_iff_subsingleton.mp hn; let _ := exactAt_iff_subsingleton.mp en; exact exactAt_iff_subsingleton.mpr (biprod.homologyEquiv _ _ _).injective.subsingleton

lemma biprod_add (p : HasEulerChar A d) (q : HasEulerChar B e) :
    HasEulerChar (biprod A B) (d+e) := by
 refine ⟨finiteHomology_biprod p.toFiniteHomology q.toFiniteHomology, ?_⟩
 have W (n) : (biprod A B).partialEulerChar n = A.partialEulerChar n+B.partialEulerChar n := by
   have w (n : ℕ) : finrank k ((biprod A B).H n) = finrank k (A.H n)+finrank k (B.H n) := by
     let _ := p.finite n; let _ := q.finite n; rw [(biprod.homologyEquiv ..).finrank_eq, Module.finrank_prod]
   induction n with
   | zero => rw [partialEulerChar,partialEulerChar,partialEulerChar, w]; push_cast; abel
   | succ n ih => rw [partialEulerChar,partialEulerChar,partialEulerChar,w,ih]; push_cast; ring
 filter_upwards [p.eventually_eq, q.eventually_eq] with n h u; rw [W, h, u]

variable {f : A.Hom B} {g : B.Hom C}

private lemma finiteDimensional_of_exact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z]
 [Module k X] [Module k Y] [Module k Z] {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (e : Function.Exact f g)
 (a : FiniteDimensional k X) (b : FiniteDimensional k Z) : FiniteDimensional k Y := by
 rw [LinearMap.exact_iff] at e
 have : FiniteDimensional k (LinearMap.ker g) := by rw [e]; infer_instance
 have : FiniteDimensional k (Y ⧸ (LinearMap.ker g)) := Module.Finite.equiv g.quotKerEquivRange.symm
 exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private lemma exactAt_of_exact {X : NatChainComplex.{u, v} k} {Y : NatChainComplex.{u, w} k}
    {Z : NatChainComplex.{u, w'} k}
 {n m l : ℕ} {f : X.H n →ₗ[k] Y.H m} {g : Y.H m→ₗ[k] Z.H l} (p : Function.Exact f g)
 (x : X.ExactAt n) (z : Z.ExactAt l) : Y.ExactAt m := exactAt_iff_eq_zero.mpr fun y => by
   obtain ⟨a, rfl⟩ := (p y).mp (exactAt_iff_eq_zero.mp z _); rw [exactAt_iff_eq_zero.mp x a, map_zero]

variable (s : ShortExact f g)
include s

lemma finiteHomology_middle (p : FiniteHomology A) (q : FiniteHomology C) : FiniteHomology B :=
  ⟨fun n => finiteDimensional_of_exact s.exact_middle (p.finite n)
      (q.finite
        n), by filter_upwards [p.eventually_exactAt, q.eventually_exactAt] with n h u; exact exactAt_of_exact s.exact_middle h u⟩

lemma finiteHomology_right (p : FiniteHomology A) (q : FiniteHomology B) : FiniteHomology C := by
 refine ⟨?_, ?_⟩
 · rintro (_|n); exacts [by let _ := q.finite 0; exact Module.Finite.of_surjective _ s.surjective_zero,
   finiteDimensional_of_exact s.exact_right (q.finite (n+1)) (p.finite n)]
 obtain ⟨a, H⟩ := eventually_atTop.mp p.eventually_exactAt
 filter_upwards [eventually_ge_atTop (a+1),q.eventually_exactAt] with n e u; cases n with | zero => omega | succ n => exact exactAt_of_exact s.exact_right u (H n (by omega))

private lemma partial_additivity (A' : FiniteHomology A) (B' : FiniteHomology B)
    (C' : FiniteHomology C) (n : ℕ) :
    A.partialEulerChar n+C.partialEulerChar n = B.partialEulerChar n+(-1)^n*(finrank k
        (LinearMap.range (s.δ n))) := by
 let _ := A'.finite; let _ := B'.finite; let _ := C'.finite
 have J (n) : finrank k (A.H n) = finrank k (LinearMap.range (f.homologyMap n))+finrank k (LinearMap.range (s.δ n)) := by rw [← LinearMap.finrank_range_add_finrank_ker (f.homologyMap n), (exact_iff.mp s.exact_left)]
 have K (n) : finrank k (B.H n) = finrank k (LinearMap.range (f.homologyMap n))+finrank k (LinearMap.range (g.homologyMap n)) := by rw [← LinearMap.finrank_range_add_finrank_ker (g.homologyMap n), (exact_iff.mp s.exact_middle),add_comm]
 induction n with
 | zero => rw [partialEulerChar,partialEulerChar,partialEulerChar,J,K, LinearMap.range_eq_top.mpr s.surjective_zero]; simp; abel
 | succ n ih =>
    rw [partialEulerChar, partialEulerChar, partialEulerChar, J, K, ← LinearMap.finrank_range_add_finrank_ker (s.δ n), (LinearMap.exact_iff.mp s.exact_right)]; push_cast; ring_nf at ih ⊢; omega

lemma additive (x : HasEulerChar A d) (y : HasEulerChar B e) (z : HasEulerChar C l) : d+l = e := by
 obtain ⟨i, a, b, c, P⟩ :=
   (x.eventually_eq.and (y.eventually_eq.and (z.eventually_eq.and x.eventually_exactAt))).exists
 let _ := exactAt_iff_subsingleton.mp P; have V := partial_additivity s x.toFiniteHomology y.toFiniteHomology z.toFiniteHomology i; rwa [a, b, c, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero] at V

lemma of_shortExact_middle (x : HasEulerChar A d) (y : HasEulerChar C e) :
    HasEulerChar B (d+e) := by
 obtain ⟨g, c⟩ := exists_eulerChar (finiteHomology_middle s x.toFiniteHomology y.toFiniteHomology); exact additive s x c y ▸ c

lemma of_shortExact_right (x : HasEulerChar A d) (y : HasEulerChar B e) : HasEulerChar C (e-d) := by
 obtain ⟨g, c⟩ := exists_eulerChar (finiteHomology_right s x.toFiniteHomology y.toFiniteHomology); exact eq_sub_of_add_eq ((add_comm ..).trans (additive s x y c)) ▸ c

omit s
lemma exactAt_left_of_biprod {n} (D : (biprod A B).ExactAt n) : A.ExactAt n := by
 let _ := exactAt_iff_subsingleton.mp D; exact exactAt_iff_subsingleton.mpr (Function.Injective.subsingleton ( (biprod.homologyEquiv A B n).symm.injective.comp (LinearMap.inl_injective (R := k))))

lemma of_biprod_left (x : HasEulerChar (biprod A B) d) (y : HasEulerChar B e) :
    HasEulerChar A (d-e) := by
 have a : FiniteHomology A :=
   ⟨fun n => ?_, x.eventually_exactAt.mono fun n W => exactAt_left_of_biprod W⟩
 · obtain ⟨z, H⟩ := exists_eulerChar a; exact eq_sub_of_add_eq (unique (biprod_add H y) x) ▸ H
 let _ := x.finite n; let _ := Module.Finite.equiv (biprod.homologyEquiv A B n)
 exact Module.Finite.of_surjective (fst k _ (B.H n)) LinearMap.fst_surjective

end HasEulerChar

end

end OAI.AlgebraicTopology.NatChainComplex
