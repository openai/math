/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.PowerSeries.Order
Copyright (c) 2019 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Kenny Lau
-/

module

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.Recurrence

/-!
# The finite generation argument

Use Taylor expansion of the polynomial at (f(X), f(X⁴)).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler

open PowerSeries Filter
open MvPolynomial (aeval pderiv)

variable {F K : Type} [Field F] [Field K]

private lemma taylor {A : Type} [CommRing A] [Algebra K A] (x y q u v : A)
    (p : MvPolynomial (Fin 2) K) :
    ∃ r, aeval ![x + q*u, y + q^2*v] p =
      aeval ![x,y] p + q * (aeval ![x,y] (pderiv 0 p) * u) + q^2 * r := by
  induction p using MvPolynomial.induction_on with
  | C => exact ⟨0, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨r,e⟩ := hp; obtain ⟨s,f⟩ := hp'
    exact ⟨r+s, by simp only [map_add,e,f]; ring⟩
  | mul_X p i hp =>
    obtain ⟨r,e⟩ := hp
    simp only [map_mul,e,MvPolynomial.pderiv_mul,map_add,MvPolynomial.aeval_X]
    fin_cases i
    · exact ⟨r * (x + q*u) + aeval ![x,y] (pderiv 0 p) * u * u,
        by simp; ring⟩
    · refine ⟨r * y + aeval ![x + q*u, y + q^2*v] p * v, ?_⟩
      rw [e]; simp; ring

variable [Algebra K F]
variable {f : F⟦X⟧}

private lemma eval_over {L : Filter (Subring F)} (a : Absorbs K L)
    (p : MvPolynomial (Fin 2) K) :
    ∀ᶠ R in L, ∀ g : F⟦X⟧, Over R g → Over R (aeval ![g,fourth g] p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [a (isAlgebraic_algebraMap c)] with R h g hg
    rw [MvPolynomial.aeval_C, algebraMap_apply]; exact over_C h
  | add _ _ hp hp' =>
    filter_upwards [hp,hp'] with R h h' g hg
    rw [map_add]; exact (h _ hg).add (h' _ hg)
  | mul_X _ i hp =>
    filter_upwards [hp] with R h g hg
    rw [map_mul,MvPolynomial.aeval_X]
    refine (h _ hg).mul ?_
    fin_cases i; exact hg; exact hg.fourth

lemma Absorbs.initial {L : Filter (Subring F)} (a : Absorbs K L) (b : ℕ)
    (h : ∀ n ≤ b, IsAlgebraic K (coeff n f)) :
    ∀ᶠ R in L, ∀ n ≤ b, coeff n f ∈ R :=
  (eventually_all_finite (Set.finite_Iic b)).mpr fun n hn => a (h n hn)

lemma tidy_rolling [CharZero F] [CharZero K]
    (h : Rolling f) (dep : Dep K f (fourth f)) : Tidy K f := by
  obtain ⟨p,e,ne⟩ := (pair _ _ dep (D K) h.fourth).1
  let d := aeval ![f,fourth f] (pderiv 0 p)
  let b := d.order.toNat
  have co := algebraic h dep
  have alg : IsAlgebraic K (lead d) := by
    have hi := eventually_pure.mp (eval_over (absorbs_alg K) (pderiv 0 p)) f
      (fun n => mem_algebraicClosure_iff.mpr (co n))
    exact mem_algebraicClosure_iff.mp (hi b)
  intro L a
  filter_upwards [eval_over a p,a alg.inv,a.initial b (fun n _ => co n)]
    with R ok inv init
  refine force _ ok ne inv b init ?_
  intro n hn u
  obtain ⟨r,hr⟩ := taylor f (fourth f) (X^n) u ((X^n)^2 * fourth u) p
  refine ⟨n * 2,r,show b + _ < _ by omega,?_⟩
  rw [map_add,map_mul,map_pow]
  rw [e,zero_add,show (X^n) ^2 * ((X^n)^2 * fourth u) =
    (fourth X)^n * fourth u by simp [fourth,pow_right_comm X 4 n]; ring, ← pow_mul] at hr
  exact hr

lemma tidy [CharZero F] [CharZero K]
    (dep : Dep K f (fourth f)) {g} (hg : Rolling g) (pair : Dep K f g) :
    Tidy K f := by
  by_cases h : Rolling f
  · exact tidy_rolling h dep
  rw [of_quiet h]
  exact tidy_C (by simpa using alg_quiet h hg pair 0)

/-- Recover f from its leading coefficient and f₄/f. -/
lemma recover (ne : f ≠ 0) (h : IsAlgebraic K (lead f)) {d}
    (eq : d*f = fourth f) (hd : Tidy K d) :
    Tidy K f := by
  have nd : d ≠ 0 := by
    apply left_ne_zero_of_mul (b:=f)
    rw [eq, ← lead_ne, lead_fourth]
    exact lead_ne.mpr ne
  let b := f.order.toNat
  have ord : d.order.toNat + b = 4*b := by
    have e := congrArg (fun g => g.order.toNat) eq
    simpa [order_mul, ENat.toNat_add (order_eq_top.not.mpr nd) (order_eq_top.not.mpr ne),
      fourth] using e
  have ini (n) (hn : n ≤ b) : IsAlgebraic K (coeff n f) := by
    rcases hn.eq_or_lt with rfl|lt
    · exact h
    rw [coeff_of_lt_order_toNat n lt]
    exact isAlgebraic_zero
  intro L a
  filter_upwards [hd a,a (hd.alg d.order.toNat).inv,a.initial b ini] with R m inv init
  refine force (fun g => d*g - fourth g) (fun _ x => (m.mul x).sub x.fourth)
    nd inv b init ?_
  intro n hn u
  refine ⟨4*n,-fourth u,by omega,?_⟩
  rw [mul_add,eq,map_add,map_mul,map_pow,show fourth (X : F⟦X⟧) = X^4 by simp [fourth],
    ← pow_mul]
  ring

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler
