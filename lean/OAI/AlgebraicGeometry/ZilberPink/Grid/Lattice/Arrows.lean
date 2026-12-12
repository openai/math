/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.BoxIntegral.Basic
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Basic

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

variable [M : World] [Arith M] [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {A B C : Wire}
variable {f g : Hom A B} {x x' : b.Obj A} {y y' : b.Obj B}

@[gcongr] lemma size_mono : Monotone (fun x : b.Obj A => size x) := size_strict.monotone

lemma eq_of_size_le (h : x ≤ x') (s : size x' ≤ size x) : x = x' :=
  by_contra fun ne => (size_strict (lt_of_le_of_ne h ne)).not_ge s

lemma size_nonneg (x : b.Obj A) : 0 ≤ size x := size_bot.symm.trans_le (size_mono bot_le)
lemma size_le (x : b.Obj A) : size x ≤ A.mass ρ := (size_mono le_top).trans_eq size_top

lemma size_limited (x : b.Obj A) (h : A.Narrow ρ) : Limited (size x) :=
  Limited.of_le h (size_nonneg x) (size_le x)

lemma push_le : push f x ≤ y ↔ Arr f x y := by rw [← arr_id,push_arr,Hom.id_comp]
lemma le_pull : x ≤ pull f y ↔ Arr f x y := by rw [← arr_id,arr_pull,Hom.comp_id]

lemma adj (f : Hom A B) : GaloisConnection (push (b := b) f) (pull f) :=
  fun _ _ => push_le.trans le_pull.symm

lemma Arr.push_le (h : Arr f x y) : push f x ≤ y := ValuedLattice.push_le.mpr h
lemma Arr.le_pull (h : Arr f x y) : x ≤ pull f y := ValuedLattice.le_pull.mpr h

lemma arr_push (f : Hom A B) (x : b.Obj A) : Arr f x (push f x) := push_le.mp le_rfl
lemma pull_arr (f : Hom A B) (y : b.Obj B) : Arr f (pull f y) y := le_pull.mp le_rfl

lemma Arr.mono_left (h : Arr f x y) (l : x' ≤ x) : Arr f x' y :=
  ValuedLattice.le_pull.mp (l.trans h.le_pull)
lemma Arr.mono_right (h : Arr f x y) (l : y ≤ y') : Arr f x y' :=
  ValuedLattice.push_le.mp (h.push_le.trans l)

lemma Arr.refl (x : b.Obj A) : Arr (.id A) x x := (arr_id ..).mpr le_rfl
@[simp] lemma arr_bot : Arr f ⊥ y := le_pull.mp bot_le
@[simp] lemma arr_top : Arr f x ⊤ := push_le.mp le_top
@[simp] lemma arr_sup : Arr f (x ⊔ x') y ↔ Arr f x y ∧ Arr f x' y := by
  simp only [← le_pull,sup_le_iff]
@[simp] lemma arr_inf : Arr f x (y ⊓ y') ↔ Arr f x y ∧ Arr f x y' := by
  simp only [← push_le,le_inf_iff]
@[simp] lemma arr_neg : Arr (-f) x y ↔ Arr f x y := ⟨fun h => by simpa using h.neg,Arr.neg⟩

lemma Arr.sum {I : Type*} (s : Finset I) (f : I → Hom A B)
    (h : ∀ i ∈ s, Arr (f i) x y) : Arr (∑ i ∈ s, f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

@[gcongr] lemma push_mono (f : Hom A B) : Monotone (push (b := b) f) := (adj f).monotone_l
@[gcongr] lemma pull_mono (f : Hom A B) : Monotone (pull (b := b) f) := (adj f).monotone_u

section
variable (f) (x x') (y y')

lemma le_pull_push : x ≤ pull f (push f x) := (adj f).le_u_l x
lemma push_pull_le : push f (pull f y) ≤ y := (adj f).l_u_le y

lemma push_sup : push f (x ⊔ x') = push f x ⊔ push f x' := (adj f).l_sup
lemma pull_inf : pull f (y ⊓ y') = pull f y ⊓ pull f y' := (adj f).u_inf

@[simp] lemma push_bot : push (b := b) f ⊥ = ⊥ := (adj f).l_bot
@[simp] lemma pull_top : pull (b := b) f ⊤ = ⊤ := (adj f).u_top
@[simp] lemma push_zero : push (0 : Hom A B) x = ⊥ := le_bot_iff.mp (arr_zero ..).push_le
@[simp] lemma pull_zero : pull (0 : Hom A B) y = ⊤ := top_le_iff.mp (arr_zero ..).le_pull

@[simp] lemma push_id : push (.id A) x = x :=
  eq_of_forall_ge_iff (fun _ => by rw [push_le,arr_id])
@[simp] lemma pull_id : pull (.id A) x = x :=
  eq_of_forall_le_iff (fun _ => by rw [le_pull,arr_id])

@[simp] lemma push_neg : push (-f) x = push f x :=
  eq_of_forall_ge_iff (fun _ => by rw [push_le, push_le,arr_neg])
@[simp] lemma pull_neg : pull (-f) y = pull f y :=
  eq_of_forall_le_iff (fun _ => by rw [le_pull, le_pull,arr_neg])

end

lemma push_comp (g : Hom B C) (f : Hom A B) (x : b.Obj A) :
    push (g.comp f) x = push g (push f x) :=
  eq_of_forall_ge_iff (fun _ => by rw [push_le,push_le,push_arr])

lemma pull_comp (g : Hom B C) (f : Hom A B) (z : b.Obj C) :
    pull (g.comp f) z = pull f (pull g z) :=
  eq_of_forall_le_iff (fun _ => by rw [le_pull,le_pull,arr_pull])

end OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
