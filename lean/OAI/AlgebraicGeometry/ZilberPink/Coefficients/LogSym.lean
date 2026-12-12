/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.MvPolynomial.MonomialOrder
Copyright (c) 2024 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryPairing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryDifferential
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# Binary symmetric powers with split bundle data
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice

open Polynomial Matrix OAI.NumberTheory.Transcendence
open Coefficients BinarySym

open Modularity.Pat

private lemma degProd {A ι : Type} [CommRing A] {s : Finset ι} {f : ι → A[X]} {d : ι → ℤ}
    (h : ∀ i, Deg (f i) (d i)) :
    Deg (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact Deg.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

namespace SplitBundle

variable {A ι R : Type} [CommRing A] [CommRing R] {m : ℕ}

private lemma mat_deg {F : DP.Mat A[X]} {l r : Fin 2 → ℤ}
    (h : ∀ i j, Deg (F i j) (l i + r j)) (i j : Fin (m+1)) :
    Deg (DP.mat m F i j) (grade m l i + grade m r j) := by
  rw [mat_apply]
  apply Deg.sum
  intro b hb
  obtain rfl := mem_fiber.mp hb
  rw [grade_count, grade_bits, ← Finset.sum_add_distrib]
  exact degProd (fun _ => h _ _)

private lemma tangent_deg {F : DP.Mat A[X]} {δ : Fin 2 → ℤ} {d : ℤ}
    (h : ∀ i j, Deg (F i j) (d + δ i - δ j)) (i j : Fin (m+1)) :
    Deg (tangent m F i j) (d + grade m δ i - grade m δ j) := by
  rw [tangent_apply]
  refine Deg.sum fun b hb => Deg.sum fun k _ => ?_
  split
  · rename_i e
    exact (h _ _).mono (by have := grade_diff δ hb e; omega)
  · exact Deg.zero

variable [Algebra ℚ A] (K : SplitBundle A ι (Fin 2)) (m : ℕ)

def sym : SplitBundle A ι (Fin (m+1)) where
  δ := grade m K.δ
  S := gl m K.S
  T := gl m K.T
  num a := tangent m (K.num a)
  Q := form m K.Q

lemma sym_δ : (K.sym m).δ = grade m K.δ := rfl
lemma sym_S : (K.sym m).S = gl m K.S := rfl
lemma sym_T : (K.sym m).T = gl m K.T := rfl
lemma sym_num (a) : (K.sym m).num a = tangent m (K.num a) := rfl
lemma sym_Q : (K.sym m).Q = form m K.Q := rfl

lemma map_sym [Algebra ℚ R] (f : A →+* R) :
    (K.sym m).map f = (K.map f).sym m := by
  apply SplitBundle.ext
  · rfl
  · exact (gl_map ..).symm
  · exact (gl_map ..).symm
  · funext a; exact (tangent_map ..).symm
  · exact (form_map ..).symm

lemma sym_transition (p : A →+* R) (z : Rˣ) :
    (K.sym m).transition p z = gl m (K.transition p z) := by
  rw [transition, transition, sym_S, sym_δ, sym_T, map_mul (gl m), map_mul (gl m),
    gl_gradeUnit, gl_map, gl_map]

lemma sym_topNum (g : A[X]) :
    (K.sym m).topNum g 0 = tangent m (K.topNum g 0) := by
  rw [topNum, topNum, sym_num, sym_δ, tangent_add, tangent_smul, tangent_smul,
    tangent_diagonal]
  have e :
      (fun i => C (((grade m K.δ i : ℤ) : A) + 0)) =
        grade m (fun i => C ((K.δ i : A) + 0)) := by
    ext i : 1
    rw [grade_bits, grade_bits]
    simp
  rw [e]

variable {K} {g : A[X]} {dg : Option ι → A[X]} {κ : Fin 2 → ℤ} {d : ℤ}

lemma sym_S_one (h : K.S = 1) : (K.sym m).S = 1 := by rw [sym_S, h, map_one]
lemma sym_T_one (h : K.T = 1) : (K.sym m).T = 1 := by rw [sym_T, h, map_one]

lemma Adapted.sym (h : K.Adapted κ) : (K.sym m).Adapted (grade m κ) := by
  intro _ _ p z
  rw [sym_transition, gl_val]
  simpa only [mul_zero] using mat_shift (m := m) (h p z)

lemma NumDeg.sym (h : K.NumDeg g d 0) : (K.sym m).NumDeg g d 0 where
  top i j := by rw [sym_topNum]; exact tangent_deg h.top i j
  base a i j := tangent_deg (h.base a) i j

lemma QDeg.sym (h : K.QDeg 0) : (K.sym m).QDeg 0 where
  deg i j := by
    rw [sym_Q, form_val, mass, diagonal_mul, sym_δ, ← map_natCast (C : A →+* A[X])]
    have hd := mat_deg (F := K.Q.val) (l := fun i => -K.δ i) (r := fun j => -K.δ j)
      (fun i j => (h.deg i j).mono (by omega)) i j
    exact ((Deg.C _).mul hd).mono (by simp [grade_bits, sub_eq_add_neg])
  inv i j := by
    rw [sym_Q, form_inv_val, mul_diagonal, sym_δ, massDen,
        IsScalarTower.algebraMap_apply ℚ A A[X]]
    exact ((mat_deg (l := K.δ) (r := K.δ)
      (fun i j => (h.inv i j).mono (by omega)) i j).mul (Deg.C _)).mono (by simp)

lemma Log.sym {M} (h : K.Log g dg M) :
    (K.sym m).Log g dg (tangent m M) := by
  intro a i j
  rw [sym_num, ← tangent_smul]
  simp only [Matrix.sub_apply, tangent_apply, ← Finset.sum_sub_distrib, ite_sub_ite, sub_self]
  exact Finset.dvd_sum fun b _ => Finset.dvd_sum fun k _ => by
    split
    · exact h _ _ _
    · exact dvd_zero _

lemma Regular.sym (h : K.Regular g 1 dg κ) :
    (K.sym m).Regular g 1 dg (grade m κ) where
  adapted := Adapted.sym m h.adapted
  num_deg := h.num_deg.sym m
  q_deg := by
    simp only [natDegree_one, Nat.cast_zero]
    exact QDeg.sym m (by simpa using h.q_deg)
  log := by
    obtain ⟨M,l,s⟩ := h.log
    exact ⟨_, l.sym m, fun p _ e => by simp at e, fun p pg ph => by
      rw [← tangent_map]; exact tangent_nilpotent (s.other p pg ph)⟩

end SplitBundle

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
