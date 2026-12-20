module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Lift
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Circuits reading each cell once

A circuit is specified by its multilinear coefficients: take one row/column index at
each cell and use the vector of the corresponding entries of all letters (plus identity)
as inputs. The result, as a function of these indices plus two workspace indices,
is itself a matrix. Lift cellwise tuple approximations through the circuit using
one-variable contexts.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]


/-- Multilinear function on cells. -/
abbrev Gate (k : Type) [Field k] (C Λ : Type) :=
  MultilinearMap k (fun _ : C => Option Λ → k) k

variable {C Λ W Ξ : Type}

def run {M : C → Type} [∀ i, DecidableEq (M i)]
    (g : W → W → Gate k C Λ) (L : ∀ i, Λ → Matrix (M i) (M i) k) :
    Matrix (W × (∀ i, M i)) (W × (∀ i, M i)) k :=
  Matrix.of fun a b => g a.1 b.1 fun i => signal (L i) (a.2 i) (b.2 i)

namespace Circuit
variable (g : Ξ → W → W → Gate k C Λ)

abbrev Rest (i : C) := {j // j ≠ i}

def cut (i : C) (r : C → Reg k Λ) : Rest i → Reg k Λ := fun j => r j

abbrev Aux (W : Type) {i : C} (r : Rest i → Reg k Λ) :=
  W × (∀ j, (r j).Idx)

variable [DecidableEq C]

def hole (i : C) (r : Rest i → Reg k Λ) (a : Ξ) (x y : Aux W r) :
    (Option Λ → k) →ₗ[k] k :=
  (g a x.1 y.1).toLinearMap
    (fun j => if h : j ≠ i then signal (r ⟨j,h⟩).mat (x.2 ⟨j,h⟩) (y.2 ⟨j,h⟩) else 0) i

open scoped Classical in
def coeff (i : C) (r : Rest i → Reg k Λ) (a : Ξ) (x y : Aux W r) (b) :=
  hole g i r a x y (Pi.single b 1)

variable [Fintype C] [Fintype Λ] [Fintype W]

omit [Fintype C] [Fintype W] in
theorem eval (i : C) (r : Rest i → Reg k Λ) (a : Ξ) (x y : Aux W r) (v) :
    hole g i r a x y v = ∑ b, coeff g i r a x y b * v b := by
  classical
  calc
    _ = hole g i r a x y (∑ b, v b • Pi.single b 1) := by
      congr 1; ext; simp [-Fintype.sum_option, Pi.single_apply]
    _ = _ := by simp [coeff, map_sum, mul_comm]

abbrev out (r : C → Reg k Λ) :=
  ofMatrices fun a => run (g a) fun i => (r i).mat

theorem iso (i : C) (r : C → Reg k Λ) :
    (out g r).Iso (liftTuple (coeff g i (cut i r)) (r i).tuple) := by
  let e : (W × (∀ j, (r j).Idx)) ≃ Aux W (cut i r) × (r i).Idx :=
    (Equiv.prodCongr (Equiv.refl W) ((Equiv.piSplitAt i _).trans (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc _ _ _).symm
  let T : Ξ → Matrix _ _ k := fun a => Matrix.of fun (x : Aux W (cut i r) × (r i).Idx)
      (y : Aux W (cut i r) × (r i).Idx) =>
    hole g i (cut i r) a x.1 y.1 (signal (r i).mat x.2 y.2)
  refine (iso_reindex _ T e ?_).trans (Lift.matrix _ _ T (fun _ _ _ _ _ => eval ..))
  intro a x y
  rw [run, Matrix.of_apply]
  unfold T
  rw [Matrix.of_apply, hole, MultilinearMap.toLinearMap_apply]
  change _ = g a x.1 y.1 _
  congr 1; funext j
  by_cases h : j = i
  · subst j; rw [update_self]; rfl
  · rw [update_of_ne h, dite_eq_left h]; rfl

def catalog (L : Catalog k Λ) : Catalog k Ξ where
  Idx := C → L.Idx
  item f := out g fun i => (L.item (f i)).reg

omit [Fintype Λ] in
theorem out_dim (r : C → Reg k Λ) :
    finrank k (out g r).V = Fintype.card W * ∏ i, Fintype.card (r i).Idx := by
  change finrank k ((W × (∀ j, (r j).Idx)) → k) = _
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_pi]

omit [Fintype Λ] in
theorem size (L : Catalog k Λ) :
    (catalog g L).size = Fintype.card W * L.size ^ Fintype.card C := by
  calc
    _ = ∑ f : C → L.Idx, Fintype.card W * ∏ i, finrank k (L.item (f i)).V :=
      Finset.sum_congr rfl fun f _ => (out_dim g (fun i => (L.item (f i)).reg)).trans
        (by simp [Tuple.reg_card])
    _ = _ := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : C) j => finrank k (L.item j).V)]
      simp [Catalog.size]

private theorem mixed {L : Catalog k Λ} {e : ℝ}
    (s : Finset C) (r : C → Reg k Λ)
    (app : ∀ i ∈ s, App L e (r i).tuple)
    (temp : ∀ i ∉ s, ∃ j, r i = (L.item j).reg) :
    App (catalog g L) (s.card * e) (out g r) := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    choose f hf using fun i => temp i (by simp)
    rw [funext hf, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact App.item (C := catalog g L) f
  | @insert i s h ih =>
    rw [Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (Lift.app (coeff g i (cut i r)) ?_ (app i (by simp))).iso (iso ..).symm
    intro j
    let r' := update r i (L.item j).reg
    have h' : App (catalog g L) (s.card * e) (out g r') := by
      refine ih _ (fun k hk => ?_) (fun k hk => ?_)
      · rw [show r' k = r k from update_of_ne (ne_of_mem_of_not_mem hk h) ..]
        exact app k (by simp [hk])
      · by_cases e : k = i
        · subst k; exact ⟨j, update_self ..⟩
        · rw [show r' k = r k from update_of_ne e ..]
          exact temp k (by simp [e, hk])
    replace h' := h'.iso (iso g i r')
    rw [show cut i r' = cut i r from funext fun k => update_of_ne k.property ..,
      show r' i = _ from update_self ..] at h'
    exact h'.iso (Lift.iso _ (L.item j).iso_reg.symm)

/-- Gates propagate tuple approximation with only additive loss per cell. -/
theorem app {L : Catalog k Λ} {e : ℝ} {M : C → Type}
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (T : ∀ i, Λ → Matrix (M i) (M i) k)
    (h : ∀ i, App L e (ofMatrices (T i))) :
    App (catalog g L) (Fintype.card C * e)
      (ofMatrices fun a => run (g a) T) :=
  mixed g Finset.univ (fun i => { Idx := M i, mat := T i })
    (fun i _ => h i) (by simp)

end Circuit
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
