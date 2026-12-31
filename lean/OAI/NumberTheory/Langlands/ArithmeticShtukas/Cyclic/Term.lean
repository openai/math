module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Scalar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refinement
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate.CoordinateBasic

/-!
# Matrix coefficients on the Frobenius coset
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-! Tensor coefficients and the turn. -/

section Arrow

open LatticeModifications Step

variable {n : ℕ} {R E : Type} [CommRing R] (θ : Equiv.Perm E)
variable (A B : Word n E) (g x : D n E R)

lemma arrow_apply (i j : Idxs A) :
    arrow θ A x (Idxs.rename θ A i) j = rho A x i j := by
  simp [arrow, Matrix.reindex]

lemma turn_apply (b a a' b') :
    turn θ A B x (Idxs.rename θ B b ⊕ₜ a) (a' ⊕ₜ b') =
      rho B x b b' * (if a = a' then 1 else 0) := by
  rw [turn, mul_swap_apply, tensor_apply, arrow_apply, Matrix.one_apply]

lemma coeff_apply (i j k) :
    coeff θ A x (Idxs.rename θ A i ⊕ₜ Idxs.dual A j) k = rho A x i j := by
  rw [coeff, Matrix.mul_apply, sum_join, ← (Idxs.dual A).sum_comp]
  simp [turn_apply, cup_apply]

lemma coeff_empty : coeff θ [] x = (1 : Vec ([] : Word n E) R) := by
  apply vec_ext (A := [])
  intro i
  have h := coeff_apply θ [] x Idxs.empty Idxs.empty Idxs.empty
  rw [rho_nil, Matrix.one_apply, ite_eq_left rfl] at h
  rw [Matrix.one_apply, ite_eq_left (Idxs.eq_empty i)]
  have e : i = Idxs.rename θ [] Idxs.empty ⊕ₜ Idxs.dual [] Idxs.empty :=
    (Idxs.eq_empty i).trans (Idxs.eq_empty _).symm
  exact e.symm ▸ h

lemma arrow_twist :
    arrow θ A (twist θ g x) * rho A g =
      rho (relabel θ A) g * arrow θ A x := by
  ext i j
  obtain ⟨i, rfl⟩ := (Idxs.rename θ A).surjective i
  rw [rho_relabel, Matrix.mul_apply]
  conv_rhs =>
    rw [Matrix.mul_apply, ← (Idxs.rename θ A).sum_comp]
  simp only [rename_apply, arrow_apply]
  have h : twist θ g x * g = (g ∘ θ) * x := by
    funext σ; simp [twist]
  have e := congrArg (rho A) h
  rw [rho_mul, rho_mul] at e
  exact Matrix.ext_iff.mpr e i j

lemma turn_twist :
    turn θ A B (twist θ g x) * rho (A ++ B) g =
      rho (relabel θ B ++ A) g * turn θ A B x := by
  rw [turn, turn, rho_append, rho_append, Matrix.mul_assoc, swap_tensor,
    ← Matrix.mul_assoc, tensor_mul, arrow_twist, Matrix.one_mul]
  symm
  rw [← Matrix.mul_assoc, tensor_mul, Matrix.mul_one]

lemma coeff_twist :
    coeff θ A (twist θ g x) = rho (relabel θ A ++ dual A) g * coeff θ A x := by
  rw [coeff, coeff, ← Matrix.mul_assoc,
    ← turn_twist, Matrix.mul_assoc, intertwines_cup g, rho_nil, Matrix.mul_one]

end Arrow

/-! Spanning the coordinate ring (and thus also vectors) with matrix coefficients. -/

section Term

open LatticeModifications Step

variable {n : ℕ} {E : Type} (O : Coordinate n E) (θ : Equiv.Perm E)

/-- Word indexing an arrow coefficient. -/
abbrev loopWord (θ : Equiv.Perm E) (W : Word n E) : Word n E :=
  relabel θ W ++ dual W

/-- The term `f(x_W)` of cyc:coeffrule, also allowing non-intertwiners. -/
def term (O : Coordinate n E) (θ : Equiv.Perm E) {A : Word n E} (W : Word n E) :
    Mat (loopWord θ W) A ℂ →ₗ[ℂ] Vec A O where
  toFun f := extend O f * coeff θ W O.x
  map_add' _ _ := by rw [extend_add, Matrix.add_mul]
  map_smul' _ _ := by rw [extend_smul, Matrix.smul_mul]; rfl

variable {A : Word n E}

lemma term_apply (W : Word n E) (f : Mat (loopWord θ W) A ℂ) :
    term O θ W f = extend O f * coeff θ W O.x := rfl

variable [NeZero n]

private lemma span_entries (S : Submodule ℂ O)
    (h : ∀ A i j, rho A O.x i j ∈ S) (a : O) : a ∈ S := by

  let good (a : O) := ∀ T : Submodule ℂ O, (∀ A i j, rho A O.x i j ∈ T) → a ∈ T
  have gen (A i j) : good (rho A O.x i j) := fun _ hg => hg A i j
  have one : good 1 := by
    simpa [rho_nil, Matrix.one_apply] using gen [] Idxs.empty Idxs.empty
  let B : Subalgebra ℂ O := {
    carrier := {a | good a}
    add_mem' ha hb T hT := T.add_mem (ha T hT) (hb T hT)
    algebraMap_mem' c T hT := by
      simpa [Algebra.smul_def] using T.smul_mem c (one T hT)
    mul_mem' := by
      intro a b ha hb T hT
      refine ha (T.comap (LinearMap.mulRight ℂ b)) (fun A i j => ?_)
      refine hb (T.comap (LinearMap.mulLeft ℂ (rho A O.x i j))) (fun C k l => ?_)
      have h' := hT (A ++ C) (i ⊕ₜ k) (j ⊕ₜ l)
      rw [rho_append, tensor_apply] at h'
      exact h'
  }
  have ga : good a := O.generated B (fun σ i j => by
      have t := gen [thin n σ true] (thinIdx σ true i) (thinIdx σ true j)
      rw [rho_thin] at t
      exact t)
    (fun σ i j => by
      have t := gen [thin n σ false] (thinIdx σ false j) (thinIdx σ false i)
      rw [rho_thin] at t
      exact t) a
  exact ga S h

/-- Induction on sums of terms. -/
lemma term_induction {P : Vec A O → Prop}
    (add : ∀ u v, P u → P v → P (u + v))
    (terms : ∀ W f, P (term O θ W f)) (u : Vec A O) : P u := by
  let S : Submodule ℂ (Vec A O) := {
    carrier := {u | ∀ c : ℂ, P (c • u)}
    zero_mem' c := by rw [smul_zero, ← (term O θ []).map_zero]; apply terms
    add_mem' hu hv c := by rw [smul_add]; exact add _ _ (hu c) (hv c)
    smul_mem' c u hu d := by rw [smul_smul]; exact hu _
  }
  let v (a : Idxs A) : O →ₗ[ℂ] Vec A O := {
    toFun z := Matrix.of (fun i _ => if a = i then z else 0)
    map_add' _ _ := by ext i j; simp; split <;> simp
    map_smul' _ _ := by ext i j; simp
  }
  have base (W) (i j) (a) :
      v a (rho W O.x i j) =
        term O θ W (Matrix.single a (Idxs.rename θ W i ⊕ₜ Idxs.dual W j) 1) := by
    ext x y
    by_cases h : a = x <;> simp [h, v, term_apply, Matrix.mul_apply, Matrix.single, extend_apply,
      apply_ite (algebraMap ℂ O), coeff_apply]

  have mem (a z) : v a z ∈ S := by
    refine span_entries O (S.comap (v a)) ?_ z
    intro W i j c
    rw [base, ← map_smul]
    exact terms _ _
  have hu : u ∈ S := by
    have e : u = ∑ a, v a (u a Idxs.empty) := by
      apply vec_ext
      intro i
      simp [Matrix.sum_apply, v]
    rw [e]
    exact Submodule.sum_mem _ (fun _ _ => mem _ _)
  simpa using hu 1

end Term

/-! Gauge action on matrix coefficients. -/

section GaugeAction

open LatticeModifications Step

variable {n : ℕ} {E : Type} (O : Coordinate n E) (θ : Equiv.Perm E)
variable (g : D n E ℂ) {A B : Word n E}

/-- Action on scalar functions of the coset, by pullback along `g⁻¹`. -/
def changeArg : O →ₐ[ℂ] O :=
  O.eval (twist θ (mapD (algebraMap ℂ O) g⁻¹) O.x)

lemma eval_changeArg {R : Type} [CommRing R] [Algebra ℂ R] (y : D n E R) (a : O) :
    O.eval y (changeArg O θ g a) =
      O.eval (twist θ (mapD (algebraMap ℂ R) g⁻¹) y) a := by
  rw [changeArg, O.map_eval]
  have h : mapD (O.eval y).toRingHom (mapD (algebraMap ℂ O) g⁻¹) =
      mapD (algebraMap ℂ R) g⁻¹ := by
    rw [← mapD_comp]
    congr 2
    exact RingHom.ext (fun _ => (O.eval y).commutes _)
  congr 2
  rw [← h]
  funext σ
  simp only [twist, mapD_def, map_mul, map_inv]
  rw [← mapD_def _ O.x, O.eval_x]

lemma invariant_fixed {a : O} (ha : O.Invariant θ a) :
    changeArg O θ g a = a := by
  apply O.dense
  intro y
  rw [eval_changeArg]
  exact ha _ _

/-- Gauge action, on vectors as well as functions. -/
def gauge (u : Vec A O) : Vec A O :=
  extend O (rho A g) * u.map (changeArg O θ g)

lemma gauge_add (u v : Vec A O) :
    gauge O θ g (u + v) = gauge O θ g u + gauge O θ g v := by
  rw [gauge, Matrix.map_add, Matrix.mul_add]
  · rfl
  · exact map_add _

lemma gauge_smul (a : O) (u : Vec A O) :
    gauge O θ g (a • u) = changeArg O θ g a • gauge O θ g u := by
  rw [gauge, gauge, ← Matrix.mul_smul]
  congr 1
  ext
  simp

lemma gauge_term (W) (f : Mat (loopWord θ W) A ℂ) :
    gauge O θ g (term O θ W f) =
      term O θ W (rho A g * f * rho (loopWord θ W) g⁻¹) := by
  rw [gauge, term_apply, term_apply, Matrix.map_mul, map_extend, changeArg,
    O.eval_coeff, coeff_twist, extend_mul, extend_mul]
  have h : extend O (rho (loopWord θ W) g⁻¹) =
      rho _ (mapD (algebraMap ℂ O) g⁻¹) := map_rho _ _ _
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc]

lemma gauge_turn (u : Vec (A ++ B) O) :
    gauge O θ g (turn θ A B O.x * u) = turn θ A B O.x * gauge O θ g u := by
  let h := mapD (algebraMap ℂ O) g
  have e (W) : extend O (rho W g) = rho W h := map_rho _ _ _
  rw [gauge, gauge, e, e, Matrix.map_mul]
  unfold changeArg
  rw [O.eval_turn, map_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc (turn θ A B O.x)]
  have ht : twist θ h (twist θ h⁻¹ O.x) = O.x := by
    funext σ; simp [twist, mul_assoc]
  have m := turn_twist θ A B h (twist θ h⁻¹ O.x)
  rw [ht] at m
  rw [m]

end GaugeAction

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
