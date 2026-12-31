module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI

/-!
# Hodge star algebra on the second pair

The determinant product identity and its partial contraction.
This lets us go from vanishing radial slots of the dual tensor
to a wedge identity on the original tensor.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped TensorRing.Gen
open Plane
open scoped _root_.Matrix
local notation "g₀" => eta 4
local notation "⟪" a ", " b "⟫" => bil g₀ a b
local notation "X" => V 4
local notation "I" => Fin 4

/-! ## Volume determinant -/

private def rows (a b c d : X) : Mat 4 4 := Matrix.of ![a, b, c, d]

private lemma rows_det (a b c d : X) :
    (rows a b c d).det = orient a b c d := rfl

private lemma rows_swap (A B : Mat 4 4) {i j : I} (hne : i ≠ j)
    (h : ∀ k, A k = B (Equiv.swap i j k)) :
    A.det = -B.det := by
  rw [show A = B.submatrix (Equiv.swap i j) id from Matrix.ext fun k _ => congrFun (h k) _,
    Matrix.det_permute, Equiv.Perm.sign_swap hne]
  simp

section
variable (a b c d : X)

lemma orient_skew12 :
    orient a b c d = -orient b a c d := by
  simp only [← rows_det]
  apply rows_swap _ _ (show (0 : I) ≠ 1 by decide)
  intro k
  fin_cases k
  · exact Eq.refl a
  · exact Eq.refl b
  · exact Eq.refl c
  · exact Eq.refl d

lemma orient_skew23 :
    orient a b c d = -orient a c b d := by
  simp only [← rows_det]
  apply rows_swap _ _ (show (1 : I) ≠ 2 by decide)
  intro k
  fin_cases k
  · exact Eq.refl a
  · exact Eq.refl b
  · exact Eq.refl c
  · exact Eq.refl d

lemma orient_skew34 :
    orient a b c d = -orient a b d c := by
  simp only [← rows_det]
  apply rows_swap _ _ (show (2 : I) ≠ 3 by decide)
  intro k
  fin_cases k
  · exact Eq.refl a
  · exact Eq.refl b
  · exact Eq.refl c
  · exact Eq.refl d

lemma orient_rotate : orient a b c d = -orient b c d a := by
  rw [orient_skew12, orient_skew23, orient_skew34, neg_neg]

lemma orient_swap : orient a b c d = orient c d a b := by
  rw [orient_rotate, orient_rotate b, neg_neg]

lemma orient_mulVec (A : Mat 4 4) :
    orient (A *ᵥ a) (A *ᵥ b) (A *ᵥ c) (A *ᵥ d) = A.det * orient a b c d := by
  simp only [← rows_det]
  rw [mul_comm, ← Matrix.det_transpose A, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  change _ = rows a b c d i ⬝ᵥ A j
  rw [dotProduct_comm]
  fin_cases i <;> rfl

end

section
variable {a b c d : X}

lemma orient_linear1 : IsLinearMap ℝ (fun a => orient a b c d) := by
  let A := rows 0 b c d
  have he (a) : orient a b c d = (A.updateRow 0 a).det := by
    rw [← rows_det]
    congr 1
    ext i j
    rw [Matrix.updateRow_apply]
    fin_cases i <;> rfl
  simp only [he]
  exact ⟨Matrix.det_updateRow_add _ _, Matrix.det_updateRow_smul _ _⟩

lemma orient_linear2 : IsLinearMap ℝ (fun b => orient a b c d) := by
  conv => arg 2; ext b; rw [orient_skew12]
  exact orient_linear1.neg

lemma orient_linear3 : IsLinearMap ℝ (fun c => orient a b c d) := by
  conv => arg 2; ext c; rw [orient_swap]
  exact orient_linear1

lemma orient_linear4 : IsLinearMap ℝ (fun d => orient a b c d) := by
  conv => arg 2; ext d; rw [orient_swap]
  exact orient_linear2

end

/-! ## Contracted determinant identity -/

abbrev u (i : I) : X := Pi.single i 1

lemma gswap (a b : X) : ⟪a, b⟫ = ⟪b, a⟫ := bil_comm (isSymm_eta _) _ _

lemma up (i : I) (x : X) : g₀ i i * ⟪u i, x⟫ = x i := by
  rw [u, bil_single_left, eta_mulVec_apply, eta_apply, ite_eq_left rfl]
  split <;> simp

lemma basis_expand {f : X → ℝ} (hf : IsLinearMap ℝ f) (x : X) :
    f x = ∑ i, x i * f (u i) := by
  have h : x = ∑ i, x i • u i := by ext; simp [u, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [hf.map_sum, hf.map_smul, smul_eq_mul]

lemma contract {f : X → ℝ} (hf : IsLinearMap ℝ f) (x : X) :
    ∑ i, g₀ i i * ⟪u i, x⟫ * f (u i) = f x := by
  simpa only [up] using (basis_expand hf x).symm

/-- Gram determinant of triples, expanded. -/
def triple (a b c x y z : X) : ℝ :=
  ⟪a, x⟫ * ⟪b, y⟫ * ⟪c, z⟫ - ⟪a, x⟫ * ⟪b, z⟫ * ⟪c, y⟫ -
    ⟪a, y⟫ * ⟪b, x⟫ * ⟪c, z⟫ + ⟪a, y⟫ * ⟪b, z⟫ * ⟪c, x⟫ +
    ⟪a, z⟫ * ⟪b, x⟫ * ⟪c, y⟫ - ⟪a, z⟫ * ⟪b, y⟫ * ⟪c, x⟫

lemma orient_mul (p a b c q x y z : X) :
    orient p a b c * orient q x y z =
      -(⟪p, q⟫ * triple a b c x y z -
        ⟪p, x⟫ * triple a b c q y z +
        ⟪p, y⟫ * triple a b c q x z -
        ⟪p, z⟫ * triple a b c q x y) := by
  let A := rows p a b c
  let B := rows q x y z
  let C : Mat 4 4 := Matrix.of fun i j => ⟪A i, B j⟫
  have hc : C = A * (g₀ * Bᵀ) := by
    ext i j
    rfl
  have hd : orient p a b c * orient q x y z = -C.det := by
    rw [hc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_eta,
      ← rows_det, ← rows_det]
    simp only [A, B, neg_one_mul, mul_neg, neg_neg]
  have minor (j : I) :
      (C.submatrix Fin.succ j.succAbove).det =
        triple a b c (B (j.succAbove 0)) (B (j.succAbove 1)) (B (j.succAbove 2)) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, C, Matrix.of_apply, triple]
    rfl
  rw [hd, Matrix.det_succ_row_zero C, Fin.sum_univ_four]
  simp only [minor]
  change -((-1) ^ 0 * ⟪p, q⟫ * triple a b c x y z +
    (-1) ^ 1 * ⟪p, x⟫ * triple a b c q y z +
    (-1) ^ 2 * ⟪p, y⟫ * triple a b c q x z +
    (-1) ^ 3 * ⟪p, z⟫ * triple a b c q x y) = _
  tensor_ring

lemma orient_contract (a b c x y z : X) :
    ∑ i, g₀ i i * orient (u i) a b c * orient (u i) x y z =
      -triple a b c x y z := by
  simp_rw [mul_assoc, orient_mul]
  have tr : ∑ i, g₀ i i * ⟪u i, u i⟫ = 4 := by simp [up, u]
  have pair (p q : X) : ∑ i, g₀ i i * ⟪u i, q⟫ * ⟪p, u i⟫ = ⟪p, q⟫ :=
    contract bil_linear2 q
  unfold triple
  tensor_ring [tr, pair]

/-! ## Hodge-star wedge test -/

lemma eval4_dual2 (A : T4 4) (a b c d : X) :
    eval4 (dual2 A) a b c d =
      (∑ i, ∑ j, orient c d (u i) (u j) * g₀ i i * g₀ j j *
        eval4 A a b (u i) (u j)) / 2 := by
  rw [div_eq_mul_inv]
  revert a
  refine eval4_linear1.ext_single
    (.mul_const (.sum fun i => .sum fun j => .const_mul eval4_linear1)) ?_
  intro i
  revert b
  refine eval4_linear2.ext_single
    (.mul_const (.sum fun i => .sum fun j => .const_mul eval4_linear2)) ?_
  intro j
  revert c
  refine eval4_linear3.ext_single
    (.mul_const (.sum fun i => .sum fun j =>
      .mul_const (.mul_const (.mul_const orient_linear1)))) ?_
  intro k
  revert d
  refine eval4_linear4.ext_single
    (.mul_const (.sum fun i => .sum fun j =>
      .mul_const (.mul_const (.mul_const orient_linear2)))) ?_
  intro l
  simp only [u, eval4_single, dual2, vol4, div_eq_mul_inv]

lemma dual2_wedge (A : T4 4) (p q w : X)
    (sk : ∀ x y, eval4 A p q x y = -eval4 A p q y x)
    (van : ∀ v, eval4 (dual2 A) p q w v = 0) (a b c : X) :
    ⟪w, a⟫ * eval4 A p q b c +
    ⟪w, b⟫ * eval4 A p q c a +
    ⟪w, c⟫ * eval4 A p q a b = 0 := by
  suffices ∑ i, g₀ i i * orient (u i) a b c *
    eval4 (dual2 A) p q w (u i) =
      ⟪w, a⟫ * eval4 A p q b c +
      ⟪w, b⟫ * eval4 A p q c a +
      ⟪w, c⟫ * eval4 A p q a b by
    rw [← this]
    simp [van]
  have l (x y : X) :
      ∑ i, g₀ i i * ⟪u i, x⟫ * eval4 A p q (u i) y = eval4 A p q x y :=
    contract eval4_linear3 x
  have h := orient_contract
  unfold triple at h
  simp_rw [eval4_dual2]
  tensor_ring [orient_skew12, h, sk, gswap, l]

lemma eval4_dual2_eq_of_simple
    (A : T4 4) (p q w : X) (f : X → ℝ)
    (h : ∀ x y, eval4 A p q x y = ⟪w, x⟫ * f y - ⟪w, y⟫ * f x)
    (x y : X) :
    eval4 (dual2 A) p q x y =
      ∑ i, g₀ i i * orient x y w (u i) * f (u i) := by
  rw [eval4_dual2]
  simp_rw [h]
  have l (z : X) : ∑ i, g₀ i i * ⟪u i, w⟫ * orient x y (u i) z =
      orient x y w z := contract orient_linear3 w
  tensor_ring [orient_skew34, gswap, l]

/-! ## Reflection and duality -/

lemma repr {f : X → ℝ} (hf : IsLinearMap ℝ f) : ∃ w : X, ∀ x, f x = ⟪x, w⟫ := by
  refine ⟨∑ i, (g₀ i i * f (u i)) • u i, fun x => ?_⟩
  simp_rw [bil_sum_right, bil_smul_right]
  rw [← contract hf x]
  tensor_ring [gswap]

private lemma pair_transport
    (B : Mat 4 4) (h : pull g₀ B = g₀)
    {f g : X → ℝ} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    ∑ i, g₀ i i * f (B *ᵥ u i) * g (B *ᵥ u i) =
      ∑ i, g₀ i i * f (u i) * g (u i) := by
  obtain ⟨w, rep⟩ := repr hf
  have ig : ∀ x y, ⟪B *ᵥ x, B *ᵥ y⟫ = ⟪x, y⟫ := by
    intros; rw [← bil_pull, h]
  let v := B⁻¹ *ᵥ w
  have hv : B *ᵥ v = w := by
    rw [show v = _ from rfl, Matrix.mulVec_mulVec, mat_mul_inv (det_ne_of_pull_eta h),
      Matrix.one_mulVec]
  simp_rw [rep]
  rw [contract hg, ← hv]
  simp_rw [ig]
  exact contract (hg.comp .mulVec) v

lemma pull_dual2
    (B : Mat 4 4) (h : pull g₀ B = g₀) (A : T4 4) :
    pull4 (dual2 A) B = B.det • dual2 (pull4 A B) := by
  suffices ∀ a b c d : X,
      eval4 (pull4 (dual2 A) B) a b c d =
        B.det * eval4 (dual2 (pull4 A B)) a b c d by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← eval4_single (pull4 _ _), ← eval4_single (dual2 _)]
    exact this ..
  intro a b c d
  rw [eval4_pull4]
  simp_rw [eval4_dual2, eval4_pull4]
  have l₁ (y : X) := pair_transport B h
    (orient_linear3 (a := B *ᵥ c) (b := B *ᵥ d) (d := y))
    (eval4_linear3 (r := A) (a := B *ᵥ a) (b := B *ᵥ b) (d := y))
  have l₂ (x : X) := pair_transport B h
    (orient_linear4 (a := B *ᵥ c) (b := B *ᵥ d) (c := x))
    (eval4_linear4 (r := A) (a := B *ᵥ a) (b := B *ᵥ b) (c := x))
  have ho (x y) : B.det * orient c d x y =
      orient (B *ᵥ c) (B *ᵥ d) (B *ᵥ x) (B *ᵥ y) :=
    (orient_mulVec ..).symm
  tensor_ring [ho, l₁, l₂]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin
