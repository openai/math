module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Evaluating tensors

Elementary algebra, in particular evaluating curvature on vectors.
For linearity in slot k look for `_linearK`; slots 1-based.
We prefer the unbundled `IsLinearMap` here to rewrite with
`eval3_linear2.map_add` etc without introducing curried bundled maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

open scoped Matrix

namespace Extensions.IsLinearMap
open Extensions

variable {R E F G ι : Type*} [CommRing R]
variable [AddCommGroup E] [Module R E]
variable [AddCommGroup F] [Module R F]
variable [AddCommGroup G] [Module R G]

lemma comp {g : F → G} {f : E → F}
    (hg : IsLinearMap R g) (hf : IsLinearMap R f) :
    IsLinearMap R fun x => g (f x) :=
  ((hg.mk' _).comp (hf.mk' _)).isLinear

lemma zero : IsLinearMap R fun _ : E => (0 : F) :=
  (0 : E →ₗ[R] F).isLinear

variable {f g : E → F}

lemma add (hf : IsLinearMap R f) (hg : IsLinearMap R g) :
    IsLinearMap R fun x => f x + g x :=
  (hf.mk' _ + hg.mk' _).isLinear

lemma neg (hf : IsLinearMap R f) : IsLinearMap R fun x => - f x :=
  (-hf.mk' _).isLinear

lemma sum [Fintype ι] {f : ι → E → F} (h : ∀ i, IsLinearMap R (f i)) :
    IsLinearMap R fun x => ∑ i, f i x where
  map_add := by intros; simp only [(h _).map_add, Finset.sum_add_distrib]
  map_smul := by intros; simp only [(h _).map_smul, Finset.smul_sum]

lemma mul_const {f : E → R} {r : R} (hf : IsLinearMap R f) :
    IsLinearMap R fun x => f x * r :=
  (LinearMap.mulRight R r).isLinear.comp hf

lemma const_mul {f : E → R} {r : R} (hf : IsLinearMap R f) :
    IsLinearMap R fun x => r * f x :=
  (LinearMap.mulLeft R r).isLinear.comp hf

lemma proj {i : ι} : IsLinearMap R fun x : ι → E => x i :=
  (LinearMap.proj (φ := fun _ => E) (R := R) i).isLinear

lemma eval {f : E → ι → F} (h : IsLinearMap R f) (i : ι) :
    IsLinearMap R fun x => f x i :=
  (proj (i := i)).comp h

lemma pi {f : E → ι → F} (h : ∀ i, IsLinearMap R fun x => f x i) :
    IsLinearMap R f :=
  (LinearMap.pi fun i => (h i).mk' _).isLinear

lemma mulVec {κ : Type*} [Fintype ι] {A : Matrix κ ι R} :
    IsLinearMap R fun x => A *ᵥ x :=
  A.mulVecLin.isLinear

lemma map_sum (hf : IsLinearMap R f) (g : ι → E) (s : Finset ι) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  _root_.map_sum (hf.mk' _) g s

lemma ext_single [Finite ι] [DecidableEq ι] {f g : (ι → R) → F}
    (hf : IsLinearMap R f) (hg : IsLinearMap R g)
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) :
    ∀ x, f x = g x := by
  have hh : hf.mk' _ = hg.mk' _ := (Pi.basisFun R ι).ext fun i => by
    rw [Pi.basisFun_apply]
    exact h i
  exact LinearMap.congr_fun hh

end Extensions.IsLinearMap

open Extensions

variable {m n : ℕ}

section
variable {t : T3 n} {r : T4 n} {a b c d : V n}

lemma eval3_linear1 :
    IsLinearMap ℝ fun a => eval3 t a b c :=
  .sum fun _ => .sum fun _ => .sum fun _ =>
    .mul_const (.mul_const (.const_mul .proj))

lemma eval3_linear2 :
    IsLinearMap ℝ fun b => eval3 t a b c :=
  .sum fun _ => .sum fun _ => .sum fun _ =>
    .mul_const (.const_mul .proj)

lemma eval3_linear3 :
    IsLinearMap ℝ fun c => eval3 t a b c :=
  .sum fun _ => .sum fun _ => .sum fun _ =>
    .const_mul .proj

lemma eval4_linear1 :
    IsLinearMap ℝ fun a => eval4 r a b c d :=
  .sum fun _ => .sum fun _ => .sum fun _ => .sum fun _ =>
    .mul_const (.mul_const (.mul_const (.const_mul .proj)))

lemma eval4_linear2 :
    IsLinearMap ℝ fun b => eval4 r a b c d :=
  .sum fun _ => .sum fun _ => .sum fun _ => .sum fun _ =>
    .mul_const (.mul_const (.const_mul .proj))

lemma eval4_linear3 :
    IsLinearMap ℝ fun c => eval4 r a b c d :=
  .sum fun _ => .sum fun _ => .sum fun _ => .sum fun _ =>
    .mul_const (.const_mul .proj)

lemma eval4_linear4 :
    IsLinearMap ℝ fun d => eval4 r a b c d :=
  .sum fun _ => .sum fun _ => .sum fun _ => .sum fun _ =>
    .const_mul .proj

end

lemma eval3_single (t : T3 n) (i j k : Fin n) :
    eval3 t (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = t i j k := by
  simp [eval3, Pi.single_apply, mul_ite]

lemma eval4_single (r : T4 n) (i j k l : Fin n) :
    eval4 r (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      r i j k l := by
  simp [eval4, Pi.single_apply, mul_ite]

lemma eval3_pull3 (t : T3 n) (A : Mat n m) (a b c : V m) :
    eval3 (pull3 t A) a b c = eval3 t (A *ᵥ a) (A *ᵥ b) (A *ᵥ c) := by
  revert c
  refine eval3_linear3.ext_single (eval3_linear3.comp .mulVec) fun k => ?_
  revert b
  refine eval3_linear2.ext_single (eval3_linear2.comp .mulVec) fun j => ?_
  revert a
  refine eval3_linear1.ext_single (eval3_linear1.comp .mulVec) fun i => ?_
  rw [eval3_single, pull3]
  simp only [Matrix.mulVec_single_one]

lemma eval4_pull4 (r : T4 n) (A : Mat n m) (a b c d : V m) :
    eval4 (pull4 r A) a b c d =
      eval4 r (A *ᵥ a) (A *ᵥ b) (A *ᵥ c) (A *ᵥ d) := by
  revert d
  refine eval4_linear4.ext_single (eval4_linear4.comp .mulVec) fun l => ?_
  revert c
  refine eval4_linear3.ext_single (eval4_linear3.comp .mulVec) fun k => ?_
  revert b
  refine eval4_linear2.ext_single (eval4_linear2.comp .mulVec) fun j => ?_
  revert a
  refine eval4_linear1.ext_single (eval4_linear1.comp .mulVec) fun i => ?_
  rw [eval4_single, pull4]
  simp only [Matrix.mulVec_single_one]

lemma pull3_mul {k : ℕ} (t : T3 n) (A : Mat n m) (B : Mat m k) :
    pull3 t (A * B) = pull3 (pull3 t A) B := by
  funext i j l
  exact (eval3_pull3 t A (B.col i) (B.col j) (B.col l)).symm

lemma pull3_one (t : T3 n) : pull3 t 1 = t := by
  funext i j k
  simp only [pull3, ← Matrix.mulVec_single_one, Matrix.one_mulVec, eval3_single]

lemma pull4_mul {k : ℕ} (r : T4 n) (A : Mat n m) (B : Mat m k) :
    pull4 r (A * B) = pull4 (pull4 r A) B := by
  funext i j l p
  exact (eval4_pull4 r A (B.col i) (B.col j) (B.col l) (B.col p)).symm

lemma pull4_one (r : T4 n) : pull4 r 1 = r := by
  funext i j k l
  simp only [pull4, ← Matrix.mulVec_single_one, Matrix.one_mulVec, eval4_single]

lemma bil_linear1 {g : Mat n n} {v : V n} :
    IsLinearMap ℝ fun u => bil g u v :=
  show IsLinearMap ℝ (fun u : V n => ∑ i, u i * (g *ᵥ v) i) from
    .sum fun _ => .mul_const .proj

lemma bil_linear2 {g : Mat n n} {u : V n} :
    IsLinearMap ℝ fun v => bil g u v :=
  show IsLinearMap ℝ (fun v : V n => ∑ i, u i * ∑ j, g i j * v j) from
    .sum fun _ => .const_mul (.sum fun _ => .const_mul .proj)

namespace Coord

variable {g : V n → Mat n n} {x a b : V n}

lemma christApply_linear1 :
    IsLinearMap ℝ fun a => christApply g x a b :=
  .pi fun _ => .sum fun _ => .sum fun _ => .mul_const (.const_mul .proj)

lemma christApply_linear2 :
    IsLinearMap ℝ fun b => christApply g x a b :=
  .pi fun _ => .sum fun _ => .sum fun _ => .const_mul .proj

section
variable (g x)

lemma christApply_single (i j k : Fin n) :
    christApply g x (Pi.single j 1) (Pi.single k 1) i = christ g x i j k := by
  simp [christApply, Pi.single_apply, mul_ite]

lemma christApply_zero_left (w : V n) :
    christApply g x 0 w = 0 :=
  christApply_linear1.map_zero

lemma christApply_zero_right (w : V n) :
    christApply g x w 0 = 0 :=
  christApply_linear2.map_zero

lemma christApply_neg_left (u w : V n) :
    christApply g x (-u) w = -christApply g x u w :=
  christApply_linear1.map_neg u

lemma christApply_neg_right (w u : V n) :
    christApply g x w (-u) = -christApply g x w u :=
  christApply_linear2.map_neg u

lemma christApply_add_left (u v w : V n) :
    christApply g x (u + v) w = christApply g x u w + christApply g x v w :=
  christApply_linear1.map_add u v

lemma christApply_add_right (w u v : V n) :
    christApply g x w (u + v) = christApply g x w u + christApply g x w v :=
  christApply_linear2.map_add u v

lemma christApply_sub_left (u v w : V n) :
    christApply g x (u - v) w = christApply g x u w - christApply g x v w :=
  christApply_linear1.map_sub u v

lemma christApply_sub_right (w u v : V n) :
    christApply g x w (u - v) = christApply g x w u - christApply g x w v :=
  christApply_linear2.map_sub u v

lemma christApply_smul_left (r : ℝ) (u w : V n) :
    christApply g x (r • u) w = r • christApply g x u w :=
  christApply_linear1.map_smul r u

lemma christApply_smul_right (w : V n) (r : ℝ) (u : V n) :
    christApply g x w (r • u) = r • christApply g x w u :=
  christApply_linear2.map_smul r u

lemma christApply_sum_left {ι : Type*} (s : Finset ι) (u : ι → V n) (w : V n) :
    christApply g x (∑ i ∈ s, u i) w = ∑ i ∈ s, christApply g x (u i) w :=
  christApply_linear1.map_sum u s

lemma christApply_sum_right (w : V n) {ι : Type*} (s : Finset ι) (u : ι → V n) :
    christApply g x w (∑ i ∈ s, u i) = ∑ i ∈ s, christApply g x w (u i) :=
  christApply_linear2.map_sum u s

end

variable {c d : V n}

lemma riemannApply_linear1 :
    IsLinearMap ℝ fun a => riemannApply g x a b c d :=
  eval4_linear1

lemma riemannApply_linear2 :
    IsLinearMap ℝ fun b => riemannApply g x a b c d :=
  eval4_linear2

lemma riemannApply_linear3 :
    IsLinearMap ℝ fun c => riemannApply g x a b c d :=
  eval4_linear3

lemma riemannApply_linear4 :
    IsLinearMap ℝ fun d => riemannApply g x a b c d :=
  eval4_linear4

lemma riemannOp_linear1 :
    IsLinearMap ℝ fun a => riemannOp g x a b c :=
  .pi fun i =>
    eval3_linear1 (t := riemannUp g x i)

lemma riemannOp_linear2 :
    IsLinearMap ℝ fun b => riemannOp g x a b c :=
  .pi fun i =>
    eval3_linear2 (t := riemannUp g x i)

lemma riemannOp_linear3 :
    IsLinearMap ℝ fun c => riemannOp g x a b c :=
  .pi fun i =>
    eval3_linear3 (t := riemannUp g x i)

section
variable (g x)

lemma riemannApply_single (i j k l : Fin n) :
    riemannApply g x (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      riemann g x i j k l :=
  eval4_single ..

lemma riemannOp_single (i j k l : Fin n) :
    riemannOp g x (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) i = riemannUp g x i j k l :=
  eval3_single (riemannUp g x i) j k l

lemma bil_riemannOp (a b c d : V n) :
    bil (g x) a (riemannOp g x b c d) = riemannApply g x a b c d := by
  revert a
  refine bil_linear1.ext_single riemannApply_linear1 fun i => ?_
  revert b
  refine (bil_linear2.comp riemannOp_linear1).ext_single riemannApply_linear2 fun j => ?_
  revert c
  refine (bil_linear2.comp riemannOp_linear2).ext_single riemannApply_linear3 fun k => ?_
  revert d
  refine (bil_linear2.comp riemannOp_linear3).ext_single riemannApply_linear4 fun l => ?_
  rw [riemannApply_single, riemann, bil, single_one_dotProduct]
  unfold Matrix.mulVec dotProduct
  simp only [riemannOp_single]

lemma bil_ricci (a b : V n) :
    bil (ricci g x) a b = ∑ i, riemannOp g x a (Pi.single i 1) b i := by
  revert a
  refine bil_linear1.ext_single (.sum fun i => riemannOp_linear1.eval i) fun j => ?_
  revert b
  refine bil_linear2.ext_single (.sum fun i => riemannOp_linear3.eval i) fun l => ?_
  rw [bil, single_one_dotProduct, Matrix.mulVec_single_one]
  rw [Matrix.col_apply, ricci, Matrix.of_apply]
  simp only [riemannOp_single]

end

lemma riemannUp_eq (hg : (g x).det ≠ 0) (i j k l : Fin n) :
    riemannUp g x i j k l = ∑ a, (g x)⁻¹ i a * riemann g x a j k l := by
  let v : V n := fun i => riemannUp g x i j k l
  change v i = ((g x)⁻¹ *ᵥ g x *ᵥ v) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),
    Matrix.one_mulVec]

lemma ricci_eq (hg : (g x).det ≠ 0) (j l : Fin n) :
    ricci g x j l = ∑ k, ∑ i, (g x)⁻¹ k i * riemann g x i j k l := by
  rw [ricci, Matrix.of_apply]
  simp only [← riemannUp_eq hg]

namespace IsMetricAt

variable [CurvatureAPI]

lemma riemannApply_skew_left (hg : IsMetricAt 2 g x) (a b c d : V n) :
    riemannApply g x a b c d = -riemannApply g x b a c d := by
  revert a
  refine riemannApply_linear1.ext_single riemannApply_linear2.neg fun i => ?_
  revert b
  refine riemannApply_linear2.ext_single riemannApply_linear1.neg fun j => ?_
  revert c
  refine riemannApply_linear3.ext_single riemannApply_linear3.neg fun k => ?_
  revert d
  refine riemannApply_linear4.ext_single riemannApply_linear4.neg fun l => ?_
  rw [riemannApply_single, riemannApply_single]
  exact hg.riemann_skew_left i j k l

lemma riemannApply_skew_right (hg : IsMetricAt 2 g x) (a b c d : V n) :
    riemannApply g x a b c d = -riemannApply g x a b d c := by
  revert a
  refine riemannApply_linear1.ext_single riemannApply_linear1.neg fun i => ?_
  revert b
  refine riemannApply_linear2.ext_single riemannApply_linear2.neg fun j => ?_
  revert c
  refine riemannApply_linear3.ext_single riemannApply_linear4.neg fun k => ?_
  revert d
  refine riemannApply_linear4.ext_single riemannApply_linear3.neg fun l => ?_
  rw [riemannApply_single, riemannApply_single]
  exact hg.riemann_skew_right i j k l

lemma riemannApply_swap (hg : IsMetricAt 2 g x) (a b c d : V n) :
    riemannApply g x a b c d = riemannApply g x c d a b := by
  revert a
  refine riemannApply_linear1.ext_single riemannApply_linear3 fun i => ?_
  revert b
  refine riemannApply_linear2.ext_single riemannApply_linear4 fun j => ?_
  revert c
  refine riemannApply_linear3.ext_single riemannApply_linear1 fun k => ?_
  revert d
  refine riemannApply_linear4.ext_single riemannApply_linear2 fun l => ?_
  rw [riemannApply_single, riemannApply_single]
  exact hg.riemann_swap i j k l

end IsMetricAt

end Coord

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
