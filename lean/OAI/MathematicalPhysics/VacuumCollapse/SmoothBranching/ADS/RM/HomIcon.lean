module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomIcon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Exterior algebra for principal symbols and paths (proofs)

Implementation of `IconAPI`. For ADS `xlocal`, coefficient-valued forms in
the gauges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

section
namespace Icon
open scoped VRing

open CEFE Action
open scoped Matrix ComplexConjugate

/-! ## Reducing the real identities to the scalar case

Application of a linear map commutes with the form operations.
-/

section reduction

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {G : Type} [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] G)

@[expose] public def lift1 : Frm E →ₗ[ℝ] Frm G where
  toFun x i := f (x i)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_smul f _ _

@[expose] public def lift2 : Two E →ₗ[ℝ] Two G where
  toFun := map₂ f
  map_add' _ _ := Prod.ext (funext fun _ => map_add f _ _) (funext fun _ => map_add f _ _)
  map_smul' _ _ := Prod.ext (funext fun _ => map_smul f _ _) (funext fun _ => map_smul f _ _)

private theorem ext₀ {x y : E} (h : ∀ f : E →ₗ[ℝ] ℝ, f x = f y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro f
  rw [map_sub, h, sub_self]

private theorem ext₁ {x y : Frm E} (h : ∀ f : E →ₗ[ℝ] ℝ, lift1 f x = lift1 f y) :
    x = y :=
  funext fun i => ext₀ fun f => congrFun (h f) i

private theorem ext₂ {x y : Two E} (h : ∀ f : E →ₗ[ℝ] ℝ, lift2 f x = lift2 f y) :
    x = y :=
  Prod.ext (funext fun i => ext₀ fun f => congrFun (congrArg Prod.fst (h f)) i)
    (funext fun i => ext₀ fun f => congrFun (congrArg Prod.snd (h f)) i)

public theorem lift1_apply (x : Frm E) (i) : lift1 f x i = f (x i) := rfl

public theorem lift2_two (x : Fin 4 → Fin 4 → E) :
    lift2 f (two x) = two fun i j => f (x i j) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

public theorem get_lift2 (x : Two E) (i j) :
    (lift2 f x).get i j = f (x.get i j) := by
  have e := lift2_two f x.get
  rw [x.two_get] at e
  rw [e]
  apply get_two
  intro i j
  rw [x.get_flip, map_neg]

public theorem lift1_tri (x : Fin 4 → Fin 4 → Fin 4 → E) :
    lift1 f (tri x) = tri fun i j k => f (x i j k) := by
  funext i
  fin_cases i <;> rfl

public theorem map_w₀ (ξ) (x : E) : lift1 f (w₀ ξ x) = w₀ ξ (f x) :=
  funext fun i => map_smul f (ξ i) x

public theorem map_w₁ (ξ) (x : Frm E) : lift2 f (w₁ ξ x) = w₁ ξ (lift1 f x) := by
  simp only [w₁, w11, lift2_two, map_sub, map_smul, lift1_apply]

public theorem map_w₂ (ξ) (x : Two E) : lift1 f (w₂ ξ x) = w₂ ξ (lift2 f x) := by
  simp only [w₂, w12, cyc, lift1_tri, map_add, map_smul, get_lift2]

public theorem map_i₁ (v) (x : Frm E) : f (i₁ v x) = i₁ v (lift1 f x) := by
  simp only [i₁, map_sum, map_smul, lift1_apply]

public theorem map_i₂ (v) (x : Two E) : lift1 f (i₂ v x) = i₂ v (lift2 f x) := by
  funext j
  simp only [lift1_apply, i₂, map_sum, map_smul, get_lift2]

public theorem map_i₃ (v) (x : Tri E) : lift2 f (i₃ v x) = i₃ v (lift1 f x) := by
  unfold i₃
  rw [← map_w₁]
  apply Prod.ext <;> funext i <;> exact map_neg f _

private theorem map_push (P) (x : Frm E) : lift1 f (push P x) = push P (lift1 f x) := by
  funext j
  simp only [lift1_apply, push, sum4_eq, map_sum, map_smul]

public theorem map_pull₁ (P) (x : Frm E) : lift1 f (pull₁ P x) = pull₁ P (lift1 f x) :=
  map_push _ _ _

public theorem map_pull₂ (P) (x : Two E) : lift2 f (pull₂ P x) = pull₂ P (lift2 f x) := by
  simp only [pull₂, lift2_two, sum4_eq, map_sum, map_smul, get_lift2]

public theorem map_pull₃ (P) (x : Tri E) : lift1 f (pull₃ P x) = pull₃ P (lift1 f x) :=
  map_push _ _ _

end reduction

/-! ## Real identities

In the scalar case we use polynomial identities.
-/

section real

local macro "to_coeff" : tactic => `(tactic|
  (first | apply ext₁ | apply ext₂ | apply ext₀)
  <;> intro
  <;> simp only [map_add, map_smul, map_zero, map_w₀, map_w₁, map_w₂,
        map_i₁, map_i₂, map_i₃, map_pull₁, map_pull₂, map_pull₃])

-- Sums over Fin were used for some of the definitions; use
-- explicit sums for polynomial checking.

local macro "to_poly" : tactic => `(tactic|
  (to_coeff
   try simp only [← push_eq_mulVec, pull₃, adj_eq, i₁, i₂, dotProduct, ← sum4_eq]))

variable (E : Type) [AddCommGroup E] [Module ℝ E]

private theorem test₀ (x : E) (h : ∀ ξ, w₀ ξ x = 0) : x = 0 := by
  simpa only [w₀, one_smul, Pi.zero_apply] using congrFun (h fun _ => 1) 0

private theorem test₁ (x : Frm E) (h : ∀ ξ, w₁ ξ x = 0) : x = 0 := by
  apply ext₁
  intro f
  rw [map_zero]
  have t ξ : w₁ ξ (lift1 f x) = 0 := by rw [← map_w₁, h, map_zero]
  change lift1 f x = 0
  vring_mod [t (row4 1 0 0 0), t (row4 0 1 0 0)]

private theorem test₂ (x : Two E) (h : ∀ ξ, w₂ ξ x = 0) : x = 0 := by
  apply ext₂
  intro f
  rw [map_zero]
  have t ξ : w₂ ξ (lift2 f x) = 0 := by rw [← map_w₂, h, map_zero]
  change lift2 f x = 0
  vring_mod [t (row4 1 0 0 0), t (row4 0 1 0 0), t (row4 0 0 1 0)]

private theorem makeReal : RealFacts E where
  w₀_bil := by constructor <;> intros <;> to_poly <;> vring
  w₁_bil := by constructor <;> intros <;> to_poly <;> vring
  w₂_bil := by constructor <;> intros <;> to_poly <;> vring
  i₁_bil := by constructor <;> intros <;> to_poly <;> vring
  i₂_bil := by constructor <;> intros <;> to_poly <;> vring
  i₃_bil := by constructor <;> intros <;> to_poly <;> vring
  ww₀ _ _ := by to_poly; vring
  ww₁ _ _ := by to_poly; vring
  cartan₀ _ _ _ := by to_poly; vring
  cartan₁ _ _ _ := by to_poly; vring
  cartan₂ _ _ _ := by to_poly; vring
  test₀ := test₀ E
  test₁ := test₁ E
  test₂ := test₂ E
  w₀_pull P v _ := by to_poly; vring_mod [P, v]
  w₁_pull P v _ := by to_poly; vring_mod [P, v]
  w₂_pull P v _ := by to_poly; vring_mod [P, v]
  i₁_pull P v _ := by to_poly; vring_mod [P, v]
  i₂_pull P v _ := by to_poly; vring_mod [P, v]
  i₃_pull P v _ := by to_poly; vring_mod [P, v]
  rank₁ _ _ _ _ := by to_poly; vring
  rank₂ P v ξ _ := by to_poly; vring_mod [ξ, v, P]
  rank₃ P v ξ _ := by to_poly; vring_mod [ξ, v, P]

end real

section packing

/-! ## Packing the real operations in bases -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I J : Type} [Fintype I] [Fintype J]

open scoped FastInstances FastInstances.Normed

variable (d : E ≃ₗ[ℝ] (I → ℝ))

private theorem basis_unit (i j : I) :
    (d (Pack.vector d i) j : ℂ) = Micro.unit i j := by
  classical
  rw [Pack.apply_vector, Micro.unit_apply]
  split <;> [exact Complex.ofReal_one; exact Complex.ofReal_zero]

private theorem pack_w₀ (ξ) :
    Pack.matrix d (Pack.one d) (w₀ ξ) = wedge₀ (cx ξ) := by
  refine Matrix.ext fun j i => ?_
  rw [Pack.matrix_apply]
  change (d (ξ j.1 • Pack.vector d i) j.2 : ℂ) = cx ξ j.1 * Micro.unit i j.2
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, basis_unit]
  rfl

private theorem pack_w₁_label (ξ) (x : Frm E) (j) :
    Pack.two d (w₁ ξ x) j =
      let (a, b, k) := twoLabel j
      ξ a * Pack.one d x (b, k) - ξ b * Pack.one d x (a, k) := by
  have direct a b k :
      d (ξ a • x b - ξ b • x a) k =
        ξ a * Pack.one d x (b, k) - ξ b * Pack.one d x (a, k) := by
    rw [map_sub, map_smul, map_smul]
    rfl
  rcases j with ⟨⟨a, k⟩⟩ | ⟨⟨a, k⟩⟩
  · exact direct 0 a.succ k
  fin_cases a
  · exact direct 2 3 k
  · exact direct 3 1 k
  · exact direct 1 2 k

private theorem pack_w₁ (ξ) :
    Pack.matrix (Pack.one d) (Pack.two d) (w₁ ξ) = wedge₁ (cx ξ) := by
  refine Matrix.ext fun j i => ?_
  rw [Pack.matrix_apply, pack_w₁_label, wedge₁, Matrix.of_apply]
  rcases twoLabel j with ⟨a, b, k⟩
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, basis_unit, cx]

private theorem pack_neg_swap (x : Two E) (j) :
    Pack.two d (-x.2, -x.1) j = -Pack.two d x (Sum.swap j) := by
  change Pack.two d (-(x.2, x.1)) j = _
  rw [map_neg]
  cases j <;> rfl

private theorem pack_i₃ (v) :
    Pack.matrix (Pack.one d) (Pack.two d) (i₃ v) = icon₃ (cx v) := by
  refine Matrix.ext fun j i => ?_
  change _ = -wedge₁ (cx v) (Sum.swap j) i
  rw [← pack_w₁ d, Pack.matrix_apply, Pack.matrix_apply]
  unfold i₃
  rw [pack_neg_swap, Complex.ofReal_neg]

/-! The remaining three matrices follow by transpose. -/

private theorem lin {a : V 4 → E → F} (ha : IsBilinearMap ℝ a) (v) :
    IsLinearMap ℝ (a v) :=
  ⟨ha.add_right v, fun c => ha.smul_right c v⟩

private def coord (i : I) : E →ₗ[ℝ] ℝ :=
  LinearMap.proj i ∘ₗ d.toLinearMap

private def dotTwo (x y : Two ℝ) :=
  sum3 (fun j => x.1 j * y.1 j) + sum3 (fun j => x.2 j * y.2 j)

private theorem dot_zero_form (x y : E) :
    d x ⬝ᵥ d y = ∑ i, coord d i x * coord d i y := rfl

private theorem dot_one_form (x y : Frm E) :
    Pack.one d x ⬝ᵥ Pack.one d y =
      ∑ i, lift1 (coord d i) x ⬝ᵥ lift1 (coord d i) y := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem dot_two_form (x y : Two E) :
    Pack.two d x ⬝ᵥ Pack.two d y =
      ∑ i, dotTwo (lift2 (coord d i) x) (lift2 (coord d i) y) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, dotTwo,
    sum3_eq, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

attribute [local irreducible] coord

private theorem makePack : PackFacts d where
  w₀_mat := pack_w₀ d
  w₁_mat := pack_w₁ d
  i₃_mat := pack_i₃ d
  i₁_mat v := by
    rw [icon₁, ← pack_w₀ d]
    refine (Pack.matrix_transpose _ _
      (lin (makeReal E).w₀_bil v) (lin (makeReal E).i₁_bil v) fun x y => ?_).symm
    rw [dot_one_form, dot_zero_form]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_w₀, map_i₁]
    simp only [i₁, dotProduct, ← sum4_eq]
    vring
  i₂_mat v := by
    rw [icon₂, ← pack_w₁ d]
    refine (Pack.matrix_transpose _ _
      (lin (makeReal E).w₁_bil v) (lin (makeReal E).i₂_bil v) fun x y => ?_).symm
    rw [dot_two_form, dot_one_form]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_w₁, map_i₂]
    simp only [i₂, dotProduct, ← sum4_eq]
    vring
  w₂_mat v := by
    change _ = (icon₃ (cx v))ᵀ
    rw [← pack_i₃ d]
    refine (Pack.matrix_transpose _ _
      (lin (makeReal E).i₃_bil v) (lin (makeReal E).w₂_bil v) fun x y => ?_).symm
    rw [dot_two_form, dot_one_form]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_i₃, map_w₂, dotProduct, ← sum4_eq]
    vring

end packing

/-! ## Complex matrix identities by linearity -/

private abbrev Cov := Fin 4 → ℂ

section extend

-- Complexifying square-zero and Cartan identities.

private theorem decomp (v : Cov) : ∃ x y, v = cx x + Complex.I • cx y := by
  refine ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => ?_⟩
  change v i = _ + Complex.I * _
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

variable {I J K : Type}

private theorem sq_extend [Fintype J]
    {f : Cov → Matrix K J ℂ} {g : Cov → Matrix J I ℂ}
    (hf : IsLinearMap ℂ f) (hg : IsLinearMap ℂ g)
    (h : ∀ ξ, f (cx ξ) * g (cx ξ) = 0) (v) :
    f v * g v = 0 := by
  obtain ⟨x, y, rfl⟩ := decomp v
  have anti := h (x + y)
  have add : cx (x + y) = cx x + cx y :=
    funext fun i => Complex.ofReal_add _ _
  rw [add, hf.map_add, hg.map_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, h, h, zero_add, add_zero] at anti
  rw [hf.map_add, hg.map_add, hf.map_smul, hg.map_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, h, h,
    smul_zero, smul_zero, zero_add, add_zero, ← smul_add, anti, smul_zero]

variable [DecidableEq I] [Fintype J] [Fintype K]
variable {a : Cov → Matrix I J ℂ} {b : Cov → Matrix J I ℂ}

private theorem cartan₀_extend (ha : IsLinearMap ℂ a) (hb : IsLinearMap ℂ b)
    (h : ∀ ξ v, a (cx v) * b (cx ξ) = (cx ξ ⬝ᵥ cx v) • 1) (ξ v) :
    a v * b ξ = (ξ ⬝ᵥ v) • 1 := by
  have k u : a (cx u) * b ξ = (ξ ⬝ᵥ cx u) • 1 := by
    obtain ⟨x, y, rfl⟩ := decomp ξ
    rw [hb.map_add, hb.map_smul, Matrix.mul_add, Matrix.mul_smul,
      h, h, add_dotProduct, smul_dotProduct, smul_eq_mul, add_smul, mul_smul]
  obtain ⟨x, y, rfl⟩ := decomp v
  rw [ha.map_add, ha.map_smul, Matrix.add_mul, Matrix.smul_mul,
    k, k, dotProduct_add, dotProduct_smul, smul_eq_mul, add_smul, mul_smul]

private theorem cartan_extend (ha : IsLinearMap ℂ a) (hb : IsLinearMap ℂ b)
    {c : Cov → Matrix I K ℂ} {d : Cov → Matrix K I ℂ}
    (hc : IsLinearMap ℂ c) (hd : IsLinearMap ℂ d)
    (h : ∀ ξ v, a (cx v) * b (cx ξ) + c (cx ξ) * d (cx v) = (cx ξ ⬝ᵥ cx v) • 1)
    (ξ v) :
    a v * b ξ + c ξ * d v = (ξ ⬝ᵥ v) • 1 := by
  have k u : a (cx u) * b ξ + c ξ * d (cx u) = (ξ ⬝ᵥ cx u) • 1 := by
    obtain ⟨x, y, rfl⟩ := decomp ξ
    rw [hb.map_add, hb.map_smul, hc.map_add, hc.map_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      add_add_add_comm, ← smul_add, h, h,
      add_dotProduct, smul_dotProduct, smul_eq_mul, add_smul, mul_smul]
  obtain ⟨x, y, rfl⟩ := decomp v
  rw [ha.map_add, ha.map_smul, hd.map_add, hd.map_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    add_add_add_comm, ← smul_add, k, k,
    dotProduct_add, dotProduct_smul, smul_eq_mul, add_smul, mul_smul]

end extend

section linMat

variable (I : Type)

/-! Linearity and reality of the coefficients. -/

private theorem wedge₀_lin : IsLinearMap ℂ (wedge₀ (I := I)) where
  map_add _ _ := Matrix.ext fun _ _ => add_mul _ _ _
  map_smul _ _ := Matrix.ext fun _ _ => mul_assoc _ _ _

private theorem wedge₁_lin : IsLinearMap ℂ (wedge₁ (I := I)) where
  map_add v w := by
    refine Matrix.ext fun i j => ?_
    simp only [wedge₁, Matrix.of_apply, Matrix.add_apply]
    rcases twoLabel i with ⟨a, b, k⟩
    simp only [Pi.add_apply, add_mul]
    exact add_sub_add_comm _ _ _ _
  map_smul z v := by
    refine Matrix.ext fun i j => ?_
    simp only [wedge₁, Matrix.of_apply, Matrix.smul_apply]
    rcases twoLabel i with ⟨a, b, k⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sub]

private theorem wedge₂_lin : IsLinearMap ℂ (wedge₂ (I := I)) where
  map_add v w := by
    refine Matrix.ext fun i j => ?_
    simp only [wedge₂, Matrix.of_apply, (wedge₁_lin I).map_add, Matrix.add_apply]
    exact neg_add _ _
  map_smul z v := by
    refine Matrix.ext fun i j => ?_
    simp only [wedge₂, Matrix.of_apply, (wedge₁_lin I).map_smul, Matrix.smul_apply, smul_neg]

private theorem lin_transpose {J K : Type} {f : Cov → Matrix J K ℂ} (h : IsLinearMap ℂ f) :
    IsLinearMap ℂ (fun v => (f v)ᵀ) :=
  ⟨fun x y => congrArg Matrix.transpose (h.map_add x y),
    fun z x => congrArg Matrix.transpose (h.map_smul z x)⟩

private theorem icon₁_lin : IsLinearMap ℂ (icon₁ (I := I)) :=
  lin_transpose (wedge₀_lin I)

private theorem icon₂_lin : IsLinearMap ℂ (icon₂ (I := I)) :=
  lin_transpose (wedge₁_lin I)

private theorem icon₃_lin : IsLinearMap ℂ (icon₃ (I := I)) :=
  lin_transpose (wedge₂_lin I)

private theorem conj_unit {J : Type} (j k : J) :
    conj (Micro.unit j k) = Micro.unit j k := by
  classical
  rw [Micro.unit_apply]
  split <;> [exact map_one _; exact map_zero _]

private theorem wedge₀_conj (v) :
    (wedge₀ (I := I) v).map conj = wedge₀ (star v) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, wedge₀, Matrix.of_apply, map_mul, conj_unit]
  rfl

private theorem wedge₁_conj (v) :
    (wedge₁ (I := I) v).map conj = wedge₁ (star v) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, wedge₁, Matrix.of_apply]
  rcases twoLabel i with ⟨a, b, k⟩
  simp only [map_sub, map_mul, conj_unit]
  rfl

private theorem wedge₂_conj (v) :
    (wedge₂ (I := I) v).map conj = wedge₂ (star v) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, wedge₂, Matrix.of_apply, map_neg]
  rw [← wedge₁_conj]
  rfl

end linMat

/-! Cartan and square-zero via packing with coefficients in
the space of real `I`-tuples. -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I J : Type}
variable (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))

private theorem matrix_zero {f : E → F} (h : ∀ x, f x = 0) :
    Pack.matrix d e f = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Pack.matrix_apply, h, map_zero, Pi.zero_apply, Complex.ofReal_zero]
  rfl

private theorem matrix_sum {f g : E → E} :
    Pack.matrix d d f + Pack.matrix d d g = Pack.matrix d d (fun x => f x + g x) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Pack.matrix_apply, Pack.matrix_apply, Pack.matrix_apply,
    map_add, Pi.add_apply, Complex.ofReal_add]

private theorem matrix_scalar [DecidableEq I] {ξ v} {f : E → E}
    (h : ∀ x, f x = (ξ ⬝ᵥ v : ℝ) • x) :
    Pack.matrix d d f = (cx ξ ⬝ᵥ cx v) • 1 := by
  have eq : cx ξ ⬝ᵥ cx v = ↑(ξ ⬝ᵥ v : ℝ) := by
    simp only [cx, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [eq, ← Pack.matrix_id d]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, Pack.matrix_apply, Pack.matrix_apply, h, map_smul,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rfl

end

variable (I : Type) [Fintype I]

open scoped FastInstances FastInstances.Normed

private def basis : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
  LinearEquiv.refl _ _

private theorem wedge₀_sq (v) : wedge₁ (I := I) v * wedge₀ (I := I) v = 0 := by
  refine sq_extend (wedge₁_lin I) (wedge₀_lin I) (fun ξ => ?_) v
  have p := makePack (basis I)
  have r := makeReal (I → ℝ)
  rw [← p.w₁_mat, ← p.w₀_mat, ← Pack.matrix_comp _ _ _ (lin r.w₁_bil ξ)]
  exact matrix_zero _ _ (r.ww₀ ξ)

private theorem wedge₁_sq (v) : wedge₂ (I := I) v * wedge₁ (I := I) v = 0 := by
  refine sq_extend (wedge₂_lin I) (wedge₁_lin I) (fun ξ => ?_) v
  have p := makePack (basis I)
  have r := makeReal (I → ℝ)
  rw [← p.w₂_mat, ← p.w₁_mat, ← Pack.matrix_comp _ _ _ (lin r.w₂_bil ξ)]
  exact matrix_zero _ _ (r.ww₁ ξ)

private theorem makeMat : MatFacts I where
  wedge₀_lin := wedge₀_lin I
  wedge₁_lin := wedge₁_lin I
  wedge₂_lin := wedge₂_lin I
  icon₁_lin := icon₁_lin I
  icon₂_lin := icon₂_lin I
  icon₃_lin := icon₃_lin I
  wedge₀_conj := wedge₀_conj I
  wedge₁_conj := wedge₁_conj I
  wedge₂_conj := wedge₂_conj I
  icon₁_conj v := congrArg Matrix.transpose (wedge₀_conj I v)
  icon₂_conj v := congrArg Matrix.transpose (wedge₁_conj I v)
  icon₃_conj v := congrArg Matrix.transpose (wedge₂_conj I v)
  wedge₀_sq := wedge₀_sq I
  wedge₁_sq := wedge₁_sq I
  icon₂_sq _ := by rw [icon₁, icon₂, ← Matrix.transpose_mul, wedge₀_sq, Matrix.transpose_zero]
  icon₃_sq _ := by rw [icon₂, icon₃, ← Matrix.transpose_mul, wedge₁_sq, Matrix.transpose_zero]
  cartan₀ := by
    intro
    apply cartan₀_extend (icon₁_lin I) (wedge₀_lin I)
    intro ξ v
    have p := makePack (basis I)
    have r := makeReal (I → ℝ)
    rw [← p.i₁_mat, ← p.w₀_mat, ← Pack.matrix_comp _ _ _ (lin r.i₁_bil v)]
    exact matrix_scalar _ (r.cartan₀ ξ v)
  cartan₁ := by
    intro
    apply cartan_extend (icon₂_lin I) (wedge₁_lin I) (wedge₀_lin I) (icon₁_lin I)
    intro ξ v
    have p := makePack (basis I)
    have r := makeReal (I → ℝ)
    rw [← p.i₂_mat, ← p.w₁_mat, ← p.w₀_mat, ← p.i₁_mat,
      ← Pack.matrix_comp _ _ _ (lin r.i₂_bil v),
      ← Pack.matrix_comp _ _ _ (lin r.w₀_bil ξ),
      matrix_sum]
    exact matrix_scalar _ (r.cartan₁ ξ v)
  cartan₂ := by
    intro
    apply cartan_extend (icon₃_lin I) (wedge₂_lin I) (wedge₁_lin I) (icon₂_lin I)
    intro ξ v
    have p := makePack (basis I)
    have r := makeReal (I → ℝ)
    rw [← p.i₃_mat, ← p.w₂_mat, ← p.w₁_mat, ← p.i₂_mat,
      ← Pack.matrix_comp _ _ _ (lin r.i₃_bil v),
      ← Pack.matrix_comp _ _ _ (lin r.w₁_bil ξ),
      matrix_sum]
    exact matrix_scalar _ (r.cartan₂ ξ v)

end Icon
end

public theorem makeIconAPI : IconAPI :=
  ⟨Icon.makeReal, Icon.makeMat, Icon.makePack⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeIconAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
