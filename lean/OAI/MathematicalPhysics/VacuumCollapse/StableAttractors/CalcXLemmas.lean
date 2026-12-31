module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate and length lemmas

The Euclidean norm denoted `len` on coordinate spaces is the norm pulled
back by `toEuclid`, the canonical equivalence to Euclidean space.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section

set_option autoImplicit false

variable {ι : Type*}

/-- Canonical identification with Euclidean space. -/
def toEuclid : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm

@[simp] lemma ofLp_toEuclid (x : ι → ℝ) : (toEuclid x).ofLp = x := rfl
lemma toEuclid_symm_apply (x : EuclideanSpace ℝ ι) :
    toEuclid.symm x = x.ofLp := rfl

variable [Fintype ι]

lemma len_eq (x : ι → ℝ) : len x = ‖toEuclid x‖ := by
  simp only [len, EuclideanSpace.norm_eq, ofLp_toEuclid, Real.norm_eq_abs, sq_abs]

@[simp] lemma norm_toEuclid (x : ι → ℝ) : ‖toEuclid x‖ = len x := (len_eq x).symm

@[simp] lemma inner_toEuclid (x y : ι → ℝ) :
    inner ℝ (toEuclid x) (toEuclid y) = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclid, ofLp_toEuclid,
    star_trivial, dotProduct_comm]

lemma len_nonneg (x : ι → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

@[simp] lemma abs_len (x : ι → ℝ) : |len x| = len x := abs_of_nonneg (len_nonneg x)

lemma len_sq (x : ι → ℝ) : len x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma len_sq_dot (x : ι → ℝ) : len x ^ 2 = x ⬝ᵥ x := by
  rw [len_sq]
  simp only [pow_two, dotProduct]

@[simp] lemma len_eq_zero {x : ι → ℝ} : len x = 0 ↔ x = 0 := by
  rw [len_eq, norm_eq_zero, map_eq_zero_iff _ toEuclid.injective]

lemma len_ne_zero {x : ι → ℝ} : len x ≠ 0 ↔ x ≠ 0 := not_congr len_eq_zero

lemma len_pos {x : ι → ℝ} : 0 < len x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, len_ne_zero, and_iff_right (len_nonneg _)]

@[simp] lemma len_zero : len (0 : ι → ℝ) = 0 := len_eq_zero.mpr rfl

@[simp] lemma len_neg (x : ι → ℝ) : len (-x) = len x := by
  rw [len_eq, map_neg, norm_neg, norm_toEuclid]

@[simp] lemma len_smul (a : ℝ) (x : ι → ℝ) : len (a • x) = |a| * len x := by
  rw [len_eq, map_smul, norm_smul, Real.norm_eq_abs, norm_toEuclid]

lemma abs_dot_le (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ len x * len y := by
  rw [← inner_toEuclid, len_eq, len_eq]
  exact abs_real_inner_le_norm _ _

lemma dot_le (x y : ι → ℝ) : x ⬝ᵥ y ≤ len x * len y :=
  (le_abs_self _).trans (abs_dot_le x y)

lemma len_add_le (x y : ι → ℝ) : len (x + y) ≤ len x + len y := by
  rw [len_eq, map_add, len_eq, len_eq]
  exact norm_add_le _ _

lemma len_sub_le (x y : ι → ℝ) : len (x - y) ≤ len x + len y := by
  rw [len_eq, map_sub, len_eq, len_eq]
  exact norm_sub_le _ _

lemma abs_len_sub_len_le (x y : ι → ℝ) : |len x - len y| ≤ len (x - y) := by
  rw [len_eq, len_eq, len_eq, map_sub]
  exact abs_norm_sub_norm_le _ _

lemma len_sub_rev (x y : ι → ℝ) : len (x - y) = len (y - x) := by
  rw [← len_neg, neg_sub]

lemma len_sum_le {α : Type*} (s : Finset α) (x : α → ι → ℝ) :
    len (∑ i ∈ s, x i) ≤ ∑ i ∈ s, len (x i) := by
  simp only [len_eq, map_sum]
  exact norm_sum_le _ _

lemma len_add_sq (x y : ι → ℝ) :
    len (x + y)^2 = len x^2 + 2 * (x ⬝ᵥ y) + len y^2 := by
  rw [len_eq, map_add, norm_add_sq_real, norm_toEuclid, inner_toEuclid, norm_toEuclid]

lemma len_sub_sq (x y : ι → ℝ) :
    len (x - y)^2 = len x^2 - 2 * (x ⬝ᵥ y) + len y^2 := by
  rw [len_eq, map_sub, norm_sub_sq_real, norm_toEuclid, inner_toEuclid, norm_toEuclid]

lemma norm_apply_le_len (x : ι → ℝ) (i : ι) : ‖x i‖ ≤ len x := by
  rw [len_eq]
  exact PiLp.norm_apply_le (toEuclid x) i

lemma abs_apply_le_len (x : ι → ℝ) (i : ι) : |x i| ≤ len x := norm_apply_le_len x i

lemma norm_le_len (x : ι → ℝ) : ‖x‖ ≤ len x :=
  (pi_norm_le_iff_of_nonneg (len_nonneg x)).mpr (norm_apply_le_len x)

lemma len_le (x : ι → ℝ) : len x ≤ √(Fintype.card ι) * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc
    _ ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma len_le_double {n : ℕ} (x : X n) (hn : n ≤ 4 := by decide) :
    len x ≤ 2 * ‖x‖ := by
  refine (len_le x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  rw [Fintype.card_fin, Real.sqrt_le_left (by norm_num)]
  norm_num
  exact_mod_cast hn

@[simp] lemma len_single [DecidableEq ι] (i : ι) (a : ℝ) :
    len (Pi.single i a : ι → ℝ) = |a| := by
  unfold len
  rw [Finset.sum_eq_single i, Pi.single_eq_same, Real.sqrt_sq_eq_abs]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, sq, zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

section Calculus
variable {n : WithTop ℕ∞}

@[fun_prop] lemma continuous_len : Continuous (len : (ι → ℝ) → ℝ) := by
  rw [funext len_eq]
  exact toEuclid.continuous.norm

@[fun_prop] lemma contDiffAt_len {x : ι → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n len x := by
  rw [funext len_eq]
  exact ((toEuclid (ι := ι)).contDiff.contDiffAt).norm ℝ
    ((map_ne_zero_iff _ toEuclid.injective).mpr hx)

@[fun_prop] lemma differentiableAt_len {x : ι → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ len x :=
  (contDiffAt_len hx).differentiableAt (n := 1) (by trivial)

lemma contDiff_len_sq : ContDiff ℝ n (fun x : ι → ℝ => len x ^ 2) := by
  simp only [len_eq]
  exact (toEuclid (ι := ι)).contDiff.norm_sq ℝ

@[fun_prop] lemma contDiff_dot : ContDiff ℝ n
    (fun x : (ι → ℝ) × (ι → ℝ) => x.1 ⬝ᵥ x.2) := by
  simp only [← inner_toEuclid]
  exact ContDiff.inner ℝ ((toEuclid (ι := ι)).contDiff.comp contDiff_fst)
    ((toEuclid (ι := ι)).contDiff.comp contDiff_snd)

@[fun_prop] lemma differentiable_dot : Differentiable ℝ
    (fun x : (ι → ℝ) × (ι → ℝ) => x.1 ⬝ᵥ x.2) :=
  (contDiff_dot (n := 1)).differentiable (by trivial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ι → ℝ} {x : E}

lemma fderiv_dot (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => f y ⬝ᵥ g y) x v =
      f x ⬝ᵥ (fderiv ℝ g x v) + (fderiv ℝ f x v) ⬝ᵥ g x := by
  have F := (toEuclid (ι := ι)).hasFDerivAt.comp x hf.hasFDerivAt
  have G := (toEuclid (ι := ι)).hasFDerivAt.comp x hg.hasFDerivAt
  simp only [← inner_toEuclid]
  refine (fderiv_inner_apply ℝ F.differentiableAt G.differentiableAt v).trans ?_
  rw [F.fderiv, G.fderiv]
  rfl

lemma fderiv_len_sq_comp (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => len (f y) ^ 2) x v =
      2 * (f x ⬝ᵥ (fderiv ℝ f x v)) := by
  simp only [len_sq_dot]
  rw [fderiv_dot hf hf, two_mul, dotProduct_comm (fderiv ℝ f x v)]

lemma fderiv_len_comp (hf : DifferentiableAt ℝ f x) (h : f x ≠ 0) (v : E) :
    fderiv ℝ (fun y => len (f y)) x v =
      (f x ⬝ᵥ (fderiv ℝ f x v)) / len (f x) := by
  have hl : DifferentiableAt ℝ (fun y => len (f y)) x :=
    (differentiableAt_len h).comp x hf
  have hs := fderiv_len_sq_comp hf v
  simp only [sq, fderiv_fun_mul hl hl, add_apply,
    smul_apply, smul_eq_mul, ← two_mul] at hs
  exact (eq_div_iff (len_ne_zero.mpr h)).mpr (by
    rw [mul_comm]
    exact mul_left_cancel₀ two_ne_zero hs)

lemma fderiv_len {x : ι → ℝ} (h : x ≠ 0) (v : ι → ℝ) :
    fderiv ℝ len x v = (x ⬝ᵥ v) / len x := by
  simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using
    fderiv_len_comp differentiableAt_id h v

end Calculus

namespace X

variable {d : ℕ}

@[simp] lemma cons_zero (t : ℝ) (x : X d) : cons t x 0 = t := by
  simp only [cons, Fin.cons_zero]

@[simp] lemma cons_succ (t : ℝ) (x : X d) (i : Fin d) :
    cons t x i.succ = x i := by simp only [cons, Fin.cons_succ]

lemma tail_apply (x : X (d+1)) (i : Fin d) : tail x i = x i.succ := rfl

@[simp] lemma cons_tail (x : X (d+1)) : cons (x 0) (tail x) = x := Fin.cons_self_tail _

@[simp] lemma tail_cons (t : ℝ) (x : X d) : tail (cons t x) = x :=
  funext (cons_succ t x)

lemma ext_tail {x y : X (d+1)} (h : x 0 = y 0) (h' : tail x = tail y) : x = y := by
  calc x = _ := (cons_tail x).symm
       _ = y := by rw [h, h', cons_tail]

@[simp] lemma tail_zero : tail (0 : X (d+1)) = 0 := rfl
@[simp] lemma tail_add (x y : X (d+1)) : tail (x+y) = tail x + tail y := rfl
@[simp] lemma tail_sub (x y : X (d+1)) : tail (x-y) = tail x - tail y := rfl

@[simp] lemma tail_neg (x : X (d+1)) : tail (-x) = -tail x := rfl
@[simp] lemma tail_smul (a : ℝ) (x : X (d+1)) : tail (a • x) = a • tail x := rfl

@[simp] lemma cons_zero_zero : cons 0 (0 : X d) = 0 := cons_tail (0 : X (d+1))

lemma cons_add (t s : ℝ) (x y : X d) :
    cons (t+s) (x+y) = cons t x + cons s y := by apply ext_tail <;> simp

lemma cons_sub (t s : ℝ) (x y : X d) :
    cons (t-s) (x-y) = cons t x - cons s y := by apply ext_tail <;> simp

lemma cons_neg (t : ℝ) (x : X d) :
    cons (-t) (-x) = -cons t x := by apply ext_tail <;> simp

lemma cons_smul (a t : ℝ) (x : X d) :
    cons (a*t) (a • x) = a • cons t x := by apply ext_tail <;> simp

lemma norm_tail_le (x : X (d+1)) : ‖tail x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x i.succ

lemma norm_cons (t : ℝ) (x : X d) : ‖cons t x‖ = max ‖t‖ ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg t).trans (le_max_left _ _))).mpr
    intro i
    cases i using Fin.cases with
    | zero => rw [cons_zero]; exact le_max_left _ _
    | succ i => rw [cons_succ]; exact (norm_le_pi_norm x i).trans (le_max_right _ _)
  · simpa using max_le (norm_le_pi_norm (cons t x) 0) (norm_tail_le (cons t x))

/-- Canonical isometry, concatenating coordinates. -/
def consEquiv (d : ℕ) : ℝ × X d ≃ₗᵢ[ℝ] X (d+1) where
  toFun x := cons x.1 x.2
  invFun x := (x 0, tail x)
  left_inv x := Prod.ext (cons_zero x.1 x.2) (tail_cons x.1 x.2)
  right_inv := cons_tail
  map_add' _ _ := cons_add _ _ _ _
  map_smul' _ _ := cons_smul _ _ _
  norm_map' _ := norm_cons _ _

lemma consEquiv_apply (x : ℝ × X d) :
    consEquiv d x = cons x.1 x.2 := rfl

lemma consEquiv_symm_apply (x : X (d+1)) :
    (consEquiv d).symm x = (x 0, tail x) := rfl

/-- Forget coordinate 0, as a continuous linear map. -/
def tailL (d : ℕ) : X (d+1) →L[ℝ] X d :=
  (ContinuousLinearMap.snd ℝ ℝ (X d)).comp
    (consEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma tailL_apply (x : X (d+1)) : tailL d x = tail x := rfl

lemma dot_tail (x y : X (d+1)) :
    x ⬝ᵥ y = x 0 * y 0 + tail x ⬝ᵥ tail y := Fin.sum_univ_succ _

lemma dot_cons (t s : ℝ) (x y : X d) :
    cons t x ⬝ᵥ cons s y = t * s + x ⬝ᵥ y := by
  rw [dot_tail, cons_zero, cons_zero, tail_cons, tail_cons]

lemma len_sq_tail (x : X (d+1)) : len x ^ 2 = x 0 ^ 2 + len (tail x) ^ 2 := by
  rw [len_sq_dot, dot_tail, sq, len_sq_dot]

lemma len_sq_cons (t : ℝ) (x : X d) : len (cons t x)^2 = t^2 + len x^2 := by
  rw [len_sq_tail, cons_zero, tail_cons]

lemma len_tail_le (x : X (d+1)) : len (tail x) ≤ len x := by
  rw [← sq_le_sq₀ (len_nonneg _) (len_nonneg _), len_sq_tail x]
  exact le_add_of_nonneg_left (sq_nonneg _)

@[fun_prop] lemma continuous_tail : Continuous (tail : X (d+1) → X d) :=
  (tailL d).continuous

@[fun_prop] lemma continuous_cons : Continuous (fun x : ℝ × X d => cons x.1 x.2) :=
  (consEquiv d).continuous

@[fun_prop] lemma differentiable_tail : Differentiable ℝ (tail : X (d+1) → X d) :=
  (tailL d).differentiable

@[fun_prop] lemma differentiable_cons :
    Differentiable ℝ (fun x : ℝ × X d => cons x.1 x.2) :=
  (consEquiv d).toContinuousLinearEquiv.differentiable

@[fun_prop] lemma contDiff_tail {n : WithTop ℕ∞} :
    ContDiff ℝ n (tail : X (d+1) → X d) :=
  (tailL d).contDiff

@[fun_prop] lemma contDiff_cons {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ × X d => cons x.1 x.2) :=
  (consEquiv d).toContinuousLinearEquiv.contDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma fderiv_tail {f : E → X (d+1)} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => tail (f y)) x v = tail (fderiv ℝ f x v) := by
  exact DFunLike.congr_fun ((tailL d).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

lemma fderiv_cons {f : E → ℝ} {g : E → X d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => cons (f y) (g y)) x v =
      cons (fderiv ℝ f x v) (fderiv ℝ g x v) := by
  have h := (consEquiv d).toContinuousLinearEquiv.hasFDerivAt.comp x
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

end X

end

open Lean Meta Qq Mathlib.Meta.Positivity StableAttractors in
/-- Positivity for `len`, using a possible nonzero hypothesis. -/
@[positivity len _]
meta def evalLen : PositivityExt where
  eval {u α} _ p e :=
    match p with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(@len $ι $_inst $x) =>
      assertInstancesCommute
      if let some h ← findLocalDeclWithTypeQ? q($x ≠ 0) then
        return .positive q(len_pos.mpr $h)
      return .nonnegative q(len_nonneg $x)
    | _, _, _ => throwError "expected len"

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
