module

public import OAI.NumberTheory.Langlands.ED.ConeState

/-!
# Weight operator on horizontal variables

`stretch p z` uses a tag p marking the variables scaled by z
(the horizontal variables). Appropriate polynomial rules, weight-two
extraction. `StretchClosed` for stability of width domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Matrix Polynomial
open scoped ComplexConjugate

variable {d e : Type}

section Action

variable (p : d → Bool) (z : ℂ)

/-- Scale tagged rows, on the full matrix space (polynomial in the
scalar; in particular no conjugate-scalar). -/
def stretch : Module.End ℂ (Matrix d d ℂ) where
  toFun W := Matrix.of (fun i j => (if p i then z else 1) * W i j * (if p j then z else 1))
  map_add' := by intros; ext; simp only [of_apply, Matrix.add_apply, mul_add, add_mul]
  map_smul' := by
    intros; ext
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem stretch_apply (W : Matrix d d ℂ) (i j) :
    stretch p z W i j = (if p i then z else 1) * W i j * (if p j then z else 1) := rfl

theorem stretch_one (W : Matrix d d ℂ) : stretch p 1 W = W := by
  ext; simp [stretch_apply]

theorem stretch_false (W : Matrix d d ℂ) : stretch (fun _ => false) z W = W := by
  ext; simp [stretch_apply]

theorem stretch_true (W : Matrix d d ℂ) : stretch (fun _ => true) z W = z^2 • W := by
  ext; simp [stretch_apply]; ring

set_option backward.isDefEq.respectTransparency.types false in
theorem stretch_sum (q : e → Bool) (W : Matrix d d ℂ) (V : Matrix e e ℂ) :
    stretch (Sum.elim p q) z (sumMat W V) = sumMat (stretch p z W) (stretch q z V) := by
  ext i j
  cases i <;> cases j <;> simp [stretch_apply, sumMat]

theorem stretch_poly : PolyMap (fun (x : ℂ × Matrix d d ℂ) => stretch p x.1 x.2) := by
  let L := LinearMap.snd ℂ ℂ (Matrix d d ℂ)
  have g := Poly.linear (LinearMap.fst ℂ ℂ (Matrix d d ℂ))
  convert ((PolyMap.linear ((stretch p 0).comp L)).add
    (PolyMap.smul g (PolyMap.linear (L - (stretch p 0).comp L -
      (stretch (fun i => !(p i)) 0).comp L)))).add
    (PolyMap.smul (g.mul g) (PolyMap.linear ((stretch (fun i => !(p i)) 0).comp L)))
    using 1
  funext x
  ext i j
  cases hi : p i <;> cases hj : p j <;> simp [L, stretch_apply, hi, hj]
  all_goals ring

theorem stretch_dir (x y : d → ℂ) :
    stretch p z (dir x y) =
      dir (fun i => (if p i then z else 1) * x i)
        (fun i => conj (if p i then z else 1) * y i) := by
  ext; simp only [stretch_apply, dir_apply, map_mul, starRingEnd_self_apply]; ring

end Action

/-- Horizontal tag on the right block. -/
def tag : d ⊕ e → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem stretch_tag_mixed (z : ℂ) (x : d → ℂ) (y : e → ℂ) :
    stretch tag z (dir (leftRow x) (rightRow y)) = z • dir (leftRow x) (rightRow y) := by
  ext i j; cases i <;> cases j <;> simp [stretch_apply, dir_apply, tag]

variable {P : Matrix d d ℂ → ℂ}

theorem Rect.stretched (hp : Rect P) (p : d → Bool) (z : ℂ) :
    Rect (fun W => P (stretch p z W)) where
  poly := hp.poly.comp (.linear _)
  aff W x y t := by rw [map_add, map_smul, map_add, stretch_dir, hp.aff]

/-- Weight two in the stretched variables. -/
def weight (p : d → Bool) (P : Matrix d d ℂ → ℂ) (W : Matrix d d ℂ) : ℂ :=
  (pathPoly (fun z => P (stretch p z W))).coeff 2

/-- Scaling degree at most two. -/
def Quadratic (p : d → Bool) (P : Matrix d d ℂ → ℂ) : Prop :=
  ∀ W, (pathPoly (fun z => P (stretch p z W))).natDegree ≤ 2

/-- Scaling degree zero. -/
def Constant (p : d → Bool) (P : Matrix d d ℂ → ℂ) : Prop :=
  ∀ W z, P (stretch p z W) = P W

theorem Constant.degree {p : d → Bool} (h : Constant p P) (W : Matrix d d ℂ) :
    (pathPoly (fun z => P (stretch p z W))).natDegree ≤ 0 := by
  rw [pathPoly_eq (p := C (P W)) (by simp [h _ _])]
  simp

theorem Poly.stretched (hp : Poly P) (p : d → Bool) (W : Matrix d d ℂ) :
    Poly (fun z => P (stretch p z W)) :=
  (hp.comp (stretch_poly p)).slice W

theorem Width.mat_injective : Function.Injective (Width.mat (d := d)) :=
  Subtype.val_injective.comp Width.complex_injective

open Classical in
/-- Scaling for actual width comparisons. -/
def scaleMark (p : d → Bool) (q : ℚ) : Matrix d d GaussRat :=
  diagonal (fun i => if p i then q else 1)

variable [Fintype d]

theorem matAct_scale (p : d → Bool) (q : ℚ) (W : Matrix d d ℂ) :
    matAct (scaleMark p q) W = stretch p q W := by
  classical
  let v : d → ℂ := fun i => if p i then q else 1
  have : (scaleMark p q).map GaussRat.toComplex = diagonal v := by
    ext i j; simp [scaleMark, diagonal_apply, v]; split_ifs <;> simp
  have hv : star v = v := by funext i; cases hi : p i <;> simp [v,hi]
  rw [matAct, LinearMap.coe_mk, AddHom.coe_mk, this, diagonal_conjTranspose, hv]
  ext
  rw [mul_diagonal, diagonal_mul, stretch_apply]

theorem Width.mat_scale (p : d → Bool) (q : ℚ) (W : Width d) :
    (W.pull (scaleMark p q)).mat = stretch p q W.mat := by
  rw [mat_pull, matAct_scale]

/-- Stability of a domain under scaling. -/
def StretchClosed (D : Set (Width d)) (p : d → Bool) : Prop :=
  ∀ q, ∀ W ∈ D, W.pull (scaleMark p q) ∈ D

theorem StretchClosed.none (D : Set (Width d)) : StretchClosed D (fun _ => false) := by
  intro q W h
  convert h using 1
  apply Width.mat_injective
  rw [Width.mat_scale, stretch_false]

theorem StretchClosed.univ (p : d → Bool) : StretchClosed Set.univ p :=
  fun _ _ _ => Set.mem_univ _

variable [Fintype e] {p : d → Bool} {s : e → Bool}

theorem StretchClosed.joint {D : Set (Width d)} {E : Set (Width e)}
    (hd : StretchClosed D p) (he : StretchClosed E s) (h : Upper D) (k : Upper E) :
    StretchClosed (joint D E) (Sum.elim p s) := by
  intro q
  apply completed_pull (h.joint k)
  rintro _ ⟨W,hw,V,hv,rfl⟩
  convert sum_mem_joint (hd q W hw) (he q V hv) using 1
  apply Width.mat_injective
  rw [Width.mat_scale, mat_sum, stretch_sum, mat_sum, Width.mat_scale, Width.mat_scale]

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype e] in
/-- Scaling intertwines compatible substitutions. -/
theorem stretch_matAct {L : Matrix d e GaussRat}
    (hL : ∀ i j, L i j ≠ 0 → p i = s j) (z : ℂ) (W : Matrix d d ℂ) :
    stretch s z (matAct L W) = matAct L (stretch p z W) := by
  ext i j
  simp only [stretch_apply, matAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    conjTranspose_apply, map_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases ha : L a i = 0
  · simp [ha]
  by_cases hb : L b j = 0
  · simp [hb]
  rw [hL a i ha, hL b j hb]
  ring

omit [Fintype e] in
theorem stretch_matAct_mark {f : d → e}
    (hf : ∀ i, p i = s (f i)) (z : ℂ) (W : Matrix d d ℂ) :
    stretch s z (matAct (markMatrix f) W) = matAct (markMatrix f) (stretch p z W) := by
  apply stretch_matAct
  classical
  intro i j h
  simp [markMatrix_apply] at h
  subst j
  exact hf i

omit [Fintype d] [Fintype e]

variable {Q : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ}

/-- Anomaly at 0 only sees weight two. -/
theorem Rect.anomaly_weight (h : Rect Q) (x y : d → ℂ) (u v : e → ℂ) :
    anomaly (weight tag Q) x y u v = anomaly Q x y u v := by
  have zero : weight tag Q 0 = 0 := by
    rw [weight, pathPoly_eq (p := C (Q 0)) (by simp)]
    simp
  have one (x : d → ℂ) (u : e → ℂ) :
      weight tag Q (0 + dir (leftRow x) (rightRow u)) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (pathPoly_affine (a := Q 0)
      (b := dxy (leftRow x) (rightRow u) Q 0) (fun z => ?_)) (by decide)
    rw [map_add, map_zero, stretch_tag_mixed, h.line]
  unfold anomaly
  conv_lhs => rw [dxy, dxy, dxy, one, one, zero, sub_zero, sub_zero, sub_zero]
  let b := dxy (leftRow x) (rightRow u) Q 0 + dxy (leftRow y) (rightRow v) Q 0
  let c := dxy (leftRow x) (rightRow u) (dxy (leftRow y) (rightRow v) Q) 0
  change _ = -c
  rw [weight, pathPoly_eq (p := C (Q 0) + C b * X + C c * X^2)]
  · simp [coeff_C_mul, coeff_X_pow]
  intro z
  conv_rhs => rw [map_add, map_add, map_zero, stretch_tag_mixed, stretch_tag_mixed, h.two_lines]
  simp only [b, c, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

theorem Constant.weight_zero {p : d → Bool} (h : Constant p P) :
    weight p P = 0 :=
  funext fun W => coeff_eq_zero_of_natDegree_lt ((h.degree W).trans_lt (by decide))

theorem Constant.anomaly_zero (hc : Constant tag Q) (h : Rect Q)
    (x y : d → ℂ) (u v : e → ℂ) :
    anomaly Q x y u v = 0 := by
  rw [← h.anomaly_weight, hc.weight_zero, anomaly, dxy_zero, dxy_zero, Pi.zero_apply, neg_zero]

end OAI.NumberTheory.Langlands.ED
