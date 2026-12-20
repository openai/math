module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Product and metric laws

Here we derive the mirrored tensor laws in a full `WCore`: `inf_ten`, `sum_ten`,
`pr_ten`, etc. In fact these hold for the *opposite* tensor in `WAlgebra`, without
assuming commutativity of products.

We also provide continuity lemmas for the operations of a core.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.WOps
open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {c : Catalog S}
variable (W : WOps a c) {R T R' T' : Rack c} {A B C D : Row I}

def opten (x : W R A) (y : W T B) : W (R*T) (A*B) :=
  W.swap (W.ten y x)

section
variable [WAlgebra W]

/-! ## Swaps -/

@[simp] theorem swap_swap (x : W (R*T) (A*B)) : W.swap (W.swap x) = x := by
  unfold swap
  rw [← W.via_perm]
  change W.via (Rack.Iso.swap R T).symm
    (W.via (.swap R T)
      (W.perm (Row.prodComm A B).symm (W.perm _ x))) = x
  rw [W.symm_via, W.symm_perm]

theorem swap_inj :
    Function.Injective (W.swap : W (R*T) (A*B) → W (T*R) (B*A)) :=
  Function.LeftInverse.injective W.swap_swap

theorem swap_mono : Monotone (W.swap : W (R*T) (A*B) → W (T*R) (B*A)) :=
  fun _ _ h => W.via_mono _ (W.perm_mono _ h)

@[simp] theorem swap_zero (R T : Rack c) (A B : Row I) :
    W.swap (0 : W (R*T) (A*B)) = 0 := by
  unfold swap
  rw [W.perm_zero, WAlgebra.via_zero]

theorem swap_shift (x : W (R*T) (A*B)) (s : ℝ) :
    W.swap (shift x s) = shift (W.swap x) s := by
  unfold swap
  rw [W.perm_shift, W.via_shift]

theorem swap_via (p : R.Iso R') (q : T.Iso T') (x : W (R*T) (A*B)) :
    W.swap (W.via (p.prod q) x) = W.via (q.prod p) (W.swap x) := by
  unfold swap
  rw [← W.via_perm, ← WAlgebra.via_trans, ← WAlgebra.via_trans]
  congr 1
  ext (_|_) <;> rfl

theorem swap_inf (x y : W (R*T) (A*B)) :
    W.swap (x ⊓ y) = W.swap x ⊓ W.swap y := by
  unfold swap
  rw [W.perm_inf, WAlgebra.via_inf]

theorem swap_sup (x y : W (R*T) (A*B)) :
    W.swap (x ⊔ y) = W.swap x ⊔ W.swap y := by
  unfold swap
  rw [W.perm_sup, WAlgebra.via_sup]

theorem swap_act (g : Change a A C) (h : Change a B D) (x : W (R*T) (A*B)) :
    W.swap (W.act (g.prod h) x) = W.act (h.prod g) (W.swap x) := by
  have e : (g.prod h).trans (.perm a (Row.prodComm C D)) =
      (Change.perm a (Row.prodComm A B)).trans (h.prod g) := by
    apply Change.ext
    rw [Change.trans_hom, Change.trans_hom, Change.prod_hom, Change.prod_hom,
      Change.perm_hom, Change.perm_hom]
    ext i j k
    rw [Mat.perm_mul_apply, Mat.mul_perm_apply, Mat.kron_apply, Mat.kron_apply]
    exact mul_comm _ _
  unfold swap perm
  rw [← W.act_trans, e, W.act_trans, WAlgebra.via_act]

theorem swap_perm (e : Row.Iso A C) (f : Row.Iso B D) (x : W (R*T) (A*B)) :
    W.swap (W.perm (e.prod f) x) = W.perm (f.prod e) (W.swap x) := by
  unfold perm
  rw [Change.perm_prod, Change.perm_prod, W.swap_act]

/-- Move a sum/product reindexing through swap. -/
theorem perm_swap (x : W (T*R) (C*(A+B))) :
    W.perm (Row.sumProd A B C) (W.swap x) =
      W.via (.swap T R)
        (W.perm ((Row.prodComm C A).sum (Row.prodComm C B))
          (W.perm (Row.prodSum C A B) x)) := by
  rw [swap, ← W.via_perm, ← W.perm_trans, ← W.perm_trans]
  apply congrArg (W.via _)
  have e :
      (Row.prodComm C (A+B)).trans (Row.sumProd A B C) =
      (Row.prodSum C A B).trans ((Row.prodComm C A).sum (Row.prodComm C B)) := by
    funext i
    exact Equiv.ext (by rintro ⟨_,_|_⟩ <;> rfl)
  rw [e]

theorem pr_swap (h : Row.Match a.U A B) (x : W (T*R) (C*(A+B))) :
    W.pr (h.mul_right C) (W.perm (Row.sumProd A B C) (W.swap x)) =
      W.swap (W.pr (h.mul_left C) (W.perm (Row.prodSum C A B) x)) := by
  rw [W.perm_swap, ← WAlgebra.via_pr, W.pr_perm _ _ (h.mul_left C)]
  rfl

theorem res_swap (h : Row.Match a.U A B) (x : W (T*R) (C*(A+B))) :
    W.res (h.mul_right C) (W.perm (Row.sumProd A B C) (W.swap x)) =
      W.swap (W.res (h.mul_left C) (W.perm (Row.prodSum C A B) x)) := by
  rw [W.perm_swap, ← WAlgebra.via_res, W.res_perm _ _ (h.mul_left C)]
  rfl

/-! ## Opposite tensor -/

@[simp] theorem swap_opten (x : W R A) (y : W T B) :
    W.swap (W.opten x y) = W.ten y x := W.swap_swap _

theorem act_opten (g : Change a A C) (h : Change a B D) (x : W R A) (y : W T B) :
    W.act (g.prod h) (W.opten x y) = W.opten (W.act g x) (W.act h y) := by
  unfold opten
  rw [← W.swap_act, WAlgebra.act_ten]

theorem via_opten (p : R.Iso R') (q : T.Iso T') (x : W R A) (y : W T B) :
    W.via (p.prod q) (W.opten x y) = W.opten (W.via p x) (W.via q y) := by
  unfold opten
  rw [← W.swap_via, WAlgebra.via_ten]

theorem opten_mono_fst (y : W T B) : Monotone (fun x : W R A => W.opten x y) :=
  fun _ _ h => W.swap_mono (W.ten_mono_snd _ h)

theorem inf_opten (x y : W R A) (z : W T B) :
    W.opten (x ⊓ y) z = W.opten x z ⊓ W.opten y z := by
  unfold opten
  rw [WAlgebra.ten_inf, W.swap_inf]

theorem sup_opten (x y : W R A) (z : W T B) :
    W.opten (x ⊔ y) z = W.opten x z ⊔ W.opten y z := by
  unfold opten
  rw [WAlgebra.ten_sup, W.swap_sup]

theorem sum_opten (h : Row.Match a.U A B) (x : W R A) (y : W R B) (z : W T C) :
    W.perm (Row.sumProd A B C) (W.opten (W.sum h x y) z) =
      W.sum (h.mul_right C) (W.opten x z) (W.opten y z) := by
  unfold opten
  rw [W.perm_swap, WAlgebra.ten_sum, W.perm_sum _ _ _ (h.mul_right C), WAlgebra.via_sum]
  rfl

theorem pr_opten (h : Row.Match a.U A B) (x : W R (A+B)) (y : W T C) :
    W.opten (W.pr h x) y =
      W.pr (h.mul_right C) (W.perm (Row.sumProd A B C) (W.opten x y)) := by
  unfold opten
  rw [W.pr_swap h, WAlgebra.ten_pr]

theorem res_opten (h : Row.Match a.U A B) (x : W R (A+B)) (y : W T C) :
    W.opten (W.res h x) y =
      W.res (h.mul_right C) (W.perm (Row.sumProd A B C) (W.opten x y)) := by
  unfold opten
  rw [W.res_swap h, WAlgebra.ten_res]

end

/-! ## Mirrored laws in the core -/

section
variable [WCore W]

theorem opten_eq (x : W R A) (y : W T B) : W.opten x y = W.ten x y :=
  WCore.swap_ten y x

theorem ten_mono_fst (y : W T B) : Monotone (fun x : W R A => W.ten x y) := by
  simpa only [W.opten_eq] using W.opten_mono_fst (R := R) (A := A) y

theorem ten_mono {x x' : W R A} {y y' : W T B} (h : x ≤ x') (k : y ≤ y') :
    W.ten x y ≤ W.ten x' y' :=
  (W.ten_mono_fst y h).trans (W.ten_mono_snd x' k)

theorem inf_ten (x y : W R A) (z : W T B) :
    W.ten (x ⊓ y) z = W.ten x z ⊓ W.ten y z := by
  simpa only [W.opten_eq] using W.inf_opten x y z

theorem sup_ten (x y : W R A) (z : W T B) :
    W.ten (x ⊔ y) z = W.ten x z ⊔ W.ten y z := by
  simpa only [W.opten_eq] using W.sup_opten x y z

theorem sum_ten (h : Row.Match a.U A B) (x : W R A) (y : W R B) (z : W T C) :
    W.perm (Row.sumProd A B C) (W.ten (W.sum h x y) z) =
      W.sum (h.mul_right C) (W.ten x z) (W.ten y z) := by
  simpa only [W.opten_eq] using W.sum_opten h x y z

theorem pr_ten (h : Row.Match a.U A B) (x : W R (A+B)) (y : W T C) :
    W.ten (W.pr h x) y =
      W.pr (h.mul_right C) (W.perm (Row.sumProd A B C) (W.ten x y)) := by
  simpa only [W.opten_eq] using W.pr_opten h x y

theorem res_ten (h : Row.Match a.U A B) (x : W R (A+B)) (y : W T C) :
    W.ten (W.res h x) y =
      W.res (h.mul_right C) (W.perm (Row.sumProd A B C) (W.ten x y)) := by
  simpa only [W.opten_eq] using W.res_opten h x y

end

/-! ## Metric control -/

theorem bound_of_weighted {p q d x y : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (h : p * x ^ 2 + q * y ^ 2 ≤ d ^ 2) :
    x ≤ (Real.sqrt p)⁻¹ * d := by
  have h' : p * x ^ 2 ≤ d ^ 2 :=
    (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))).trans h
  have hs := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_mul hp.le, Real.sqrt_sq hx, Real.sqrt_sq hd] at hs
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.2 hp)).mpr hs

theorem bound_by_max {p q d x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : d ^ 2 ≤ p * x ^ 2 + q * y ^ 2) :
    d ≤ max x y := by
  apply le_of_sq_le_sq _ (hx.trans (le_max_left ..))
  calc
    d ^ 2 ≤ p * x ^ 2 + q * y ^ 2 := h
    _ ≤ p * max x y ^ 2 + q * max x y ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (le_max_left ..) _) hp)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy (le_max_right ..) _) hq)
    _ = _ := by rw [← add_mul, hpq, one_mul]

variable [WCore W]

theorem len_act_integral {g : Change a A B} (hg : g.Integral) (x : W R A) :
    len (W.act g x) = len x := by
  rw [WCore.len_act, W.act_zero R hg, len_zero, add_zero]

theorem len_perm (e : Row.Iso A B) (x : W R A) : len (W.perm e x) = len x :=
  W.len_act_integral (Change.integral_perm _) _

theorem dist_perm (e : Row.Iso A B) (x y : W R A) :
    dist (W.perm e x) (W.perm e y) = dist x y := WCore.dist_act ..

theorem len_swap (x : W (R*T) (A*B)) : len (W.swap x) = len x := by
  rw [swap, WCore.len_via, W.len_perm]

theorem dist_swap (x y : W (R*T) (A*B)) : dist (W.swap x) (W.swap y) = dist x y := by
  unfold swap
  rw [WCore.dist_via, W.dist_perm]

theorem isometry_act (g : Change a A B) : Isometry (W.act (R := R) g) :=
  Isometry.of_dist_eq (WCore.dist_act g)

theorem isometry_perm (e : Row.Iso A B) : Isometry (W.perm (R := R) e) := W.isometry_act _

theorem isometry_via (p : R.Iso T) : Isometry (W.via (A := A) p) :=
  Isometry.of_dist_eq (WCore.dist_via p)

theorem isometry_swap : Isometry (W.swap : W (R*T) (A*B) → _) :=
  Isometry.of_dist_eq W.dist_swap

theorem isometry_ten_left (x : W R A) : Isometry (W.ten (T := T) (B := B) x) :=
  Isometry.of_dist_eq (WCore.dist_ten_left x)

theorem isometry_ten_right (y : W T B) : Isometry (fun x : W R A => W.ten x y) :=
  Isometry.of_dist_eq (fun x x' => WCore.dist_ten_right x x' y)

theorem dist_ten_le (x : W R A) (y : W T B) (x' : W R A) (y' : W T B) :
    dist (W.ten x y) (W.ten x' y') ≤ dist x x' + dist y y' := by
  simpa only [WCore.dist_ten_right, WCore.dist_ten_left] using
    dist_triangle (W.ten x y) (W.ten x' y) (W.ten x' y')

theorem lipschitz_ten :
    LipschitzWith 2 (fun z : W R A × W T B => W.ten z.1 z.2) := by
  rw [← one_add_one_eq_two]
  exact LipschitzWith.uncurry (f := W.ten)
    (fun y => (W.isometry_ten_right y).lipschitzWith)
    (fun x => (W.isometry_ten_left x).lipschitzWith)

section
variable (h : Row.Match a.U A B)

theorem dist_sum_le (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) :
    dist (W.sum h x y) (W.sum h x' y') ≤ max (dist x x') (dist y y') :=
  bound_by_max (Row.prop_pos ..).le (Row.prop_pos ..).le h.prop_add dist_nonneg dist_nonneg
    (WCore.dist_sq_sum ..).le

theorem lipschitz_sum : LipschitzWith 1 (fun z : W R A × W R B => W.sum h z.1 z.2) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  exact W.dist_sum_le ..

theorem dist_pr_le (x y : W R (A+B)) :
    dist (W.pr h x) (W.pr h y) ≤ (Real.sqrt (Row.prop a.U A B))⁻¹ * dist x y :=
  bound_of_weighted (Row.prop_pos ..) (Row.prop_pos ..).le dist_nonneg dist_nonneg
    (WCore.dist_sq_grade h x y)

theorem dist_res_le (x y : W R (A+B)) :
    dist (W.res h x) (W.res h y) ≤ (Real.sqrt (Row.prop a.U B A))⁻¹ * dist x y := by
  have g := WCore.dist_sq_grade h x y
  rw [add_comm] at g
  exact bound_of_weighted (Row.prop_pos ..) (Row.prop_pos ..).le dist_nonneg dist_nonneg g

theorem lipschitz_pr :
    LipschitzWith ⟨(Real.sqrt (Row.prop a.U A B))⁻¹, by positivity⟩ (W.pr (R := R) h) :=
  LipschitzWith.of_dist_le_mul (W.dist_pr_le h)

theorem lipschitz_res :
    LipschitzWith ⟨(Real.sqrt (Row.prop a.U B A))⁻¹, by positivity⟩ (W.res (R := R) h) :=
  LipschitzWith.of_dist_le_mul (W.dist_res_le h)

end

/-! ## Continuity -/

theorem continuous_act (g : Change a A B) : Continuous (W.act (R := R) g) :=
  (W.isometry_act g).continuous

theorem continuous_perm (e : Row.Iso A B) : Continuous (W.perm (R := R) e) :=
  (W.isometry_perm e).continuous

theorem continuous_via (p : R.Iso T) : Continuous (W.via (A := A) p) :=
  (W.isometry_via p).continuous

theorem continuous_swap : Continuous (W.swap : W (R*T) (A*B) → _) :=
  W.isometry_swap.continuous

theorem continuous_ten : Continuous (fun z : W R A × W T B => W.ten z.1 z.2) :=
  W.lipschitz_ten.continuous

theorem continuous_sum (h : Row.Match a.U A B) :
    Continuous (fun z : W R A × W R B => W.sum h z.1 z.2) :=
  (W.lipschitz_sum h).continuous

theorem continuous_pr (h : Row.Match a.U A B) : Continuous (W.pr (R := R) h) :=
  (W.lipschitz_pr h).continuous

theorem continuous_res (h : Row.Match a.U A B) : Continuous (W.res (R := R) h) :=
  (W.lipschitz_res h).continuous

end OAI.NumberTheory.BSD.C02.WOps
