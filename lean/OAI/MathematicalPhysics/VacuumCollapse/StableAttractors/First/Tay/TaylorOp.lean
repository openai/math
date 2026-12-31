module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.Taylor

/-!
# Linear operations on jets

Subsequent Taylor files:
* `TaylorEst`: regularity, `Sym` bounds.
* `TaylorAPI`: derivatives, symmetry, scaling and quasilinearity.
* `TaylorField`: geometric identification in position space.
* `TaylorSym`: symbol algebra, in particular subprincipal identity.
* `TaylorRem`: remainder estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false

variable {R : Type}

/-- Frobenius pairing (bilinear). -/
def dot [CommRing R] (u v : MX R) : R := ∑ i, ∑ j, u i j * v i j

/-- Matrix put in a single slot; `put .val` agrees with `base`. -/
def put [Zero R] (d : Dr) (h : MX R) : Jt R :=
  fun s => if s.1 = d then h s.2.1 s.2.2 else 0

section
variable [RCLike R]

/-- Gradient part of `expo`. -/
def vel (ξ : X 4) (h : MX R) : Jt R
  | (.one i, a, b) => ξ i • h a b
  | _ => 0

/-- Hessian part of `expo`. -/
def acc (ξ : X 4) (h : MX R) : Jt R
  | (.two i j, a, b) => (ξ i * ξ j) • h a b
  | _ => 0

def cxj (u : Jt ℝ) : Jt R := fun i => u i

end

/-! ## Linearity

For instance `(lin_linear _ _).map_add` rewrites `lin _ _ (x + y)`.
Use `.map_smul` for base-field scalars, `.real` for real scalars. -/

section
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- `IsLinearMap` for additive groups (for easier instance inference, e.g. `.map_neg`). -/
abbrev Linear (R : Type) [Semiring R] [Module R M] [Module R N] (f : M → N) :=
  IsLinearMap R f

variable [Semiring R] [Module R M] [Module R N] [Module R P] {f : M → N}

lemma Linear.map_neg (h : Linear R f) (x : M) : f (-x) = -f x :=
  IsLinearMap.map_neg h x

lemma Linear.map_sub (h : Linear R f) (x y : M) : f (x-y) = f x - f y :=
  IsLinearMap.map_sub h x y

lemma Linear.map_sum (h : Linear R f) {ι : Type*} (s : Finset ι) (v : ι → M) :
    f (∑ i ∈ s, v i) = ∑ i ∈ s, f (v i) :=
  _root_.map_sum (h.mk' _) v s

lemma Linear.real [SMul ℝ M] [SMul ℝ N] [LinearMap.CompatibleSMul M N ℝ R]
    (h : Linear R f) (c : ℝ) (x : M) :
    f (c • x) = c • f x :=
  (h.mk' _).map_smul_of_tower c x

lemma Linear.comp {g : N → P} (hg : Linear R g) (h : Linear R f) :
    Linear R (fun x => g (f x)) :=
  ((hg.mk' _).comp (h.mk' _)).isLinear
end

lemma Linear.neg {M N : Type} [AddCommGroup M] [AddCommGroup N] [Ring R]
    [Module R M] [Module R N] {f : M → N} (h : Linear R f) :
    Linear R (fun x => -f x) :=
  (-h.mk' _).isLinear

section
variable [CommRing R]

lemma dot_linear₁ (v : MX R) : Linear R (fun h => dot h v) :=
  ⟨fun _ _ => by simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib],
    fun _ _ => by simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]⟩

lemma dot_comm (h k : MX R) : dot h k = dot k h := by simp only [dot, mul_comm]

lemma dot_linear₂ (h : MX R) : Linear R (dot h) := by
  rw [show dot h = fun k => dot k h from funext (dot_comm h)]
  exact dot_linear₁ h

lemma put_linear (d : Dr) : Linear R (put (R := R) d) := by
  constructor <;> intros <;> funext s
  · simp only [put, Pi.add_apply, ite_add_ite, add_zero]
  · simp only [put, Pi.smul_apply, smul_ite, smul_zero]

lemma mat_linear (d : Dr) : Linear R (fun h : Jt R => mat h d) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end

lemma put_val [Zero R] : put (R := R) .val = base := by
  funext h s; rcases s with ⟨_ | _ | _, i, j⟩ <;> rfl

lemma base_linear [CommRing R] : Linear R (base (R := R)) :=
  put_val (R := R) ▸ put_linear _

namespace Component

/-- The matrix unit for reshaping 4×4 matrices as columns of length 16.
For inserting entries by a continuous linear map in any dimension,
see also `Mat.putCLM` in MatEntry. -/
def unit (j : Fin 4 × Fin 4) : Mat 4 :=
  fun a b => if (a, b) = j then 1 else 0

lemma dot_unit (i : Fin 4 × Fin 4) (v : Mat 4) :
    dot (unit i) v = v i.1 i.2 := by
  have e : dot (unit i) v =
      ∑ j : Fin 4 × Fin 4, (if j = i then (1 : ℝ) else 0)*v j.1 j.2 := by
    rw [Fintype.sum_prod_type]; rfl
  simp [e]

lemma sum_coord_unit (v : Mat 4) :
    ∑ i : Fin 4 × Fin 4, v i.1 i.2 • unit i = v := by
  funext a b
  simp [Finset.sum_apply, unit]

lemma expand_unit {f : Mat 4 → Mat 4} (hf : Linear ℝ f)
    (v : Mat 4) (i : Fin 4 × Fin 4) :
    f v i.1 i.2 = ∑ j : Fin 4 × Fin 4, v j.1 j.2 * f (unit j) i.1 i.2 := by
  conv => lhs; rw [← sum_coord_unit v]
  rw [hf.map_sum]
  simp only [hf.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Component

variable [RCLike R]

lemma scale_linear (k : ℝ) : Linear R (scale (R := R) k) :=
  ⟨fun _ _ => funext fun _ => smul_add _ _ _,
    fun c _ => funext fun _ => smul_comm _ c _⟩

lemma expo_linear (ξ : X 4) : Linear R (expo (R := R) ξ) :=
  ⟨fun _ _ => funext fun _ => smul_add _ _ _,
    fun c _ => funext fun _ => smul_comm _ c _⟩

lemma vel_linear (ξ : X 4) : Linear R (vel (R := R) ξ) := by
  constructor <;> intros <;> funext ⟨d, i, j⟩ <;> cases d <;> simp [vel]

lemma acc_linear (ξ : X 4) : Linear R (acc (R := R) ξ) := by
  constructor <;> intros <;> funext ⟨d, i, j⟩ <;> cases d <;> simp [acc]

lemma plane_linear (ξ : X 4) : Linear ℂ (plane ξ) :=
  ⟨fun u v => funext fun i => by
    rw [plane, (expo_linear _).map_add, Pi.add_apply, mul_add]; rfl,
   fun c u => funext fun i => by
    rw [plane, (expo_linear _).map_smul, Pi.smul_apply, mul_smul_comm]; rfl⟩

lemma sym_linear : Linear R (sym (R := R)) :=
  ⟨fun _ _ => funext fun _ => funext fun _ => by
    simp only [sym, Pi.add_apply]; rw [add_add_add_comm, add_div],
   fun _ _ => funext fun _ => funext fun _ => by
    simp only [sym, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_div_assoc]⟩

lemma skew_linear : Linear R (skew (R := R)) :=
  (LinearMap.id - (sym_linear (R := R)).mk' _ : MX R →ₗ[R] MX R).isLinear

lemma cx_linear : Linear ℝ (cx (R := R)) :=
  ⟨fun _ _ => funext fun _ => funext fun _ => RCLike.ofReal_add _ _,
   fun _ _ => funext fun _ => funext fun _ => by
    simp only [cx, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul,
      RCLike.real_smul_eq_coe_mul]⟩

lemma cxj_linear : Linear ℝ (cxj (R := R)) :=
  ⟨fun _ _ => funext fun _ => RCLike.ofReal_add _ _,
   fun _ _ => funext fun _ => by
    simp only [cxj, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul,
      RCLike.real_smul_eq_coe_mul]⟩

section
variable {M N : Type} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

lemma Linear.sum {ι : Type*} {f : ι → M → N} {s : Finset ι}
    (h : ∀ i, Linear R (f i)) : Linear R (fun x => ∑ i ∈ s, f i x) :=
  ⟨fun _ _ => by simp only [(h _).map_add, Finset.sum_add_distrib],
   fun _ _ => by simp only [(h _).map_smul, Finset.smul_sum]⟩

lemma Linear.smul {f : M → R} (h : Linear R f) (a : N) :
    Linear R (fun x => f x • a) :=
  Linear.comp (IsLinearMap.isLinearMap_smul' a) h

lemma Linear.mul_right {f : M → R} (h : Linear R f) (a : R) :
    Linear R (fun x => f x * a) :=
  h.smul a

lemma Linear.mul_left {f : M → R} (h : Linear R f) (a : R) :
    Linear R (fun x => a * f x) :=
  Linear.comp (IsLinearMap.isLinearMap_smul a) h

lemma proj_linear {ι : Type} (i : ι) : Linear R (fun f : ι → N => f i) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end

variable (bg g : Jt ℝ)

lemma dE_linear : Linear R (dE (R := R) g) :=
  Linear.sum fun i => (proj_linear i).smul _

lemma lin_linear : Linear R (lin (R := R) bg g) :=
  Linear.sum fun i => (proj_linear i).smul _

lemma quad_linear₁ (v : Jt R) : Linear R (fun u => quad g u v) :=
  Linear.sum fun i => Linear.sum fun _ => ((proj_linear i).mul_right _).smul _

lemma quad_linear₂ (u : Jt R) : Linear R (quad g u) :=
  Linear.sum fun _ => Linear.sum fun j => ((proj_linear j).mul_left _).smul _

lemma cub_linear₁ (v w : Jt R) : Linear R (fun u => cub g u v w) :=
  Linear.sum fun i => Linear.sum fun _ => Linear.sum fun _ =>
    (((proj_linear i).mul_right _).mul_right _).smul _

lemma cub_linear₂ (u w : Jt R) : Linear R (fun v => cub g u v w) :=
  Linear.sum fun _ => Linear.sum fun j => Linear.sum fun _ =>
    (((proj_linear j).mul_left _).mul_right _).smul _

lemma cub_linear₃ (u v : Jt R) : Linear R (cub g u v) :=
  Linear.sum fun _ => Linear.sum fun _ => Linear.sum fun k =>
    ((proj_linear k).mul_left _).smul _

section
variable (g : Mat 4) (ξ : X 4) (u : MX R) (η : X 4) (v : MX R) (ζ : X 4) (w : MX R)

lemma dsym_linear : Linear R (dsym (R := R) g ξ) :=
  ((dE_linear _).comp (expo_linear _)).neg

lemma lsym_linear : Linear R (lsym (R := R) g ξ) :=
  ((lin_linear _ _).comp (expo_linear _)).neg

lemma qsym_linear₁ : Linear R (fun a => qsym g ξ a η v) :=
  ((quad_linear₁ _ _).comp (expo_linear _)).neg

lemma qsym_linear₂ : Linear R (qsym g ξ u η) :=
  ((quad_linear₂ _ _).comp (expo_linear _)).neg

lemma tsym_linear₁ : Linear R (fun a => tsym g ξ a η v ζ w) :=
  ((cub_linear₁ _ _ _).comp (expo_linear _)).neg

lemma tsym_linear₂ : Linear R (fun a => tsym g ξ u η a ζ w) :=
  ((cub_linear₂ _ _ _).comp (expo_linear _)).neg

lemma tsym_linear₃ : Linear R (tsym g ξ u η v ζ) :=
  ((cub_linear₃ _ _ _).comp (expo_linear _)).neg
end

/-! ## Scalar extension -/

lemma cx_real (a : Mat 4) : cx a = a := rfl
lemma cxj_real (a : Jt ℝ) : cxj a = a := rfl

lemma ofReal_smul (s : ℝ) (a : MX R) : (s : R) • a = s • a :=
  funext fun _ => funext fun _ => (RCLike.real_smul_eq_coe_mul _ _).symm

lemma expo_cx (ξ : X 4) (a : Mat 4) : expo (R := R) ξ (cx a) = cxj (expo ξ a) := by
  funext i
  simp only [expo, cx, cxj, smul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]

lemma dE_cxj (u : Jt ℝ) : dE (R := R) g (cxj u) = cx (dE g u) := by
  simp only [dE, cx_real, cxj, cx_linear.map_sum, cx_linear.map_smul, ofReal_smul]

lemma lin_cxj (u : Jt ℝ) : lin (R := R) bg g (cxj u) = cx (lin bg g u) := by
  simp only [lin, cx_real, cxj, cx_linear.map_sum, cx_linear.map_smul, ofReal_smul]

lemma quad_cxj (u v : Jt ℝ) : quad (R := R) g (cxj u) (cxj v) = cx (quad g u v) := by
  simp only [quad, cx_real, cxj, ← RCLike.ofReal_mul, cx_linear.map_sum,
    cx_linear.map_smul, ofReal_smul]

lemma cub_cxj (u v w : Jt ℝ) :
    cub (R := R) g (cxj u) (cxj v) (cxj w) = cx (cub g u v w) := by
  simp only [cub, cx_real, cxj, ← RCLike.ofReal_mul, cx_linear.map_sum,
    cx_linear.map_smul, ofReal_smul]

section
variable (g : Mat 4) (ξ : X 4) (a : Mat 4) (η : X 4) (b : Mat 4) (ζ : X 4) (c : Mat 4)

lemma dsym_cx : dsym (R := R) g ξ (cx a) = cx (dsym g ξ a) := by
  rw [dsym, expo_cx, dE_cxj, dsym, cx_linear.map_neg]

lemma lsym_cx : lsym (R := R) g ξ (cx a) = cx (lsym g ξ a) := by
  rw [lsym, expo_cx, lin_cxj, lsym, cx_linear.map_neg]

lemma qsym_cx : qsym (R := R) g ξ (cx a) η (cx b) = cx (qsym g ξ a η b) := by
  rw [qsym, expo_cx, expo_cx, quad_cxj, qsym, cx_linear.map_neg]

lemma tsym_cx : tsym (R := R) g ξ (cx a) η (cx b) ζ (cx c) =
    cx (tsym g ξ a η b ζ c) := by
  rw [tsym, expo_cx, expo_cx, expo_cx, cub_cxj, tsym, cx_linear.map_neg]
end

/-! ## Dr and Slot -/

lemma sum_dr {M : Type*} [AddCommMonoid M] (f : Dr → M) :
    ∑ d, f d = f .val + (∑ i, f (.one i)) + ∑ i, ∑ j, f (.two i j) := by
  let e : Dr ≃ (Unit ⊕ Fin 4) ⊕ (Fin 4 × Fin 4) := {
    toFun
      | .val => .inl (.inl ())
      | .one i => .inl (.inr i)
      | .two i j => .inr (i, j)
    invFun
      | .inl (.inl _) => .val
      | .inl (.inr i) => .one i
      | .inr (i, j) => .two i j
    left_inv := by intro d; cases d <;> rfl
    right_inv := by rintro ((_ | _) | _) <;> rfl }
  rw [← e.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

lemma sum_slot {M : Type*} [AddCommMonoid M] (f : Slot → M) :
    ∑ i, f i = ∑ d, ∑ a, ∑ b, f (d, a, b) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

lemma deg_le (i : Slot) : deg i ≤ 2 := by
  rcases i with ⟨_ | _ | _, a, b⟩ <;> simp [deg, Dr.word]

lemma mat_put (d e : Dr) (h : MX R) :
    mat (put d h) e = if e = d then h else 0 := by
  funext i j; by_cases e = d <;> simp [put, mat, *]

lemma mat_base (h : MX R) : mat (base h) .val = h := rfl

lemma expo_eq (ξ : X 4) (h : MX R) : expo ξ h = base h + vel ξ h + acc ξ h := by
  funext ⟨d, i, j⟩
  cases d <;> simp [expo, Dr.word, base, vel, acc]

lemma vel_eq (ξ : X 4) (h : MX R) : vel ξ h = ∑ i, ξ i • put (.one i) h := by
  funext ⟨d, j, k⟩
  cases d <;> simp [vel, Finset.sum_apply, put, smul_ite]

lemma acc_eq (ξ : X 4) (h : MX R) :
    acc ξ h = ∑ i, ∑ j, (ξ i * ξ j) • put (.two i j) h := by
  funext ⟨d, j, k⟩
  cases d <;> simp [acc, Finset.sum_apply, put, smul_ite, ite_and]

/-! ## Scaling -/

lemma scale_one (u : Jt R) : scale 1 u = u := by funext; simp [scale]

lemma scale_zero (u : Jt R) : scale 0 u = base (mat u .val) := by
  funext ⟨d, i, j⟩
  cases d <;> simp [scale, base, mat, deg, Dr.word]

lemma scale_scale (s r : ℝ) (u : Jt R) : scale s (scale r u) = scale (s*r) u := by
  funext; simp only [scale, mul_pow, mul_smul]

lemma scale_put (r : ℝ) (d : Dr) (h : MX R) :
    scale r (put d h) = (r ^ d.word.length) • put d h := by
  funext ⟨e, i, j⟩
  by_cases e = d <;> simp [scale, put, deg, *]

lemma scale_base (r : ℝ) (h : MX R) : scale r (base h) = base h := by
  rw [← put_val, scale_put]; simp [Dr.word]

lemma scale_vel (r : ℝ) (ξ : X 4) (h : MX R) : scale r (vel ξ h) = r • vel ξ h := by
  funext ⟨d, i, j⟩
  cases d <;> simp [scale, vel, deg, Dr.word]

lemma scale_acc (r : ℝ) (ξ : X 4) (h : MX R) :
    scale r (acc ξ h) = (r ^ 2) • acc ξ h := by
  funext ⟨d, i, j⟩
  cases d <;> simp [scale, acc, deg, Dr.word]

lemma expo_smul (r : ℝ) (ξ : X 4) (h : MX R) :
    expo (r • ξ) h = scale r (expo ξ h) := by
  funext ⟨d, i, j⟩
  cases d <;> simp [scale, expo, deg, Dr.word, ← mul_smul, pow_two, mul_mul_mul_comm]

lemma mat_scale (r : ℝ) (u : Jt R) (d : Dr) :
    mat (scale r u) d = (r ^ d.word.length) • mat u d := rfl

lemma mat_scale_val (r : ℝ) (u : Jt R) : mat (scale r u) .val = mat u .val := by
  simp [mat_scale, Dr.word]

lemma scale_axis (r : ℝ) (i : Slot) :
    scale r (axis (Jt ℝ) i) = (r ^ deg i) • axis (Jt ℝ) i := by
  funext j
  by_cases e : j = i
  · subst j; rfl
  · have h : axis (Jt ℝ) i j = 0 := Pi.single_eq_of_ne e _
    simp [scale, h]

lemma scale_jet (s r : ℝ) (u : X 4 → MX R) (x : X 4) :
    scale s (jet r u x) = jet (s*r) u x := scale_scale ..

lemma mat_jet (r : ℝ) (u : X 4 → MX R) (x : X 4) (d : Dr) :
    mat (jet r u x) d = (r ^ d.word.length) • pds d.word u x := rfl

lemma mat_jet_val (r : ℝ) (u : X 4 → MX R) (x : X 4) :
    mat (jet r u x) .val = u x := mat_scale_val ..

/-! ## Symmetric part -/

def symj (u : Jt R) : Jt R := fun i => sym (mat u i.1) i.2.1 i.2.2

lemma mat_symj (u : Jt R) (d : Dr) : mat (symj u) d = sym (mat u d) := rfl

lemma symj_linear : Linear R (symj (R := R)) :=
  ⟨fun _ _ => funext fun i => by
    rw [symj, (mat_linear _).map_add, sym_linear.map_add]; rfl,
   fun _ _ => funext fun i => by
    rw [symj, (mat_linear _).map_smul, sym_linear.map_smul]; rfl⟩

lemma sym_swap (a : MX R) (i j : Fin 4) : sym a i j = sym a j i := by
  rw [sym, sym, add_comm]

lemma sym_eq {a : MX R} (ha : ∀ i j, a i j = a j i) : sym a = a := by
  funext i j; rw [sym, ha i j, add_self_div_two]

lemma sym_sym (a : MX R) : sym (sym a) = sym a := sym_eq (sym_swap a)

lemma sym_eq_iff (a : Mat 4) : sym a = a ↔ a.Symm :=
  ⟨fun h => h ▸ sym_swap a, sym_eq⟩

lemma sym_skew (a : MX R) : sym (skew a) = 0 := by
  rw [skew, sym_linear.map_sub, sym_sym, sub_self]

lemma skew_sym (a : MX R) : skew (sym a) = 0 := by
  rw [skew, sym_sym, sub_self]

lemma dot_sym (a b : MX R) : dot a (sym b) = dot (sym a) b := by
  simp only [dot, sym, ← mul_div_assoc, div_mul_eq_mul_div, mul_add, add_mul,
    add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a i j * b j i / 2)]

lemma dot_skew (a b : MX R) : dot a (skew b) = dot (skew a) b := by
  rw [skew, skew, (dot_linear₂ _).map_sub, dot_sym, (dot_linear₁ _).map_sub]

lemma sym_cx (a : Mat 4) : sym (R := R) (cx a) = cx (sym a) := by
  funext i j; simp only [sym, cx, RCLike.ofReal_div, RCLike.ofReal_add, RCLike.ofReal_ofNat]

lemma symj_base (a : MX R) : symj (base a) = base (sym a) := by
  funext ⟨d, i, j⟩; cases d <;> simp [symj, base, mat, sym]

lemma symj_expo (ξ : X 4) (a : MX R) : symj (expo ξ a) = expo ξ (sym a) := by
  funext ⟨d, i, j⟩
  change sym ((d.word.map ξ).prod • a) i j = _
  rw [sym_linear.real]; rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
