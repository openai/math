module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Covector algebra and null transport for echo geometry

Building on the conventions of `Basic`. In particular, the relations
of angular momentum, co-components, and velocity anywhere along a
null geodesic. Some formulas hold even at the poles (then, R is
zero and both w-components are E/2). See ADS qecho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith KArith.Vector
open ZoomCalc
variable [Zoom]
variable {x y z : KESU} {ξ η ζ : Cov}

/-! ## Linearity -/

lemma Tan.zero : Tan x 0 := dotProduct_zero _
lemma Tan.add (h : Tan x ξ) (g : Tan x η) : Tan x (ξ+η) := by
  rw [Tan, Prod.snd_add, dotProduct_add, show _ = _ from h, show _ = _ from g, add_zero]

lemma Tan.neg (h : Tan x ξ) : Tan x (-ξ) := by
  rw [Tan, Prod.snd_neg, dotProduct_neg, neg_eq_zero]
  exact h

lemma Tan.sub (h : Tan x ξ) (g : Tan x η) : Tan x (ξ-η) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Tan.smul (h : Tan x ξ) (c : K) : Tan x (c • ξ) := by
  rw [Tan, Prod.smul_snd, dotProduct_smul, show _ = _ from h, smul_zero]

lemma Tan.sum {ι : Type*} {S : Finset ι} {f : ι → Cov} (h : ∀ i ∈ S, Tan x (f i)) :
    Tan x (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Tan.add) Tan.zero h

lemma Null.zero : Null x 0 :=
  ⟨.zero, (dotProduct_zero _).trans (sq_eq_zero_iff.mpr rfl).symm⟩

lemma Null.neg (h : Null x ξ) : Null x (-ξ) :=
  ⟨h.tan.neg, by rw [Prod.snd_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    Prod.fst_neg, neg_sq, h.quad]⟩

lemma Null.smul (h : Null x ξ) (c : K) : Null x (c • ξ) :=
  ⟨h.tan.smul _, by
    rw [Prod.smul_snd, dotProduct_smul, smul_dotProduct, h.quad, Prod.smul_fst,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    karith⟩

section
variable (x) (θ : K) (c : K) (ξ η : Cov)

lemma mom_add : mom x θ (ξ+η) = mom x θ ξ + mom x θ η := by
  rw [mom, mom, mom, Prod.snd_add, Prod.fst_add, smul_add, mul_add, add_smul,
    add_add_add_comm]

lemma mom_smul : mom x θ (c • ξ) = c • mom x θ ξ := by
  rw [mom, mom, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  kmodule K

lemma H_add : H x θ (ξ+η) = H x θ ξ + H x θ η := congrArg imQ (mom_add ..)
lemma H_smul : H x θ (c • ξ) = c • H x θ ξ := congrArg imQ (mom_smul ..)

lemma D_add : D x θ (ξ+η) = D x θ ξ + D x θ η := congrArg reQ (mom_add ..)
lemma D_smul : D x θ (c • ξ) = c * D x θ ξ := congrArg reQ (mom_smul ..)

def momL : Cov →ₗ[K] Vec4 where
  toFun := mom x θ
  map_add' := mom_add x θ
  map_smul' := mom_smul x θ

@[simp] lemma mom_zero : mom x θ 0 = 0 := map_zero (momL x θ)
lemma mom_neg : mom x θ (-ξ) = -mom x θ ξ := map_neg (momL x θ) ξ
lemma mom_sub : mom x θ (ξ-η) = mom x θ ξ - mom x θ η := map_sub (momL x θ) ξ η
lemma mom_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    mom x θ (∑ i ∈ S, f i) = ∑ i ∈ S, mom x θ (f i) :=
  map_sum (momL x θ) f S

def HL : Cov →ₗ[K] Vec where
  toFun := H x θ
  map_add' := H_add x θ
  map_smul' := H_smul x θ

@[simp] lemma H_zero : H x θ 0 = 0 := map_zero (HL x θ)
lemma H_neg : H x θ (-ξ) = -H x θ ξ := map_neg (HL x θ) ξ
lemma H_sub : H x θ (ξ-η) = H x θ ξ - H x θ η := map_sub (HL x θ) ξ η
lemma H_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    H x θ (∑ i ∈ S, f i) = ∑ i ∈ S, H x θ (f i) :=
  map_sum (HL x θ) f S

def DL : Cov →ₗ[K] K where
  toFun := D x θ
  map_add' := D_add x θ
  map_smul' := D_smul x θ

@[simp] lemma D_zero : D x θ 0 = 0 := map_zero (DL x θ)
lemma D_neg : D x θ (-ξ) = -D x θ ξ := map_neg (DL x θ) ξ
lemma D_sub : D x θ (ξ-η) = D x θ ξ - D x θ η := map_sub (DL x θ) ξ η
lemma D_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    D x θ (∑ i ∈ S, f i) = ∑ i ∈ S, D x θ (f i) :=
  map_sum (DL x θ) f S

end

/-! ## Angular momentum and radius -/

lemma J_polar (x : KESU) (ξ : Cov) :
    J x ξ = s x • cross3 (n x) (imQ ξ.2) := by
  rw [J, ← smul_kcross3, s_smul_n]

lemma dot_J (x : KESU) (ξ : Cov) : n x ⬝ᵥ J x ξ = 0 := by
  rw [J_polar, dotProduct_smul, dot_kcross3_left, smul_zero]

lemma Tan.dot_xyz (h : Tan x ξ) :
    KS3.xyz x.2 ⬝ᵥ imQ ξ.2 = -(KESU.z x * reQ ξ.2) :=
  eq_neg_of_add_eq_zero_left ((kdot_Q ..).symm.trans h)

lemma Tan.re (h : Tan x ξ) : reQ ξ.2 = -s x * R x ξ := by
  by_cases hx : s x = 0
  · have hd := h.dot_xyz
    rw [← s_smul_n, hx, zero_smul, zero_dotProduct] at hd
    rw [hx, neg_zero, zero_mul]
    have hz : KESU.z x ≠ 0 := by
      intro g; have f := sq_s_add_sq_z x; rw [g, hx] at f; karith [f]
    exact (mul_eq_zero.mp (neg_eq_zero.mp hd.symm)).resolve_left hz
  · rw [R, neg_mul, mul_div_cancel₀ _ hx, neg_neg]

lemma R_of_pole (hx : s x = 0) (ξ : Cov) : R x ξ = 0 := by rw [R, hx, div_zero]
lemma n_of_pole (hx : s x = 0) : n x = 0 := by rw [n, hx, inv_zero, zero_smul]
lemma J_of_pole (hx : s x = 0) (ξ : Cov) : J x ξ = 0 := by rw [J_polar, hx, zero_smul]

lemma Tan.dot_n (h : Tan x ξ) :
    n x ⬝ᵥ imQ ξ.2 = KESU.z x * R x ξ := by
  by_cases hx : s x = 0
  · rw [R_of_pole hx, n_of_pole hx, zero_dotProduct, mul_zero]
  · have hd := h.dot_xyz
    rw [← s_smul_n, smul_dotProduct, smul_eq_mul, h.re] at hd
    exact mul_left_cancel₀ hx (by karith [hd])

lemma Tan.im (h : Tan x ξ) (hx : s x ≠ 0) :
    imQ ξ.2 = (KESU.z x * R x ξ) • n x + (s x)⁻¹ • cross3 (J x ξ) (n x) := by
  rw [J_polar, smul_kcross3, inv_smul_smul₀ hx, kcross3_cross3', Rays.dot_n hx,
      dotProduct_comm _ (n x), h.dot_n, one_smul, add_sub_cancel]

lemma Tan.J_sq (h : Tan x ξ) :
    J x ξ ⬝ᵥ J x ξ = s x ^ 2 * (ξ.2 ⬝ᵥ ξ.2 - R x ξ ^ 2) := by
  rw [J, kcross3_dot_self, ← krad_sq (KS3.xyz x.2), ← s_eq, kdot_Q, h.dot_xyz, h.re]
  karith [sq_s_add_sq_z x * (s x ^ 2 * R x ξ ^ 2)]

lemma Tan.orthogonal (h : Tan x ξ) (hx : s x ≠ 0) :
    ξ.2 ⬝ᵥ ξ.2 = R x ξ ^ 2 + (J x ξ ⬝ᵥ J x ξ) / s x ^ 2 := by
  rw [h.J_sq, mul_div_cancel_left₀ _ (pow_ne_zero _ hx), add_sub_cancel]

lemma Tan.R_sq_le (h : Tan x ξ) : R x ξ ^ 2 ≤ ξ.2 ⬝ᵥ ξ.2 := by
  by_cases hx : s x = 0
  · rw [R_of_pole hx, sq, mul_zero, ← krad_sq]; exact sq_nonneg _
  · rw [h.orthogonal hx, ← krad_sq]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))

lemma Tan.abs_R_le (h : Tan x ξ) : |R x ξ| ≤ krad ξ.2 :=
  (sq_le_sq₀ (abs_nonneg _) (krad_nonneg _)).mp (by rw [sq_abs, krad_sq]; exact h.R_sq_le)

lemma Tan.krad_J_le (h : Tan x ξ) : krad (J x ξ) ≤ s x * krad ξ.2 :=
  (sq_le_sq₀ (krad_nonneg _) (mul_nonneg (s_nonneg x) (krad_nonneg _))).mp (by
    rw [krad_sq, h.J_sq, mul_pow, krad_sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))

lemma Null.krad (h : Null x ξ) : krad ξ.2 = |ξ.1| :=
  (sq_eq_sq₀ (krad_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs, krad_sq]; exact h.quad)

lemma Null.zero_of_energy (h : Null x ξ) (he : ξ.1 = 0) : ξ = 0 :=
  Prod.ext he (krad_eq_zero.mp (by rw [h.krad, he, abs_zero]))

lemma Null.abs_R_le (h : Null x ξ) : |R x ξ| ≤ |ξ.1| :=
  h.tan.abs_R_le.trans_eq h.krad

lemma Null.krad_J_le (h : Null x ξ) : ADS.krad (J x ξ) ≤ s x * |ξ.1| := by
  rw [← h.krad]; exact h.tan.krad_J_le

/-! ## Polar components and null test -/

lemma w_pair (x : KESU) (σ : Dir) (ξ : Cov) : w x σ ξ + w x (-σ) ξ = ξ.1 := by
  rw [w, w, Dir.val_neg]; karith

lemma R_eq (x : KESU) (ξ : Cov) (σ : Dir) :
    R x ξ = σ.val * (w x σ ξ - w x (-σ) ξ) := by
  rw [w, w, Dir.val_neg]
  karith [σ.val_sq * R x ξ]

lemma w_mul (x : KESU) (σ : Dir) (ξ : Cov) :
    4 * (w x σ ξ * w x (-σ) ξ) = ξ.1 ^ 2 - R x ξ ^ 2 := by
  rw [w, w, Dir.val_neg]
  karith [σ.val_sq * (R x ξ ^ 2)]

lemma w_of_pole (hx : s x = 0) (σ : Dir) (ξ : Cov) : w x σ ξ = ξ.1 / 2 := by
  rw [w, R_of_pole hx, mul_zero, add_zero]

lemma Null.cone (h : Null x ξ) (σ : Dir) :
    J x ξ ⬝ᵥ J x ξ = 4 * s x ^ 2 * w x σ ξ * w x (-σ) ξ := by
  rw [h.tan.J_sq, h.quad, ← w_mul _ σ]
  karith

lemma Tan.null_iff (h : Tan x ξ) (hx : s x ≠ 0) (σ : Dir) :
    Null x ξ ↔ J x ξ ⬝ᵥ J x ξ = 4 * s x ^ 2 * w x σ ξ * w x (-σ) ξ := by
  refine ⟨fun g => g.cone σ, fun g => ⟨h, mul_left_cancel₀ (pow_ne_zero 2 hx) ?_⟩⟩
  rw [h.J_sq] at g
  karith [g, w_mul x σ ξ * (s x ^ 2)]

lemma Null.w_mul_nonneg (h : Null x ξ) (σ : Dir) : 0 ≤ w x σ ξ * w x (-σ) ξ := by
  have hh := h.tan.R_sq_le
  rw [h.quad] at hh
  karith [hh, w_mul x σ ξ]

lemma Null.abs_pair (h : Null x ξ) (σ : Dir) : |w x σ ξ| + |w x (-σ) ξ| = |ξ.1| := by
  rw [← w_pair x σ ξ]
  apply (sq_eq_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).mp
  rw [add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul, abs_of_nonneg (h.w_mul_nonneg σ),
    sq_abs, add_sq, mul_assoc]

lemma Null.abs_w_le (h : Null x ξ) (σ : Dir) : |w x σ ξ| ≤ |ξ.1| := by
  rw [← h.abs_pair σ]; exact le_add_of_nonneg_right (abs_nonneg _)

lemma Null.cone_abs (h : Null x ξ) (σ : Dir) :
    ADS.krad (J x ξ)^2 = 4 * s x ^ 2 * |w x σ ξ| * |w x (-σ) ξ| := by
  rw [mul_assoc _ |w x σ ξ|, ← abs_mul, abs_of_nonneg (h.w_mul_nonneg σ), ← mul_assoc,
      krad_sq, h.cone σ]

/-- Direction of a larger polar component. -/
def Dominates (x : KESU) (ξ : Cov) (σ : Dir) : Prop :=
  |w x (-σ) ξ| ≤ |w x σ ξ|

lemma exists_dominates (x : KESU) (ξ : Cov) : ∃ σ, Dominates x ξ σ :=
  (le_total |w x .minus ξ| |w x .plus ξ|).elim (fun h => ⟨.plus, h⟩) (fun h => ⟨.minus, h⟩)

variable {σ : Dir}

lemma Dominates.energy (h : Dominates x ξ σ) : |ξ.1| ≤ 2 * |w x σ ξ| := by
  rw [← w_pair x σ ξ, two_mul]
  exact (abs_add_le ..).trans (add_le_add le_rfl h)

lemma Null.minor (h : Null x ξ) (hd : Dominates x ξ σ) :
    2 * s x * |w x (-σ) ξ| ≤ ADS.krad (J x ξ) := by
  unfold Dominates at hd
  refine le_of_sq_le_sq ?_ (krad_nonneg _)
  rw [h.cone_abs σ]
  karith [hd * sq_nonneg (s x) * abs_nonneg (w x (-σ) ξ)]

lemma Tan.ext (h : Tan x ξ) (g : Tan x η) (hx : s x ≠ 0)
    (hw : ∀ σ, w x σ ξ = w x σ η) (hj : J x ξ = J x η) : ξ = η := by
  have hr : R x ξ = R x η := by rw [R_eq x ξ .plus, hw, hw, ← R_eq]
  refine Prod.ext ?_ (Qext ?_ ?_)
  · rw [← w_pair x .plus ξ, hw, hw, w_pair]
  · rw [h.im hx, g.im hx, hr, hj]
  · rw [h.re, g.re, hr]

/-! ### Synthesis -/

/-- Spatial component synthesized from radial and angular components. -/
def spatial (x : KESU) (r : K) (j : Vec) : Vec4 :=
  packQ ((KESU.z x*r) • n x + (s x)⁻¹ • cross3 j (n x)) (-s x*r)

lemma tan_spatial (hx : s x ≠ 0) (e r : K) (j : Vec) :
    Tan x (e, spatial x r j) := by
  change x.2.1 ⬝ᵥ spatial x r j = 0
  rw [kdot_Q]
  change KS3.xyz x.2 ⬝ᵥ imQ (spatial x r j) + KESU.z x * _ = _
  rw [spatial, imQ_packQ, reQ_packQ, ← s_smul_n, smul_dotProduct, dotProduct_add,
    dotProduct_smul, dot_n hx, dotProduct_smul, dot_kcross3_right, smul_zero, add_zero,
    smul_eq_mul, smul_eq_mul]
  karith

lemma R_spatial (hx : s x ≠ 0) (e r : K) (j : Vec) :
    R x (e, spatial x r j) = r := by
  change -reQ (spatial x r j) / s x = _
  rw [spatial, reQ_packQ, neg_mul, neg_neg, mul_div_cancel_left₀ _ hx]

lemma J_spatial' (hx : s x ≠ 0) (e r : K) (j : Vec) :
    J x (e, spatial x r j) = j - (n x ⬝ᵥ j) • n x := by
  rw [J_polar]
  change s x • cross3 (n x) (imQ (spatial x r j)) = _
  rw [spatial, imQ_packQ, kcross3_add, kcross3_smul, kcross3_self, smul_zero, zero_add,
    kcross3_smul, smul_inv_smul₀ hx, kcross3_cross3, dot_n hx, one_smul]

lemma J_spatial (hx : s x ≠ 0) (e r : K) {j : Vec} (hj : n x ⬝ᵥ j = 0) :
    J x (e, spatial x r j) = j := by
  rw [J_spatial' hx, hj, zero_smul, sub_zero]

lemma Tan.spatial (h : Tan x ξ) (hx : s x ≠ 0) :
    spatial x (R x ξ) (J x ξ) = ξ.2 :=
  Qext (by rw [Rays.spatial, imQ_packQ, h.im hx])
    (by rw [Rays.spatial, reQ_packQ, h.re])

/-- Covector synthesized from co-components and angular momentum. -/
def polar (x : KESU) (a : Dir → K) (j : Vec) : Cov :=
  (a .plus + a .minus, spatial x (a .plus - a .minus) j)

lemma tan_polar (hx : s x ≠ 0) (a : Dir → K) (j : Vec) :
    Tan x (polar x a j) := tan_spatial hx ..

lemma J_polar_mk (hx : s x ≠ 0) (a : Dir → K) {j : Vec} (hj : n x ⬝ᵥ j = 0) :
    J x (polar x a j) = j := J_spatial hx _ _ hj

lemma w_polar (hx : s x ≠ 0) (σ : Dir) (a : Dir → K) (j : Vec) :
    w x σ (polar x a j) = a σ := by
  rw [w, polar, R_spatial hx]
  change (a .plus + a .minus + _) / 2 = _
  cases σ with
  | plus => rw [Dir.val_plus]; karith
  | minus => rw [Dir.val_minus]; karith

lemma Tan.polar (h : Tan x ξ) (hx : s x ≠ 0) :
    polar x (fun σ => w x σ ξ) (J x ξ) = ξ :=
  (tan_polar hx ..).ext h hx (fun _ => w_polar hx ..) (J_polar_mk hx _ (dot_J ..))

lemma exists_polar (hx : s x ≠ 0) (σ : Dir) (a b : K) {j : Vec} (hj : n x ⬝ᵥ j = 0) :
    ∃ ξ : Cov, Tan x ξ ∧ w x σ ξ = a ∧ w x (-σ) ξ = b ∧ J x ξ = j := by
  refine ⟨polar x (fun τ => if τ = σ then a else b) j, tan_polar hx .., ?_, ?_, J_polar_mk hx _ hj⟩
  · rw [w_polar hx, ite_eq_left rfl]
  · rw [w_polar hx, ite_eq_right (Dir.neg_ne σ)]

lemma exists_null (hx : s x ≠ 0) (σ : Dir) {a : K} (ha : a ≠ 0) {j : Vec} (hj : n x ⬝ᵥ j = 0) :
    ∃ ξ : Cov, Null x ξ ∧ w x σ ξ = a ∧ J x ξ = j := by
  obtain ⟨ξ, ht, hw, hw', he⟩ :=
    exists_polar hx σ a ((j ⬝ᵥ j) / (4*s x^2*a)) hj
  refine ⟨ξ, (ht.null_iff hx σ).mpr ?_, hw, he⟩
  rw [he, hw, hw', mul_div_cancel₀]
  exact mul_ne_zero (mul_ne_zero (by karith) (pow_ne_zero _ hx)) ha

/-! ## Incidence moments -/

lemma D_eq (x : KESU) (θ : K) (ξ : Cov) :
    D x θ ξ = K.cos (x.1-θ) * reQ ξ.2 + K.sin (x.1-θ) * ξ.1 * KESU.z x := rfl

lemma H_eq (x : KESU) (θ : K) (ξ : Cov) :
    H x θ ξ = K.cos (x.1-θ) • imQ ξ.2 + (K.sin (x.1-θ)*ξ.1) • KS3.xyz x.2 := rfl

lemma dot_J_H (x : KESU) (θ : K) (ξ : Cov) : J x ξ ⬝ᵥ H x θ ξ = 0 := by
  rw [J, H_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, kcross3_dot_right,
    kcross3_dot_left, smul_zero, smul_zero, zero_add]

lemma sin_co (x : KESU) (θ : K) (σ : Dir) :
    K.sin (co x σ-θ) = K.sin (x.1-θ) * KESU.z x -
      K.cos (x.1-θ) * (σ.val * s x) := by
  rw [co, sub_right_comm, K.sin_sub, Dir.cos_val_mul, Dir.sin_val_mul, cos_χ]
  rfl

lemma cos_co (x : KESU) (θ : K) (σ : Dir) :
    K.cos (co x σ-θ) = K.cos (x.1-θ) * KESU.z x +
      K.sin (x.1-θ) * (σ.val * s x) := by
  rw [co, sub_right_comm, K.cos_sub, Dir.cos_val_mul, Dir.sin_val_mul, cos_χ]
  rfl

lemma Tan.D_pair (h : Tan x ξ) (θ : K) (σ : Dir) :
    D x θ ξ = K.sin (co x σ-θ) * w x σ ξ + K.sin (co x (-σ)-θ) * w x (-σ) ξ := by
  rw [D_eq, h.re, sin_co, sin_co, Dir.val_neg, R_eq x ξ σ, ← w_pair x σ ξ]
  karith

lemma Tan.D_dom (h : Tan x ξ) (θ : K) (σ : Dir) :
    D x θ ξ = K.sin (co x σ-θ)*ξ.1 +
      2 * σ.val * K.cos (x.1-θ) * s x * w x (-σ) ξ := by
  rw [h.D_pair θ σ, sin_co, sin_co, Dir.val_neg, ← w_pair x σ ξ]
  karith

lemma Tan.D_co (h : Tan x ξ) (σ : Dir) :
    D x (co x σ) ξ = 2 * σ.val * KESU.z x * s x * w x (-σ) ξ := by
  rw [h.D_dom _ σ, sub_self, K.sin_zero, zero_mul, zero_add,
    co, sub_sub_cancel, Dir.cos_val_mul, cos_χ]

lemma Tan.H_pair (h : Tan x ξ) (hx : s x ≠ 0) (θ : K) (σ : Dir) :
    H x θ ξ =
      (σ.val * (K.cos (co x σ-θ) * w x σ ξ -
        K.cos (co x (-σ)-θ) * w x (-σ) ξ)) • n x +
      (K.cos (x.1-θ) / s x) • cross3 (J x ξ) (n x) := by
  rw [H_eq, h.im hx, ← s_smul_n, cos_co, cos_co, Dir.val_neg, R_eq x ξ σ]
  kmodule K [
    σ.val_sq * ((K.sin (x.1-θ)*s x*(w x σ ξ+w x (-σ) ξ)) • n x),
    w_pair x σ ξ * ((K.sin (x.1-θ)*s x) • n x)]

lemma Null.D_error (h : Null x ξ) (hd : Dominates x ξ σ) (θ : K) :
    |D x θ ξ - K.sin (co x σ-θ)*ξ.1| ≤ ADS.krad (J x ξ) := by
  rw [h.tan.D_dom θ σ, add_sub_cancel_left]
  calc
    _ = |σ.val| * |K.cos (x.1-θ)| * (2 * s x * |w x (-σ) ξ|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_two' K),
        abs_of_nonneg (s_nonneg x)]
      karith
    _ ≤ 2 * s x * |w x (-σ) ξ| := mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg zero_le_two (s_nonneg x)) (abs_nonneg _))
      (by rw [Dir.abs_val, one_mul]; exact K.abs_cos_le_one _)
    _ ≤ _ := h.minor hd

lemma Null.D_co_le (h : Null x ξ) (hd : Dominates x ξ σ) :
    |D x (co x σ) ξ| ≤ ADS.krad (J x ξ) := by
  simpa only [sub_self, K.sin_zero, zero_mul, sub_zero] using h.D_error hd (co x σ)

/-! ## Two quadrature moments and geodesic transport -/

lemma mom_pair (x : KESU) (θ φ : K) (ξ : Cov) :
    mom x φ ξ = K.cos (θ-φ) • mom x θ ξ +
      K.sin (θ-φ) • mom x (θ-K.pi/2) ξ := by
  rw [mom, mom, mom, sub_sub_eq_add_sub, -- x - (θ-π/2)
      add_sub_right_comm, K.cos_add_pi_div_two, K.sin_add_pi_div_two,
      ← sub_add_sub_cancel x.1 θ φ, K.cos_add, K.sin_add]
  kmodule K

lemma mom_now (x : KESU) (ξ : Cov) : mom x x.1 ξ = ξ.2 := by
  rw [mom, sub_self, K.cos_zero, K.sin_zero, one_smul, zero_mul, zero_smul, add_zero]

lemma mom_now' (x : KESU) (ξ : Cov) : mom x (x.1-K.pi/2) ξ = ξ.1 • x.2.1 := by
  rw [mom, sub_sub_cancel, K.cos_pi_div_two, K.sin_pi_div_two, zero_smul, zero_add, one_mul]

lemma mom_velocity (x : KESU) (θ : K) (ξ : Cov) :
    mom x θ ξ = K.cos (θ-x.1) • ξ.2 - (ξ.1*K.sin (θ-x.1)) • x.2.1 := by
  rw [mom, ← neg_sub θ x.1, K.cos_neg, K.sin_neg]
  kmodule K

lemma mom_position (x : KESU) (θ : K) (ξ : Cov) :
    mom x (θ-K.pi/2) ξ =
      (ξ.1*K.cos (θ-x.1)) • x.2.1 + K.sin (θ-x.1) • ξ.2 := by
  rw [mom, show x.1-(θ-K.pi/2) = K.pi/2-(θ-x.1) by karith,
    K.cos_pi_div_two_sub, K.sin_pi_div_two_sub]
  kmodule K

lemma Null.mom_dot (h : Null x ξ) (θ φ : K) :
    mom x θ ξ ⬝ᵥ mom x φ ξ = K.cos (θ-φ) * ξ.1^2 := by
  have h₁ : x.2.1 ⬝ᵥ x.2.1 = 1 := x.2.2
  have h₂ : x.2.1 ⬝ᵥ ξ.2 = 0 := h.tan
  have h₃ : ξ.2 ⬝ᵥ x.2.1 = 0 := (dotProduct_comm ..).trans h₂
  rw [mom, mom, show θ-φ = (x.1-φ)-(x.1-θ) by karith]
  rw [K.cos_sub (x.1-φ)]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    h₁, h₂, h₃, h.quad, smul_eq_mul]
  karith

lemma Null.mom_sq (h : Null x ξ) (θ : K) :
    mom x θ ξ ⬝ᵥ mom x θ ξ = ξ.1^2 := by
  rw [h.mom_dot, sub_self, K.cos_zero, one_mul]

lemma Null.krad_mom (h : Null x ξ) (θ : K) :
    ADS.krad (mom x θ ξ) = |ξ.1| :=
  (sq_eq_sq₀ (krad_nonneg _) (abs_nonneg _)).mp (by rw [krad_sq, sq_abs, h.mom_sq])

lemma Null.H_sq (h : Null x ξ) (θ : K) :
    H x θ ξ ⬝ᵥ H x θ ξ + D x θ ξ ^ 2 = ξ.1^2 := by
  rw [sq, H, D, ← kdot_Q, h.mom_sq]

lemma cross_H (x : KESU) (θ : K) (ξ : Cov) :
    cross3 (H x (θ-K.pi/2) ξ) (H x θ ξ) = ξ.1 • J x ξ := by
  rw [H_eq, H_eq, J, show x.1-(θ-K.pi/2) = x.1-θ+K.pi/2 by karith,
    K.cos_add_pi_div_two, K.sin_add_pi_div_two]
  simp only [add_kcross3, kcross3_add, smul_kcross3, kcross3_smul, kcross3_self]
  rw [kcross3_swap (imQ ξ.2)]
  kmodule K [K.sin_sq_add_cos_sq (x.1-θ) * (ξ.1 • cross3 (KS3.xyz x.2) (imQ ξ.2))]

lemma travel_iff (h : Null x ξ) (g : Null y η) :
    Travel x ξ y η ↔ η.1 = ξ.1 ∧ ∀ θ, mom y θ η = mom x θ ξ := by
  constructor
  · intro t
    refine ⟨t.energy, fun θ => ?_⟩
    rw [mom_pair y y.1 θ η, mom_pair x y.1 θ ξ, mom_now, mom_now',
      t.vel, t.energy, t.pos, mom_velocity x y.1, mom_position x y.1]
  · rintro ⟨he, hm⟩
    refine ⟨h, g, he, ?_, ?_⟩
    · rw [← mom_position, ← hm, mom_now', he]
    · rw [← mom_velocity, ← hm, mom_now]

namespace Travel

lemma mom_eq (t : Travel x ξ y η) (θ : K) : mom y θ η = mom x θ ξ :=
  ((travel_iff t.left t.right).mp t).2 θ

lemma refl (h : Null x ξ) : Travel x ξ x ξ :=
  (travel_iff h h).mpr ⟨rfl, fun _ => rfl⟩

lemma symm (t : Travel x ξ y η) : Travel y η x ξ :=
  (travel_iff t.right t.left).mpr ⟨t.energy.symm, fun θ => (t.mom_eq θ).symm⟩

lemma trans (t : Travel x ξ y η) (u : Travel y η z ζ) : Travel x ξ z ζ :=
  (travel_iff t.left u.right).mpr ⟨u.energy.trans t.energy,
    fun θ => (u.mom_eq θ).trans (t.mom_eq θ)⟩

lemma H_eq (t : Travel x ξ y η) (θ : K) : H y θ η = H x θ ξ := congrArg imQ (t.mom_eq θ)
lemma D_eq (t : Travel x ξ y η) (θ : K) : D y θ η = D x θ ξ := congrArg reQ (t.mom_eq θ)

lemma J_eq (t : Travel x ξ y η) : J y η = J x ξ := by
  by_cases he : η.1 = 0
  · rw [t.right.zero_of_energy he, t.left.zero_of_energy (t.energy.symm.trans he),
      J_zero, J_zero]
  · refine smul_right_injective _ he ?_
    dsimp only
    rw [← cross_H y 0, t.H_eq, t.H_eq, cross_H, t.energy]

lemma zero : Travel x 0 y 0 :=
  (travel_iff .zero .zero).mpr ⟨rfl, fun _ => by rw [mom_zero, mom_zero]⟩

lemma neg (t : Travel x ξ y η) : Travel x (-ξ) y (-η) :=
  (travel_iff t.left.neg t.right.neg).mpr ⟨congrArg Neg.neg t.energy,
    fun _ => by rw [mom_neg, mom_neg, t.mom_eq]⟩

lemma smul (t : Travel x ξ y η) (c : K) : Travel x (c • ξ) y (c • η) :=
  (travel_iff (t.left.smul c) (t.right.smul c)).mpr
    ⟨congrArg (c * ·) t.energy, fun _ => by rw [mom_smul, mom_smul, t.mom_eq]⟩

lemma of_mom (h : Null x ξ) (he : η.1 = ξ.1)
    (hp : ξ.1 • y.2.1 = mom x (y.1-K.pi/2) ξ) (hv : η.2 = mom x y.1 ξ) :
    Travel x ξ y η := by
  have hq : η.2 ⬝ᵥ η.2 = η.1 ^ 2 := by rw [hv, h.mom_sq, he]
  refine ⟨h, ⟨?_, hq⟩, he, hp.trans (mom_position ..), hv.trans (mom_velocity ..)⟩
  by_cases hz : ξ.1 = 0
  · rw [Tan, hv, h.zero_of_energy hz, mom_zero, dotProduct_zero]
  · apply (mul_eq_zero.mp (show ξ.1 * (y.2.1 ⬝ᵥ η.2) = 0 from ?_)).resolve_left hz
    rw [← smul_eq_mul, ← smul_dotProduct, hp, hv, h.mom_dot,
      show y.1-K.pi/2-y.1 = -(K.pi/2) by karith,
      K.cos_neg, K.cos_pi_div_two, zero_mul]

lemma mk_of (h : Null x ξ) (he : η.1 = ξ.1)
    (hp : ξ.1 • y.2.1 =
      (ξ.1*K.cos (y.1-x.1)) • x.2.1 + K.sin (y.1-x.1) • ξ.2)
    (hv : η.2 = K.cos (y.1-x.1) • ξ.2 - (ξ.1*K.sin (y.1-x.1)) • x.2.1) :
    Travel x ξ y η :=
  of_mom h he (hp.trans (mom_position ..).symm) (hv.trans (mom_velocity ..).symm)

lemma eq (t : Travel x ξ y η) (ht : y.1=x.1) : η=ξ :=
  Prod.ext t.energy (by rw [t.vel, ht, sub_self, K.cos_zero, K.sin_zero, mul_zero,
    zero_smul, one_smul, sub_zero])

lemma point_eq (t : Travel x ξ y η) (ht : y.1=x.1) (he : ξ.1 ≠ 0) : y=x :=
  Prod.ext ht (Subtype.ext (smul_right_injective _ he (by
    dsimp only
    rw [t.pos, ht, sub_self, K.cos_zero, K.sin_zero, mul_one, zero_smul, add_zero])))

end Travel

lemma Null.travel (h : Null x ξ) (θ : K) : ∃ q η, Travel x ξ (θ, q) η := by
  by_cases he : ξ.1 = 0
  · rw [h.zero_of_energy he]
    exact ⟨x.2, 0, .zero⟩
  let Y := ξ.1⁻¹ • mom x (θ-K.pi/2) ξ
  have hy : Y ⬝ᵥ Y = 1 := by
    unfold Y
    rw [smul_dotProduct, dotProduct_smul, h.mom_sq, smul_eq_mul, smul_eq_mul, sq,
      inv_mul_cancel_left₀ he, inv_mul_cancel₀ he]
  exact ⟨⟨Y, hy⟩, (ξ.1, mom x θ ξ), .of_mom h rfl (smul_inv_smul₀ he _) rfl⟩

/-! ## Reflections -/

def inversionVec : Vec4 →ₗ[K] Vec4 where
  toFun := kconjQ
  map_add' := by
    intro u v
    rw [kconjQ, kimQ_add, kreQ_add, neg_add, kpackQ_add]
    rfl
  map_smul' := by
    intro c u
    rw [kconjQ, kimQ_smul, kreQ_smul, ← smul_neg, kpackQ_smul]
    rfl

def mirrorVec : Vec4 →ₗ[K] Vec4 := -inversionVec

section
variable (u v : Vec4)

lemma dot_inversion : inversionVec u ⬝ᵥ inversionVec v = u ⬝ᵥ v := dot_kconjQ ..

lemma im_inversion : imQ (inversionVec u) = -imQ u := imQ_packQ ..
lemma re_inversion : reQ (inversionVec u) = reQ u := rfl

lemma mirror_vec : mirrorVec u = -inversionVec u := rfl

lemma dot_mirror : mirrorVec u ⬝ᵥ mirrorVec v = u ⬝ᵥ v := by
  rw [mirror_vec, mirror_vec, dotProduct_neg, neg_dotProduct, neg_neg, dot_inversion]

lemma im_mirror : imQ (mirrorVec u) = imQ u := by
  rw [mirror_vec, kimQ_neg, im_inversion, neg_neg]

lemma re_mirror : reQ (mirrorVec u) = -reQ u := rfl

@[simp] lemma inversionVec_twice : inversionVec (inversionVec u) = u :=
  Qext (by rw [im_inversion, im_inversion, neg_neg]) rfl

@[simp] lemma mirrorVec_twice : mirrorVec (mirrorVec u) = u := by
  rw [mirror_vec, mirror_vec, map_neg, inversionVec_twice, neg_neg]

end

variable {L : K → K} {p : ℝ}

def inversionCov : Cov →ₗ[K] Cov where
  toFun ξ := (ξ.1, inversionVec ξ.2)
  map_add' ξ η := Prod.ext rfl (map_add inversionVec ξ.2 η.2)
  map_smul' c ξ := Prod.ext rfl (map_smul inversionVec c ξ.2)

def inversionView : View →ₗ[K] View where
  toFun v := (inversionCov v.1, v.2.1, v.2.2)
  map_add' v w := Prod.ext (map_add inversionCov v.1 w.1) rfl
  map_smul' c v := Prod.ext (map_smul inversionCov c v.1) rfl

lemma inversionView_mk (ξ : Cov) (u : Dir → K) (j : Vec) :
    inversionView (ξ, u, j) = (inversionCov ξ, u, j) := rfl

lemma inversionCov_mk (e : K) (Y : Vec4) : inversionCov (e, Y) = (e, inversionVec Y) := rfl

lemma inversion_twice (x : KESU) : KESU.inversion (KESU.inversion x) = x :=
  Prod.ext rfl (Subtype.ext (inversionVec_twice x.2.1))

@[simp] lemma inversionCov_twice (ξ : Cov) : inversionCov (inversionCov ξ) = ξ :=
  Prod.ext rfl (inversionVec_twice ξ.2)

@[simp] lemma inversionView_twice (v : View) : inversionView (inversionView v) = v :=
  Prod.ext (inversionCov_twice v.1) rfl

lemma price_inversionView {v : View} (h : Price p v) : Price p (inversionView v) :=
  ⟨⟨h.1.1, Price.packQ h.1.2.imQ.neg h.1.2.reQ⟩, h.2.1, h.2.2⟩

lemma Tan.inversion (h : Tan x ξ) : Tan (KESU.inversion x) (inversionCov ξ) :=
  (dot_inversion x.2.1 ξ.2).trans h

lemma Null.inversion (h : Null x ξ) : Null (KESU.inversion x) (inversionCov ξ) :=
  ⟨h.tan.inversion, (dot_inversion ξ.2 ξ.2).trans h.quad⟩

lemma inversion_fst (ξ : Cov) : (inversionCov ξ).1 = ξ.1 := rfl

lemma inversion_snd (ξ : Cov) : (inversionCov ξ).2 = inversionVec ξ.2 := rfl

lemma mom_inversion (x : KESU) (θ : K) (ξ : Cov) :
    mom (KESU.inversion x) θ (inversionCov ξ) = inversionVec (mom x θ ξ) := by
  rw [mom, mom, map_add, map_smul, map_smul]
  rfl

lemma H_inversion (x : KESU) (θ : K) (ξ : Cov) :
    H (KESU.inversion x) θ (inversionCov ξ) = -H x θ ξ := by
  rw [H, H, mom_inversion, im_inversion]

lemma D_inversion (x : KESU) (θ : K) (ξ : Cov) :
    D (KESU.inversion x) θ (inversionCov ξ) = D x θ ξ := by
  rw [D, D, mom_inversion, re_inversion]

lemma Travel.inversion (t : Travel x ξ y η) :
    Travel (KESU.inversion x) (inversionCov ξ) (KESU.inversion y) (inversionCov η) :=
  (travel_iff t.left.inversion t.right.inversion).mpr ⟨t.energy,
    fun _ => by rw [mom_inversion, mom_inversion, t.mom_eq]⟩

lemma J_inversion (x : KESU) (ξ : Cov) : J (KESU.inversion x) (inversionCov ξ) = J x ξ := by
  rw [J_polar, J_polar, s_inversion, n_inversion, inversion_snd, im_inversion, neg_kcross3, kcross3_neg, neg_neg]

lemma R_inversion (x : KESU) (ξ : Cov) :
    R (KESU.inversion x) (inversionCov ξ) = R x ξ := by
  rw [R, R, s_inversion, inversion_snd, re_inversion]

lemma w_inversion (x : KESU) (σ : Dir) (ξ : Cov) :
    w (KESU.inversion x) σ (inversionCov ξ) = w x σ ξ := by
  rw [w, w, R_inversion, inversion_fst]

lemma view_inversion (L : K → K) (p : ℝ) (x : KESU) (ξ : Cov) :
    view L p (KESU.inversion x) (inversionCov ξ) = inversionView (view L p x ξ) := by
  by_cases h : Core L x
  · rw [view_core (core_inversion.mpr h), view_core h, inversionView_mk, map_smul]
    rfl
  have h' := (not_congr core_inversion).mpr h
  by_cases g : Rim L p x
  · rw [view_rim_of h' (rim_inversion.mpr g), view_rim_of h g, J_inversion,
      inversionView_mk, inversionCov_mk _ 0, map_zero]
    rfl
  rw [view_polar h' ((not_congr rim_inversion).mpr g), view_polar h g, J_inversion,
    inversionView_mk, map_zero]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext σ
  change L (co (KESU.inversion x) σ) * _ = _
  rw [co_inversion, w_inversion]

def mirrorCov : Cov →ₗ[K] Cov where
  toFun ξ := (ξ.1, mirrorVec ξ.2)
  map_add' ξ η := Prod.ext rfl (map_add mirrorVec ξ.2 η.2)
  map_smul' c ξ := Prod.ext rfl (map_smul mirrorVec c ξ.2)

def mirrorView : View →ₗ[K] View where
  toFun v := (mirrorCov v.1, (fun σ => v.2.1 (-σ)), v.2.2)
  map_add' v w := Prod.ext (map_add mirrorCov v.1 w.1) rfl
  map_smul' c v := Prod.ext (map_smul mirrorCov c v.1) rfl

lemma mirrorView_mk (ξ : Cov) (u : Dir → K) (j : Vec) :
    mirrorView (ξ, u, j) = (mirrorCov ξ, (fun σ => u (-σ)), j) := rfl

lemma mirrorCov_mk (e : K) (Y : Vec4) : mirrorCov (e, Y) = (e, mirrorVec Y) := rfl

lemma mirror_twice (x : KESU) : KESU.mirror (KESU.mirror x) = x :=
  Prod.ext rfl (Subtype.ext (mirrorVec_twice x.2.1))

@[simp] lemma mirrorCov_twice (ξ : Cov) : mirrorCov (mirrorCov ξ) = ξ :=
  Prod.ext rfl (mirrorVec_twice ξ.2)

@[simp] lemma mirrorView_twice (v : View) : mirrorView (mirrorView v) = v :=
  Prod.ext (mirrorCov_twice v.1) (Prod.ext
    (funext fun σ => congrArg v.2.1 (Dir.neg_neg σ)) rfl)

lemma price_mirrorView {v : View} (h : Price p v) : Price p (mirrorView v) :=
  ⟨⟨h.1.1, (Price.packQ h.1.2.imQ.neg h.1.2.reQ).neg⟩, fun σ => h.2.1 (-σ), h.2.2⟩

lemma Tan.mirror (h : Tan x ξ) : Tan (KESU.mirror x) (mirrorCov ξ) :=
  (dot_mirror x.2.1 ξ.2).trans h

lemma Null.mirror (h : Null x ξ) : Null (KESU.mirror x) (mirrorCov ξ) :=
  ⟨h.tan.mirror, (dot_mirror ξ.2 ξ.2).trans h.quad⟩

lemma mirror_fst (ξ : Cov) : (mirrorCov ξ).1 = ξ.1 := rfl

lemma mirror_snd (ξ : Cov) : (mirrorCov ξ).2 = mirrorVec ξ.2 := rfl

lemma mom_mirror (x : KESU) (θ : K) (ξ : Cov) :
    mom (KESU.mirror x) θ (mirrorCov ξ) = mirrorVec (mom x θ ξ) := by
  rw [mom, mom, map_add, map_smul, map_smul]
  rfl

lemma H_mirror (x : KESU) (θ : K) (ξ : Cov) :
    H (KESU.mirror x) θ (mirrorCov ξ) = H x θ ξ := by
  rw [H, H, mom_mirror, im_mirror]

lemma D_mirror (x : KESU) (θ : K) (ξ : Cov) :
    D (KESU.mirror x) θ (mirrorCov ξ) = -D x θ ξ := by
  rw [D, D, mom_mirror, re_mirror]

lemma Travel.mirror (t : Travel x ξ y η) :
    Travel (KESU.mirror x) (mirrorCov ξ) (KESU.mirror y) (mirrorCov η) :=
  (travel_iff t.left.mirror t.right.mirror).mpr ⟨t.energy,
    fun _ => by rw [mom_mirror, mom_mirror, t.mom_eq]⟩

lemma J_mirror (x : KESU) (ξ : Cov) : J (KESU.mirror x) (mirrorCov ξ) = J x ξ := by
  rw [J_polar, J_polar, s_mirror, n_mirror, mirror_snd, im_mirror]

lemma R_mirror (x : KESU) (ξ : Cov) :
    R (KESU.mirror x) (mirrorCov ξ) = -R x ξ := by
  rw [R, R, s_mirror, mirror_snd, re_mirror, ← neg_div]

lemma w_mirror (x : KESU) (σ : Dir) (ξ : Cov) :
    w (KESU.mirror x) σ (mirrorCov ξ) = w x (-σ) ξ := by
  rw [w, w, R_mirror, mirror_fst, Dir.val_neg, neg_mul, mul_neg]

lemma view_mirror (hL : Width L) (p : ℝ) (x : KESU) (ξ : Cov) :
    view L p (KESU.mirror x) (mirrorCov ξ) = mirrorView (view L p x ξ) := by
  by_cases h : Core L x
  · rw [view_core (core_mirror.mpr h), view_core h, mirrorView_mk, map_smul]
    rfl
  have h' := (not_congr core_mirror).mpr h
  by_cases g : Rim L p x
  · rw [view_rim_of h' (rim_mirror.mpr g), view_rim_of h g, J_mirror,
      mirrorView_mk, mirrorCov_mk _ 0, map_zero]
    rfl
  rw [view_polar h' ((not_congr rim_mirror).mpr g), view_polar h g, J_mirror,
    mirrorView_mk, map_zero]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext σ
  change L (co (KESU.mirror x) σ) * _ = _
  rw [hL.co_mirror, w_mirror]

/-! ## Shifts -/

variable {t : K}

lemma Null.shift (h : Null x ξ) (t : K) : Null (KESU.shift t x) ξ := ⟨h.tan, h.quad⟩

lemma Travel.shift (h : Travel x ξ y η) (t : K) :
    Travel (KESU.shift t x) ξ (KESU.shift t y) η := by
  have he : (KESU.shift t y).1 - (KESU.shift t x).1 = y.1-x.1 :=
    add_sub_add_right_eq_sub ..
  exact ⟨h.left.shift _, h.right.shift _, h.energy, by rw [he]; exact h.pos, by rw [he]; exact h.vel⟩

lemma mom_shift (ht : K.sin t = 0) (x : KESU) (θ : K) (ξ : Cov) :
    mom (KESU.shift t x) θ ξ = K.cos t • mom x θ ξ := by
  rw [mom, show (KESU.shift t x).1 - θ = x.1-θ+t from add_sub_right_comm ..,
    show (KESU.shift t x).2 = x.2 from rfl, mom, K.cos_add, K.sin_add, ht]
  kmodule K

lemma H_shift (ht : K.sin t = 0) (x : KESU) (θ : K) (ξ : Cov) :
    H (KESU.shift t x) θ ξ = K.cos t • H x θ ξ :=
  congrArg imQ (mom_shift ht x θ ξ)

lemma D_shift (ht : K.sin t = 0) (x : KESU) (θ : K) (ξ : Cov) :
    D (KESU.shift t x) θ ξ = K.cos t * D x θ ξ :=
  congrArg reQ (mom_shift ht x θ ξ)

lemma view_shift (hL : Width L) (ht : K.sin t = 0) (p : ℝ) (x : KESU) (ξ : Cov) :
    view L p (KESU.shift t x) ξ = view L p x ξ := by
  by_cases h : Core L x
  · rw [view_core ((core_shift hL ht).mpr h), view_core h,
      show (KESU.shift t x).1 = x.1+t from rfl, hL.add_of_sin_zero _ ht]
  have h' := (not_congr (core_shift hL ht)).mpr h
  by_cases g : Rim L p x
  · rw [view_rim_of h' ((rim_shift hL ht).mpr g), view_rim_of h g, mid_shift,
      hL.add_of_sin_zero _ ht]
    rfl
  rw [view_polar h' ((not_congr (rim_shift hL ht)).mpr g), view_polar h g]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext σ
  change L (co (KESU.shift t x) σ) * _ = _
  rw [co_shift, hL.add_of_sin_zero _ ht]
  rfl

/-! ## Locating radial rays -/

lemma core_iff_co (hL : Width L) (σ : Dir) :
    Core L x ↔ High 0 (s x / L (co x σ)) := by
  constructor
  · intro h
    obtain ⟨_, ht⟩ := hL.exactAt x.1
    exact (h.exact_co hL ht σ).div_high_zero_iff.mpr (h.high_s ht)
  · intro h
    obtain ⟨_, hc⟩ := hL.exactAt (co x σ)
    have hs := hc.div_high_zero_iff.mp h
    exact (core_iff (hc.also (hL.high_sub_co hs σ).sub_symm)).mpr hs

lemma core_iff_radial (hL : Width L) (h : K.sin (co x σ - t) = 0) :
    Core L x ↔ High 0 (s x / L t) := by
  rw [core_iff_co hL σ, hL.eq h]

lemma rim_iff_radial (hL : Width L) (hp : 0 < p) (h : K.sin (co x σ - t) = 0) :
    Rim L p x ↔ Price p (KESU.z x / L t) := by
  rw [rim_iff_co hL hp σ, hL.eq h]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays
