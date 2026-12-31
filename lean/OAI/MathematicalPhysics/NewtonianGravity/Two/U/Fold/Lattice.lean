module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
public import OAI.MathematicalPhysics.NewtonianGravity.Est
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Soft

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open ContinuousLinearMap renaming map_add → clm_add, map_sub → clm_sub, map_zero → clm_zero,
  map_neg → clm_neg, map_smul → clm_smul

section Lattice

/-! ## Lattice Hilbert space -/

/-- Real ℓ² on ℤ. Use `ev i` to take the value at site `i`. -/
def L : Type := lp (fun _ : ℤ => ℝ) 2

instance : NormedAddCommGroup L := inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℤ => ℝ) 2))
instance : InnerProductSpace ℝ L := inferInstanceAs (InnerProductSpace ℝ (lp (fun _ : ℤ => ℝ) 2))
instance : CompleteSpace L := inferInstanceAs (CompleteSpace (lp (fun _ : ℤ => ℝ) 2))

abbrev Lop := L →L[ℝ] L

def ev (i : ℤ) : L →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 i

variable (x y : L) (i j : ℤ)

lemma abs_le_norm : |ev i x| ≤ ‖x‖ :=
  lp.norm_apply_le_norm (p := 2) (by norm_num) x i

@[ext] lemma L.ext {x y : L} (h : ∀ i, ev i x = ev i y) : x = y :=
  lp.ext (funext h)

lemma inner_sum : HasSum (fun i => ev i x * ev i y) ⟪x, y⟫ :=
  (lp.hasSum_inner (𝕜 := ℝ) x y).congr_fun (fun _ => (Real.inner_apply ..).symm)

lemma sq_sum : HasSum (fun i => ev i x ^ 2) (‖x‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_sum x x).congr_fun fun _ => sq _

lemma norm_mono {x y : L} (h : ∀ i, |ev i x| ≤ |ev i y|) : ‖x‖ ≤ ‖y‖ :=
  lp.norm_mono (x := x) (y := y) (by norm_num) h

def pt (i : ℤ) : L := lp.single 2 i 1

lemma ev_pt : ev i (pt j) = if i = j then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] lemma ev_pt_self : ev i (pt i) = 1 := (ev_pt ..).trans (ite_eq_left rfl)

@[simp] lemma inner_pt : ⟪x, pt i⟫ = ev i x := by
  calc ⟪x, pt i⟫ = ⟪ev i x, 1⟫ := lp.inner_single_right _ _ _
    _ = ev i x := by rw [Real.inner_apply, mul_one]

@[simp] lemma norm_pt : ‖pt i‖ = 1 := by
  est [inner_pt (pt i) i, ev_pt_self i]

lemma ev_tendsto {α : Type} {l : Filter α} {i : α → ℤ} {x : α → L} {y : L}
    (hi : Tendsto i l cofinite) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun a => ev (i a) (x a)) l (𝓝 0) := by
  have hu := (sq_sum y).summable.tendsto_cofinite_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hu
  have h := (hu.comp hi).add (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  rw [add_zero] at h
  refine squeeze_zero_norm ?_ h
  intro a
  change |ev _ _| ≤ |ev _ _| + ‖x a - y‖
  have := abs_le_norm (x a - y) (i a)
  rw [clm_sub] at this
  est [this]

/-! ## Permutations and shifts -/

lemma memLp (x : L) : Memℓp (fun i => ev i x) 2 :=
  lp.memℓp x

def permLinear (e : ℤ ≃ ℤ) : L →ₗ[ℝ] L where
  toFun x := ⟨fun i => ev (e i) x,
    memℓp_gen (e.summable_iff.mpr ((memLp x).summable (by norm_num)) : _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma norm_perm (e : ℤ ≃ ℤ) : ‖permLinear e x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    (sq_sum (permLinear e x)).unique (e.hasSum_iff.mpr (sq_sum x) : _)

def perm (e : ℤ ≃ ℤ) : Lop :=
  (permLinear e).mkContinuous 1 fun x => by rw [one_mul, norm_perm]

def reflect : Lop := perm (Equiv.neg ℤ)
def shift (j : ℤ) : Lop := perm (Equiv.addRight j)

lemma ev_reflect : ev i (reflect x) = ev (-i) x := rfl
lemma ev_shift : ev i (shift j x) = ev (i+j) x := rfl

lemma norm_reflect : ‖reflect x‖ = ‖x‖ := norm_perm ..
lemma norm_shift : ‖shift j x‖ = ‖x‖ := norm_perm ..

lemma shift_inner : ⟪shift j x, y⟫ = ⟪x, shift (-j) y⟫ := by
  refine (inner_sum _ _).unique (((Equiv.addRight j).hasSum_iff.mpr
      (inner_sum x (shift (-j) y))).congr_fun fun i => ?_)
  change _ = ev (i+j) x * ev (i+j + -j) y
  rw [ev_shift, add_neg_cancel_right]

def T (j : ℤ) : Lop := shift (-j) + shift j

lemma T_apply : T j x = shift (-j) x + shift j x := rfl

lemma ev_T : ev i (T j x) = ev (i-j) x + ev (i+j) x := rfl

lemma norm_T : ‖T j x‖ ≤ 2 * ‖x‖ := by
  rw [T_apply]
  est [norm_shift x (-j), norm_shift x j]

lemma T_inner : ⟪T j x, y⟫ = ⟪x, T j y⟫ := by
  rw [T_apply, T_apply, inner_add_left, inner_add_right, shift_inner, shift_inner, neg_neg,
    add_comm]

lemma reflect_T : reflect (T j x) = T j (reflect x) := by
  ext i
  rw [ev_reflect, ev_T, ev_T, ev_reflect, ev_reflect, neg_add, neg_sub, add_comm]
  rw [add_comm (-i) j]
  rfl

/-! ## Diagonal operators -/

section

variable {d : ℤ → ℝ} {c : ℝ}

lemma diag_bound (h : ∀ i, |d i| ≤ c) : |d i * ev i x| ≤ |ev i (c • x)| := by
  rw [clm_smul, smul_eq_mul, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((h i).trans (le_abs_self c)) (abs_nonneg _)

def diagLinear (h : ∀ i, |d i| ≤ c) : L →ₗ[ℝ] L where
  toFun x := ⟨fun i => d i * ev i x,
    (memLp (c • x)).mono' fun i => diag_bound x i h⟩
  map_add' x y := L.ext fun i => mul_add (d i) (ev i x) (ev i y)
  map_smul' a x := L.ext fun i => mul_left_comm (d i) a (ev i x)

lemma norm_diag (h : ∀ i, |d i| ≤ c) : ‖diagLinear h x‖ ≤ c * ‖x‖ := by
  have hc := (abs_nonneg _).trans (h 0)
  conv => rhs; rw [← abs_of_nonneg hc, ← Real.norm_eq_abs, ← norm_smul]
  exact norm_mono fun i => diag_bound x i h

def diag (h : ∀ i, |d i| ≤ c) : Lop :=
  (diagLinear h).mkContinuous c fun x => norm_diag x h

lemma ev_diag (h : ∀ i, |d i| ≤ c) : ev i (diag h x) = d i * ev i x := rfl

lemma diag_inner (h : ∀ i, |d i| ≤ c) : ⟪diag h x, y⟫ = ⟪x, diag h y⟫ :=
  (inner_sum _ _).unique ((inner_sum _ _).congr_fun fun _ => by
    rw [ev_diag, ev_diag, mul_assoc, mul_left_comm])

end

def pointwise (u : L) : Lop :=
  diag (d := fun i => ev i u) (abs_le_norm u)

variable (u : L)

lemma ev_pointwise : ev i (pointwise u x) = ev i u * ev i x := rfl

lemma pointwise_comm : pointwise x y = pointwise y x :=
  L.ext fun _ => mul_comm ..

lemma pointwise_inner : ⟪pointwise u x, y⟫ = ⟪x, pointwise u y⟫ := diag_inner ..

lemma norm_pointwise : ‖pointwise x y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_diag y (d := fun i => ev i x) (abs_le_norm x)

lemma reflect_pointwise : reflect (pointwise x y) = pointwise (reflect x) (reflect y) := rfl

/-! ## Lattice equation and associated operators -/

def Baux (u : L) : Lop :=
  (-2 : ℝ) • pointwise u +
    (1/3 : ℝ) • (pointwise (T 1 u) + pointwise u * T 1 + T 1 * pointwise u)

lemma Baux_apply : Baux u x =
    (-2 : ℝ) • pointwise u x +
      (1/3 : ℝ) • (pointwise (T 1 u) x + pointwise u (T 1 x) + T 1 (pointwise u x)) := rfl

lemma Baux_comm : Baux x y = Baux y x := by
  rw [Baux_apply, Baux_apply, pointwise_comm x y, pointwise_comm x, pointwise_comm y (T 1 x),
    add_comm (pointwise (T 1 x) y)]

lemma norm_Baux : ‖Baux x y‖ ≤ 4 * ‖x‖ * ‖y‖ := by
  rw [Baux_apply]
  est [norm_pointwise x y, norm_pointwise (T 1 x) y, norm_pointwise x (T 1 y),
    norm_T x 1, norm_T y 1, norm_T (pointwise x y) 1]

def Blinear : L →ₗ[ℝ] Lop where
  toFun := Baux
  map_add' x y := ContinuousLinearMap.ext fun u => by
    rw [Baux_comm, clm_add, add_apply, Baux_comm u x, Baux_comm u y]
  map_smul' c x := ContinuousLinearMap.ext fun u => by
    rw [Baux_comm, clm_smul, smul_apply, Baux_comm, RingHom.id_apply]

lemma norm_Blinear : ‖Blinear x‖ ≤ 4 * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by est) (norm_Baux x)

def B : L →L[ℝ] Lop := Blinear.mkContinuous 4 norm_Blinear

lemma norm_B : ‖B x‖ ≤ 4 * ‖x‖ := norm_Blinear x

lemma norm_B_apply : ‖B x y‖ ≤ 4 * ‖x‖ * ‖y‖ := norm_Baux ..

lemma B_comm : B x y = B y x := Baux_comm ..

lemma B_apply : B x y =
    (-2 : ℝ) • pointwise x y +
      (1/3 : ℝ) • (pointwise (T 1 x) y + pointwise x (T 1 y) + T 1 (pointwise x y)) := rfl

lemma B_inner : ⟪B u x, y⟫ = ⟪x, B u y⟫ := by
  simp only [B_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, pointwise_inner, T_inner]
  rw [add_right_comm _ _ ⟪x, pointwise u (T 1 y)⟫]

lemma reflect_B : reflect (B x y) = B (reflect x) (reflect y) := by
  simp only [B_apply, clm_add, clm_smul, reflect_pointwise, reflect_T]

/-! We write the equations in terms of `a` (= `m⁻¹`) and `b`. -/

def P (a b : ℝ) : Lop := 1 + b • T 1 + a • T 2

/-- Stationary lattice operator in the coordinates `x_i=-m u_i/6`, with `a=m⁻¹`. -/
def H (a b : ℝ) (u : L) : L := P a b u + (1/2 : ℝ) • B u u

/-- Its derivative in the `u` slot. -/
def A (a b : ℝ) (u : L) : Lop := P a b + B u

variable (a b : ℝ)

lemma P_apply : P a b x = x + b • T 1 x + a • T 2 x := rfl

lemma A_apply : A a b u x = P a b x + B u x := rfl

lemma A_inner : ⟪A a b u x, y⟫ = ⟪x, A a b u y⟫ := by
  simp only [A_apply, P_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, B_inner, T_inner]

lemma reflect_H : reflect (H a b u) = H a b (reflect u) := by
  simp only [H, P_apply, clm_add, clm_smul, reflect_T, reflect_B]

lemma reflect_A : reflect (A a b u x) = A a b (reflect u) (reflect x) := by
  simp only [A_apply, P_apply, clm_add, clm_smul, reflect_T, reflect_B]

/-! ### Site formulas

Also to be used with interval scalars. -/

section

variable {R : Type} [Add R] [Sub R] [Mul R] [Div R] [One R] [NatCast R]

def hSite (a b l s x t r : R) : R :=
  x - x*x + (b + x/3) * (s+t) + (s*s + t*t)/6 + a*(l+r)

def diagSite (s x t : R) : R := 1 - (x+x) + (s+t)/3
def edgeSite (b x y : R) : R := b + (x+y)/3

def aSite (a b s x t dl ds dx dt dr : R) : R :=
  diagSite s x t * dx + edgeSite b s x * ds + edgeSite b x t * dt + a*(dl+dr)

end

lemma ev_H : ev i (H a b x) =
    hSite a b (ev (i-2) x) (ev (i-1) x) (ev i x) (ev (i+1) x) (ev (i+2) x) := by
  simp only [H, P_apply, B_apply, hSite, clm_add, clm_smul, smul_eq_mul, ev_pointwise, ev_T]
  est

lemma ev_A : ev i (A a b x y) =
    aSite a b (ev (i-1) x) (ev i x) (ev (i+1) x)
      (ev (i-2) y) (ev (i-1) y) (ev i y) (ev (i+1) y) (ev (i+2) y) := by
  simp only [A_apply, P_apply, B_apply, aSite, diagSite, edgeSite, clm_add, clm_smul,
    smul_eq_mul, ev_pointwise, ev_T]
  est

lemma cube_sum :
    HasSum (fun i => (ev (i-1) x + ev (i+1) x - (ev i x + ev i x)) * (ev i x * ev i x))
      ⟪x, B x x⟫ := by
  have h : ⟪x, B x x⟫ = ⟪T 1 x - (x + x), pointwise x x⟫ := by
    rw [B_apply, pointwise_comm (T 1 x)]
    have k : ⟪x, pointwise x (T 1 x)⟫ = ⟪T 1 x, pointwise x x⟫ := by
      rw [← pointwise_inner, real_inner_comm]
    simp only [inner_add_left, inner_sub_left, inner_add_right, real_inner_smul_right, k,
      ← T_inner]
    est
  rw [h]
  exact inner_sum (T 1 x - (x + x)) (pointwise x x)

/-! ### Smoothness, derivative and Lipschitz estimates -/

section
open AutoDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ∞ω} {p v : X} {f g : X → ℝ} {df dg : ℝ} {h : X → L} {dh : L}

@[ad_rule] lemma cd_A (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hh : ContDiffAt ℝ n h p) :
    ContDiffAt ℝ n (fun z => A (f z) (g z) (h z)) p := by
  unfold A P; cd [hf, hg, hh]

@[ad_rule] lemma cd_H (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hh : ContDiffAt ℝ n h p) :
    ContDiffAt ℝ n (fun z => H (f z) (g z) (h z)) p := by
  unfold H P; cd [hf, hg, hh]

lemma fd_P (hf : FD ℝ f p v df) (hg : FD ℝ g p v dg) :
    FD ℝ (fun z => P (f z) (g z)) p v (dg • T 1 + df • T 2) :=
  (((hg.smul_const (T 1)).const_add 1).add (hf.smul_const (T 2)) : _)

@[ad_rule] lemma fd_A (hf : FD ℝ f p v df) (hg : FD ℝ g p v dg) (hh : FD ℝ h p v dh) :
    FD ℝ (fun z => A (f z) (g z) (h z)) p v (dg • T 1 + df • T 2 + B dh) :=
  ((fd_P hf hg).add (hh.const_clm B) : _)

@[ad_rule] lemma fd_H (hf : FD ℝ f p v df) (hg : FD ℝ g p v dg) (hh : FD ℝ h p v dh) :
    FD ℝ (fun z => H (f z) (g z) (h z)) p v
      (dg • T 1 (h p) + df • T 2 (h p) + A (f p) (g p) (h p) dh) := by
  have hd := ((fd_P hf hg).clm_apply hh).add
    (((hh.const_clm B).clm_apply hh).const_smul (1/2))
  rw [add_assoc, B_comm dh, smul_add, ← add_smul,
    show (1:ℝ)/2 + 1/2 = 1 by est, one_smul] at hd
  exact hd

end

lemma norm_T_op : ‖T j‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by est) fun x => norm_T x j

lemma A_sub_le (b c : ℝ) (x y : L) :
    ‖A a b x - A a c y‖ ≤ 2 * |b-c| + 4 * ‖x-y‖ := by
  unfold A P
  rw [add_sub_add_comm, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
    ← sub_smul, ← clm_sub]
  est [norm_T_op 1, norm_B (x-y)]

lemma H_sub (c : ℝ) : H a b x - H a c x = (b-c) • T 1 x := by
  unfold H
  rw [P_apply, P_apply, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub, ← sub_smul]

end Lattice

section Compression

open scoped Classical

/-! ## Masks and support -/

variable {s t : Set ℤ} {i : ℤ} {x : L}

def Supported (s : Set ℤ) (x : L) : Prop :=
  ∀ ⦃i⦄, i ∉ s → ev i x = 0

def mask (s : Set ℤ) : Lop :=
  diag (c := 1) (d := fun i => if i ∈ s then 1 else 0) (fun i => by split <;> est)

lemma ev_mask_mem (hi : i ∈ s) (x : L) : ev i (mask s x) = ev i x := by
  rw [mask, ev_diag, ite_eq_left hi, one_mul]

lemma mask_support (s : Set ℤ) (x : L) : Supported s (mask s x) := by
  intro i hi
  rw [mask, ev_diag, ite_eq_right hi, zero_mul]

lemma Supported.mask_eq (hx : Supported s x) : mask s x = x := by
  ext i
  by_cases hi : i ∈ s
  · exact ev_mask_mem hi _
  · rw [mask_support _ _ hi, hx hi]

lemma supported_iff : Supported s x ↔ mask s x = x :=
  ⟨Supported.mask_eq, fun h => by rw [← h]; exact mask_support ..⟩

@[simp] lemma mask_mask (s : Set ℤ) (x : L) : mask s (mask s x) = mask s x :=
  (mask_support _ _).mask_eq

lemma mask_add (s : Set ℤ) (x : L) : mask s x + mask sᶜ x = x := by
  ext i
  rw [clm_add]
  by_cases hi : i ∈ s
  · rw [ev_mask_mem hi, mask_support _ _ (not_not.mpr hi), add_zero]
  · rw [mask_support _ _ hi, zero_add, ev_mask_mem (mem_compl hi)]

lemma mask_compl (s : Set ℤ) (x : L) : mask sᶜ x = x - mask s x := by
  rw [eq_sub_iff_add_eq, add_comm, mask_add]

@[simp] lemma mask_mask_compl (s : Set ℤ) (x : L) : mask s (mask sᶜ x) = 0 := by
  rw [mask_compl, clm_sub, mask_mask, sub_self]

@[simp] lemma mask_compl_mask (s : Set ℤ) (x : L) : mask sᶜ (mask s x) = 0 := by
  rw [mask_compl, mask_mask, sub_self]

lemma Supported.mask_inter (hx : Supported s x) (t : Set ℤ) : Supported (s ∩ t) (mask t x) := by
  intro i hi
  by_cases ht : i ∈ t
  · rw [ev_mask_mem ht]
    exact hx fun h => hi ⟨h, ht⟩
  · exact mask_support _ _ ht

lemma mask_inner (s : Set ℤ) (x y : L) : ⟪mask s x, y⟫ = ⟪x, mask s y⟫ :=
  diag_inner ..

lemma Supported.inner (hx : Supported s x) (y : L) : ⟪x, mask s y⟫ = ⟪x, y⟫ := by
  rw [← mask_inner, hx.mask_eq]

lemma norm_mask_add (s : Set ℤ) (x : L) :
    ‖mask s x‖ ^ 2 + ‖mask sᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, mask_inner, mask_mask, mask_inner, mask_mask,
    ← inner_add_right, mask_add]

lemma norm_mask (s : Set ℤ) (x : L) : ‖mask s x‖ ≤ ‖x‖ := by
  est [norm_mask_add s x]

/-! ## Splitting and compression -/

def signed (t : Set ℤ) (x : L) : L := mask tᶜ x - mask t x

lemma ev_signed (t : Set ℤ) (x : L) (i : ℤ) :
    ev i (signed t x) = if i ∈ t then -ev i x else ev i x := by
  rw [signed, clm_sub, mask_compl, clm_sub]
  split
  · rw [ev_mask_mem ‹_›, sub_self, zero_sub]
  · rw [mask_support _ _ ‹_›, sub_zero, sub_zero]

lemma Supported.signed_support (hx : Supported s x) (t : Set ℤ) :
    Supported s (signed t x) :=
  fun i hi => by rw [ev_signed, hx hi, neg_zero, ite_self]

lemma norm_signed (t : Set ℤ) (x : L) : ‖signed t x‖ ≤ ‖x‖ :=
  norm_mono fun i => by rw [ev_signed]; split <;> simp only [abs_neg, le_refl]

def Split (s t : Set ℤ) (c : ℝ) (f : Lop) : Prop :=
  ∀ ⦃x⦄, Supported s x → c * ‖x‖ ^ 2 ≤ ⟪signed t x, f x⟫

def compress (s : Set ℤ) (f : Lop) : Lop := mask s * f * mask s + mask sᶜ

lemma compress_apply (s : Set ℤ) (f : Lop) (x : L) :
    compress s f x = mask s (f (mask s x)) + mask sᶜ x := rfl

variable {c d a b : ℝ} {f g : Lop} {u : L}

lemma compress_symm (s : Set ℤ) (hf : ∀ x y, ⟪f x, y⟫ = ⟪x, f y⟫) (x y : L) :
    ⟪compress s f x, y⟫ = ⟪x, compress s f y⟫ := by
  simp only [compress_apply, inner_add_left, inner_add_right, mask_inner, hf]

namespace Split

lemma lower_mask (hf : Split s t c f) (hx : Supported s x) : c * ‖x‖ ≤ ‖mask s (f x)‖ := by
  have h := hf hx
  rw [← (hx.signed_support t).inner] at h
  rcases (norm_nonneg x).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]; exact norm_nonneg _
  est [hp, h, norm_signed t x]

lemma lower (hf : Split s t c f) (hx : Supported s x) : c * ‖x‖ ≤ ‖f x‖ :=
  (hf.lower_mask hx).trans (norm_mask ..)

lemma perturb (hf : Split s t c f) (hg : ‖g - f‖ ≤ c - d) : Split s t d g := by
  intro x hx
  have h := (g - f).le_opNorm x
  have err : |⟪signed t x, (g - f) x⟫| ≤ (c-d) * ‖x‖ ^ 2 := by
    est [h, norm_signed t x, hg]
  rw [sub_apply, inner_sub_right] at err
  est [err, hf hx]

lemma lower_compress (hf : Split s t c f) (hc : 0 < c) (hc' : c ≤ 1) (x : L) :
    c * ‖x‖ ≤ ‖compress s f x‖ := by
  have n := norm_mask_add s (compress s f x)
  have e₁ : mask s (compress s f x) = mask s (f (mask s x)) := by simp [compress_apply]
  have e₂ : mask sᶜ (compress s f x) = mask sᶜ x := by simp [compress_apply]
  rw [e₁, e₂] at n
  est [hc, hc', hf.lower_mask (mask_support s x), norm_mask_add s x, n]

private lemma bijective_of_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖T x‖)
    (hs : T.toLinearMap.IsSymmetric) : Function.Bijective T := by
  have an : AntilipschitzWith ⟨c⁻¹, (inv_pos.mpr hc).le⟩ T :=
    T.antilipschitz_of_bound fun x => (le_inv_mul_iff₀ hc).mpr (h x)
  have : CompleteSpace T.toLinearMap.range :=
    (an.isClosed_range T.uniformContinuous).completeSpace_coe
  exact ⟨an.injective, LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp
    (hs.orthogonal_range.trans (LinearMap.ker_eq_bot.mpr an.injective)))⟩

lemma bijective (hf : Split s t c (A a b u)) (hc : 0 < c) (hc' : c ≤ 1) :
    Function.Bijective (compress s (A a b u)) :=
  bijective_of_lower _ hc (hf.lower_compress hc hc') (compress_symm s (fun _ _ => A_inner ..))

lemma solve (hf : Split s t c (A a b u)) (hc : 0 < c) (hc' : c ≤ 1) (y : L) :
    ∃ x, Supported s x ∧ mask s (A a b u x) = mask s y := by
  obtain ⟨x, hx⟩ := (hf.bijective hc hc').surjective y
  exact ⟨mask s x, mask_support .., by simp [← hx, compress_apply]⟩

lemma of_blocks (hf : ∀ x y, ⟪f x, y⟫ = ⟪x, f y⟫)
    (hp : ∀ x, Supported (s ∩ tᶜ) x → c * ‖x‖ ^ 2 ≤ ⟪x, f x⟫)
    (hn : ∀ x, Supported (s ∩ t) x → c * ‖x‖ ^ 2 ≤ ⟪x, -(f x)⟫) : Split s t c f := by
  intro x hx
  let p := mask tᶜ x
  let n := mask t x
  change _ ≤ ⟪p - n, f x⟫
  rw [← norm_mask_add t x, mul_add]
  apply (add_le_add (hn n (hx.mask_inter t)) (hp p (hx.mask_inter tᶜ))).trans
  have h : n + p = x := mask_add ..
  have k : ⟪p, f n⟫ = ⟪n, f p⟫ := by rw [real_inner_comm, hf]
  rw [← h, clm_add, inner_sub_left, inner_add_right, inner_add_right, inner_neg_right, k]
  est

end Split

/-! ## Local test -/

/-- Lower bound by row dominance in a tridiagonal compressed block. -/
private lemma tri {k : ℤ} {g : ℝ} (hg : 0 ≤ g)
    {s : Set ℤ} {x y : L} (hx : Supported s x)
    (h : ∀ i ∈ s, ∃ d l r,
      ev i y = d * ev i x + l * ev (i-k) x + r * ev (i+k) x ∧
      c + 2*g ≤ d ∧ (i-k ∈ s → |l| ≤ g) ∧ (i+k ∈ s → |r| ≤ g)) :
    c * ‖x‖ ^ 2 ≤ ⟪x, y⟫ := by
  have hv : (c+g) * ‖x‖ ^ 2 - (g/2) * (‖x‖ ^ 2 + ‖x‖ ^ 2) = c * ‖x‖ ^ 2 := by est
  have sh (j : ℤ) : HasSum (fun i => ev (i+j) x ^ 2) (‖x‖ ^ 2) :=
    ((Equiv.addRight j).hasSum_iff.mpr (sq_sum x) : _)
  rw [← hv]
  refine hasSum_le ?_ (((sq_sum x).mul_left (c+g)).sub
    (((sh (-k)).add (sh k)).mul_left (g/2))) (inner_sum x y)
  intro i
  rw [← sub_eq_add_neg]
  by_cases hi : i ∈ s
  · obtain ⟨d, l, r, he, hd, hl, hr⟩ := h i hi
    have edge (j : ℤ) (z : ℝ) (hz : j ∈ s → |z| ≤ g) :
        -(g/2) * (ev i x ^ 2 + ev j x ^ 2) ≤ ev i x * z * ev j x := by
      by_cases hj : j ∈ s
      · est [hz hj, sq_nonneg (ev i x - ev j x), sq_nonneg (ev i x + ev j x)]
      · rw [hx hj]
        est [hg]
    rw [he]
    est [hd, edge _ _ hl, edge _ _ hr]
  · rw [hx hi]
    est [hg]

/-- Pointwise inequalities certifying a split with negative sector `s ∩ t`.
`w` is an auxiliary weight chosen so the positive block, after subtracting
`(T 1 - diagonal w)^2/8` (square before restricting), is diagonally dominant. -/
structure Test (s t : Set ℤ) (b : ℝ) (u : L) (w : ℤ → ℝ) : Prop where
  bounded (i : ℤ) : |w i| ≤ 2
  pos : ∀ i ∈ s ∩ tᶜ, 0.24 ≤ diagSite (ev (i-1) u) (ev i u) (ev (i+1) u) - (2+w i ^ 2)/8
  edge : ∀ i ∈ s ∩ tᶜ, i+1 ∈ s ∩ tᶜ →
    |edgeSite b (ev i u) (ev (i+1) u) + (w i + w (i+1))/8| ≤ 0.09
  neg : ∀ i ∈ s ∩ t, diagSite (ev (i-1) u) (ev i u) (ev (i+1) u) ≤ -0.5
  sparse : ∀ i ∈ t, i+1 ∉ t

variable {w : ℤ → ℝ}

private lemma Test.pos_block (h : Test s t b u w) (x : L) (hx : Supported (s ∩ tᶜ) x) :
    0.06 * ‖x‖ ^ 2 ≤ ⟪x, A 8⁻¹ b u x⟫ := by
  let K (y : L) := T 1 y - diag h.bounded y
  let r := A 8⁻¹ b u x - (8⁻¹ : ℝ) • K (K x)
  have ks (y : L) : ⟪x, K y⟫ = ⟪K x, y⟫ := by
    rw [inner_sub_left, inner_sub_right, T_inner, diag_inner]
  suffices 0.06 * ‖x‖ ^ 2 ≤ ⟪x, r⟫ by
    rw [inner_sub_right, real_inner_smul_right, ks] at this
    est [this]
  refine tri (k := 1) (g := 0.09) (by est) hx fun i hi => ?_
  have hl := h.edge (i-1)
  rw [sub_add_cancel] at hl
  refine ⟨_, _, _, ?_, le_trans (by est) (h.pos i hi), fun hj => hl hj hi, h.edge i hi⟩
  simp only [r, K, clm_sub, clm_smul, smul_eq_mul, ev_A, aSite, ev_T, ev_diag]
  rw [sub_add_cancel, add_sub_cancel_right,
    show i-1-1 = i-2 by omega, show i+1+1 = i+2 by omega]
  est

lemma Test.split (h : Test s t b u w) : Split s t 0.06 (A 8⁻¹ b u) := by
  refine Split.of_blocks (fun _ _ => A_inner ..) h.pos_block (fun x hx => ?_)
  refine tri (k := 2) (g := 1/8) (by est) hx fun i hi => ?_
  have hl : i-1 ∉ s ∩ t := by
    intro hj
    have := h.sparse _ hj.2
    rw [sub_add_cancel] at this
    exact this hi.2
  have hr : i+1 ∉ s ∩ t := fun hj => h.sparse _ hi.2 hj.2
  refine ⟨-(diagSite (ev (i-1) u) (ev i u) (ev (i+1) u)), -1/8, -1/8,
    ?_, by est [h.neg i hi], fun _ => by est, fun _ => by est⟩
  rw [clm_neg, ev_A, hx hl, hx hr, aSite]
  est

/-! ## Projected boundary problem

`v` specifies exterior values and `r` is a source term. -/

def G (s : Set ℤ) (a b : ℝ) (v r u : L) : L :=
  mask s (H a b (mask s u + mask sᶜ v) - r) + (mask sᶜ u - mask sᶜ v)

variable {v r : L}

lemma G_of_boundary (h : mask sᶜ u = mask sᶜ v) :
    G s a b v r u = mask s (H a b u - r) := by
  rw [G, ← h, mask_add, sub_self, add_zero]

lemma G_zero :
    G s a b v r u = 0 ↔ mask sᶜ u = mask sᶜ v ∧ mask s (H a b u) = mask s r := by
  constructor
  · intro h
    have g := congrArg (mask sᶜ) h
    rw [G, clm_add, mask_compl_mask, zero_add, clm_sub, mask_mask, mask_mask, clm_zero,
      sub_eq_zero] at g
    rw [G_of_boundary g, clm_sub, sub_eq_zero] at h
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    rw [G_of_boundary g, clm_sub, h, sub_self]

lemma has_G (s : Set ℤ) (a b : ℝ) (v r u : L) :
    HasFDerivAt (G s a b v r) (compress s (A a b (mask s u + mask sᶜ v))) u := by
  unfold G
  cd
  intro x
  simp only [zero_smul, zero_add, compress_apply]

lemma fderiv_G (r : L) (h : mask sᶜ u = mask sᶜ v) :
    fderiv ℝ (G s a b v r) u = compress s (A a b u) := by
  rw [(has_G ..).fderiv, ← h, mask_add]

lemma compress_sub_le (s : Set ℤ) (f g : Lop) :
    ‖compress s f - compress s g‖ ≤ ‖f - g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [sub_apply, compress_apply, compress_apply, add_sub_add_right_eq_sub, ← clm_sub,
    ← sub_apply (f := f)]
  exact (norm_mask ..).trans (((f - g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_mask ..) (norm_nonneg _)))

lemma lip_G (s : Set ℤ) (a b : ℝ) (v r x y : L) :
    ‖fderiv ℝ (G s a b v r) x - fderiv ℝ (G s a b v r) y‖ ≤ 4 * ‖x - y‖ := by
  rw [(has_G ..).fderiv, (has_G ..).fderiv]
  apply (compress_sub_le ..).trans
  apply (A_sub_le ..).trans
  rw [sub_self, abs_zero, mul_zero, zero_add, add_sub_add_right_eq_sub, ← clm_sub]
  est [norm_mask s (x-y)]

/-! ## The domains we will use -/

def punct : Set ℤ := {i | i ≠ 0}
def nearest : Set ℤ := {i | i = 1 ∨ i = -1}
def past : Set ℤ := {i | i < 0}

lemma mask_center (x : L) : mask punctᶜ x = (ev 0 x) • pt 0 := by
  ext i
  rw [clm_smul, smul_eq_mul, ev_pt]
  split
  · subst i
    rw [ev_mask_mem (show (0 : ℤ) ∈ punctᶜ from not_not.mpr rfl), mul_one]
  · exact (mask_support _ _ (show i ∉ punctᶜ from not_not.mpr ‹i ≠ 0›)).trans
      (mul_zero _).symm

lemma supported_punct : Supported punct x ↔ ev 0 x = 0 :=
  ⟨fun h => h (not_not.mpr rfl), fun h i hi => by rw [not_not.mp hi, h]⟩

lemma reflect_punct (x : L) : reflect (mask punct x) = mask punct (reflect x) := by
  ext i
  rw [ev_reflect]
  by_cases hi : i ∈ punct
  · rw [ev_mask_mem hi, ev_mask_mem (show -i ∈ punct from neg_ne_zero.mpr hi)]
    rfl
  · rw [not_not.mp hi, neg_zero, mask_support _ _ (not_not.mpr rfl),
      mask_support _ _ (not_not.mpr rfl)]

end Compression

/-! ## Certificate targets -/

/-- Reference for quoting bounds and for the past seed. -/
def b0 : ℝ := -0.54766673311259

/-- Certification targets for the homoclinic fold. See
`FoldSeed.lower`, `FoldSeed.validate` for the inverse bound and the
validation resulting from these. -/
structure FoldSeed (u e : L) (b : ℝ) : Prop where
  support : Supported (Icc (-64) 64) u ∧ Supported (Icc (-64) 64) e
  symm : reflect u = u ∧ reflect e = e
  e0 : ev 0 e = 1
  u0 : ev 0 u ∈ Icc 0.81 0.89
  tails (i : ℤ) : 18 ≤ |i| → |ev i u| < 1e-5 ∧ |ev i e| < 1e-5
  norm_u : ‖u‖ ≤ 2
  norm_e : ‖e‖ ≤ 1.1
  b_err : |b - b0| ≤ 4e-15
  residual : ‖H 8⁻¹ b u‖ ≤ 1e-21
  residual' : ‖A 8⁻¹ b u e‖ ≤ 1e-21
  pair1 : ⟪e, T 1 u⟫ ∈ Icc 1.9281 1.9299
  pair2 : ⟪e, T 2 u⟫ ∈ Icc 0.2341 0.2349
  cube : ⟪e, B e e⟫ ≤ -1.65
  test : ∃ w, Test punct nearest b u w

/-! ### Seven forward steps of the past solution with derivative -/

abbrev Window (R : Type) := Fin 4 → R

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Div R] [Inv R] [Zero R] [One R] [NatCast R]

/-- Shift the four-position window one step at `m=8`. -/
def advance (b : R) (x : Window R) : Window R :=
  Soft.four (x 1) (x 2) (x 3)
    (-8 * hSite 8⁻¹ b (x 0) (x 1) (x 2) (x 3) 0)

def dadvance (b : R) (x d : Window R) : Window R :=
  Soft.four (d 1) (d 2) (d 3)
    (-8 * aSite 8⁻¹ b (x 1) (x 2) (x 3) (d 0) (d 1) (d 2) (d 3) 0)

/-- Advance the window and its tangent at the same time. -/
def advanceD (b : R) (z : Window R × Window R) :=
  (advance b z.1, dadvance b z.1 z.2)

end

/-- Desired bounds after seven steps (positions 5, 6, 7, 8 and their derivatives). -/
structure Escape (z : Window ℝ × Window ℝ) : Prop where
  value : z.1 3 ∈ Ioo (-1642227) (-1642225)
  velocity : z.2 3 ∈ Ioo (-693396232) (-693391779)
  before (i : Fin 4) : i ≠ 3 → |z.1 i| < 1300 ∧ |z.2 i| < 400000

/-- Certification targets for the large arc. `forward` is the seven-step
continuation from positions −2 through 1, with tolerances on the two last
past unknowns (−2 and −1) and their derivatives.

Here `u` (`d`) includes the boundary values `0,-0.05` (respectively their
derivatives `0,-1`); the vector of past unknowns is `mask past u`. -/
structure PastSeed (u d : L) : Prop where
  support : Supported (Icc (-64) 1) u ∧ Supported (Icc (-64) 1) d
  boundary : mask pastᶜ u = (-0.05 : ℝ) • pt 1
  boundary' : mask pastᶜ d = -pt 1
  small : ∀ i ∈ past, |ev i u| < 0.010
  norm_u : ‖mask past u‖ < 0.02
  norm_d : ‖mask past d‖ < 1
  residual : ‖mask past (H 8⁻¹ b0 u)‖ < 1e-19
  residual' : ‖mask past (A 8⁻¹ b0 u d)‖ < 1e-19
  test : ∃ w, Test past ∅ b0 u w
  forward (b x y dx dy : ℝ) :
    |b - b0| ≤ 3e-13 →
    |x - ev (-2) u| ≤ 4e-11 → |y - ev (-1) u| ≤ 4e-11 →
    |dx - ev (-2) d| ≤ 2e-7 → |dy - ev (-1) d| ≤ 2e-7 →
    Escape ((advanceD b)^[7] (Soft.four x y 0 (-0.05), Soft.four dx dy 0 (-1)))

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
