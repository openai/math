module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Transporting both polarizations through the disk

Algebra for the high pulse long legs (ADS qpre). Empty geometry and
unperturbed radial optical phase.

All entries are in Cartesian lab coordinates on the stereographic disk.
We set

* x = radial angle, S = sin x, Z = cos x
* a = 1 + Z (stereographic spatial factor)
* b = S Z (comparable to minimum distance to ends).

`mid_pair` is the TT transport identity. On a spherical matrix amplitude
(with the appropriate factors), the whole subprincipal TT term is just an
ordinary angle derivative times a scalar weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped TensorRing.Gen

section
open scoped KArith

open ZoomCalc Ext
open Ext.EE (pair)
open Echo.Rays (Dir)
open scoped Matrix

variable [Zoom]

/-! ## Empty geometry -/

local notation "S" => K.sin
local notation "Z" => K.cos

def a (x : K) := 1 + K.cos x
def b (x : K) := K.sin x * K.cos x
def F (x : K) := K.sin x / K.cos x

/-- On the open radius, away from both endpoints. -/
structure Live (x : K) : Prop where
  sn : K.sin x ≠ 0
  cs : K.cos x ≠ 0
  aa : a x ≠ 0

def diag (c d : K) : KMat 4 4 := Matrix.diagonal (ktx c (fun _ => d))

/-- Compact metric, empty disk. -/
def g (x : K) := diag (-1) (a x^2)
def u (x : K) := diag (-1) ((a x)⁻¹^2)

def time : KV 4 := ktx 1 0

variable (σ : Dir) (x : K) (n : KS2)

/-- Momentum (covector). -/
def p : KV 4 := ktx 1 ((-σ.val * a x) • n.val)

/-- First derivative of physical metric in compact units, i.e.
`Z^3 * ∂(g / Z^2)`. -/
def dg : Fin 4 → KMat 4 4 :=
  Fin.cons 0 (fun i =>
    diag (-2 * S x * a x * n.val i) (2 * S x * a x^2 * n.val i))

/-- `Z` times derivative of `p`. -/
def dp : Fin 4 → KV 4 :=
  Fin.cons 0 (fun i => ktx 0 fun j =>
    -σ.val * Z x * ((a x^2 / S x) * ((if i=j then 1 else 0) - n.val i * n.val j) -
      S x * a x * n.val i * n.val j))

lemma time_pair (p : KV 4) : p ⬝ᵥ time = p 0 := by
  simp only [dotProduct, Fin.sum_univ_succ, time, ktx_zero, ktx_succ, Pi.zero_apply, mul_zero,
    mul_one, Finset.sum_const_zero, add_zero]

lemma gauge : p σ x n ⬝ᵥ time = 1 := by rw [time_pair]; rfl

lemma symm_g : (g x).IsSymm := Matrix.isSymm_diagonal _

lemma symm_dg (i) : (dg x n i).IsSymm := by
  cases i using Fin.cases with
  | zero => exact Matrix.isSymm_zero
  | succ i => rw [dg, Fin.cons_succ]; exact Matrix.isSymm_diagonal _

lemma det_g : (g x).det = - (a x ^ 3) ^ 2 := by
  rw [g, diag, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [ktx_zero, ktx_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  karith

variable {σ x n}

lemma gu (h : a x ≠ 0) : g x * u x = 1 := by
  unfold g u diag
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i
  cases i using Fin.cases
  · simp
  · rw [ktx_succ, ktx_succ, ← mul_pow, mul_inv_cancel₀ h, one_pow]

lemma setup (h : a x ≠ 0) : SW.Setup (g x) (u x) (p σ x n) time :=
  ⟨symm_g _, gu h, gauge ..⟩

lemma ray (h : a x ≠ 0) :
    u x *ᵥ p σ x n = ktx (-1) ((-σ.val / a x) • n.val) := by
  ext i
  rw [u, diag, Matrix.mulVec_diagonal, p]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [ktx_succ, Pi.smul_apply, smul_eq_mul]
    tensor_ring [mul_inv_cancel₀ h]

lemma null (h : a x ≠ 0) : SW.sq (u x) (p σ x n) = 0 := by
  rw [SW.sq, ray h, p, ktx_dotProduct, dotProduct_smul, smul_dotProduct, n.property]
  tensor_ring [mul_inv_cancel₀ h, σ.val_mul]

/-! ## The polarization plane -/

structure Free (n : KS2) (B : KMat 3 3) : Prop where
  symm : B.IsSymm
  normal : B *ᵥ n.val = 0
  trace : B.trace = 0

/-- Take spatial block. -/
def block (y : KMat 4 4) : KMat 3 3 := Matrix.of fun i j => y i.succ j.succ

lemma shore_top (M : KMat 3 3) (j) : shore M 0 j = 0 := rfl

lemma shore_bot (M : KMat 3 3) (i) : shore M i 0 = 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [shore, Matrix.of_apply, Fin.cons_succ]; rfl

lemma shore_ss (M : KMat 3 3) (i j : Fin 3) : shore M i.succ j.succ = M i j := by
  rw [shore, Matrix.of_apply, Fin.cons_succ, ktx_succ]

lemma block_shore (M) : block (shore M) = M :=
  Matrix.ext (shore_ss M)

attribute [local simp] shore_top shore_bot shore_ss

lemma linear_shore : IsLinearMap K shore where
  map_add _ _ := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  map_smul _ _ := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

lemma linear_block : IsLinearMap K block := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma shore_vec (M t r) : shore M *ᵥ ktx t r = ktx 0 (M *ᵥ r) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp only [shore_bot, zero_mul, zero_add, shore_ss, ktx_succ]; rfl

lemma pair_shore (M y) : pair (shore M) y = pair M (block y) := by
  rw [EE.pair, EE.pair, Fin.sum_univ_succ]
  simp only [show ∀ f : Fin 4 → K, (∑ i, f i) = f 0 + ∑ i : Fin 3, f i.succ from
    fun _ => Fin.sum_univ_succ _,
    shore_top, shore_bot, shore_ss, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

lemma diag_shore (M c d) : pair (diag c d) (shore M) = d * M.trace := by
  simp only [EE.pair, diag, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp only [shore_top, shore_ss, ktx_succ, mul_zero, zero_add, ← Finset.mul_sum]
  rfl

lemma raise_shore (M c d) : EE.raise (diag c d) (shore M) = d^2 • shore M := by
  ext i j
  rw [EE.raise, diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => rw [ktx_succ, ktx_succ]; karith

variable {y : KMat 4 4} {B : KMat 3 3}

lemma slice_shore (hy : B.IsSymm) : SW.Slice time (shore B) := by
  refine ⟨?_, by rw [time, shore_vec, Matrix.mulVec_zero, ktx_zero_zero]⟩
  ext i j
  rw [Matrix.transpose_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  exact hy.apply ..

lemma shore_block (hy : SW.Slice time y) : shore (block y) = y := by
  have hz (i) : y i 0 = 0 := (time_pair (y i)).symm.trans (congrFun hy.2 i)
  ext i j
  cases i using Fin.cases with
  | zero => rw [shore_top, hy.1.apply, hz]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [shore_bot, hz]
    | succ j => rw [shore_ss]; rfl

lemma Free.tt (hB : Free n B) (h : a x ≠ 0) :
    SW.TT (u x) (p σ x n) time (shore B) := by
  refine ⟨slice_shore hB.symm, ?_, ?_⟩
  · rw [ray h, shore_vec, Matrix.mulVec_smul, hB.normal, smul_zero, ktx_zero_zero]
  · rw [u, diag_shore, hB.trace, mul_zero]

lemma tt_free (h : a x ≠ 0) (hy : SW.TT (u x) (p σ x n) time y) : Free n (block y) := by
  refine ⟨Matrix.ext fun _ _ => hy.1.1.apply .., ?_, ?_⟩
  · have e := hy.2.1
    rw [← shore_block hy.1, ray h, shore_vec, Matrix.mulVec_smul] at e
    have e' := congrArg ksp e
    rw [ksp_ktx, ksp_zero] at e'
    exact (smul_eq_zero.mp e').resolve_left (div_ne_zero (neg_ne_zero.mpr σ.val_ne_zero) h)
  · have e := hy.2.2
    rw [← shore_block hy.1, u, diag_shore] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (inv_ne_zero h))

lemma Free.smul (hB : Free n B) (r : K) : Free n (r • B) :=
  ⟨hB.symm.smul r, by rw [Matrix.smul_mulVec, hB.normal, smul_zero],
    by rw [Matrix.trace_smul, hB.trace, smul_zero]⟩

section

variable [SW.Theory]

lemma Free.test (hB : Free n B) :
    SW.test (p σ x n) time (shore B) = shore B := by
  have z : shore B *ᵥ p σ x n = 0 := by
    rw [p, shore_vec, Matrix.mulVec_smul, hB.normal, smul_zero, ktx_zero_zero]
  have t := SW.Theory.test_decomp (p σ x n) time (shore B) (slice_shore hB.symm).1
  rw [z, SW.sq, z, dotProduct_zero, mul_zero, zero_smul, sub_self, (SW.lin_sym _).map_zero,
    add_zero] at t
  exact t

lemma Free.virtualTop (hB : Free n B) :
    SW.virtualTop (g x) (p σ x n) time (shore B) = a x ^ 4 • shore B := by
  simp only [SW.virtualTop, hB.test, g, raise_shore, diag_shore, hB.trace,
    mul_zero, zero_smul, sub_zero]
  rw [(SW.lin_cut _ _).map_smul, SW.Theory.cut_slice _ (slice_shore hB.symm), ← pow_mul]

end

/-- Projection onto the two polarizations, at fixed radius (wall, a = 1).
Convenient polynomial formula via the residue of the inverse symbol. -/
def project (n : KS2) (f : KMat 4 4) : KMat 3 3 :=
  block (SW.virtualTop (g wallAngle) (p .plus wallAngle n) time f)

lemma linear_project (n) : IsLinearMap K (project n) where
  map_add _ _ := by rw [project, (SW.lin_virtualTop ..).map_add]; rfl
  map_smul _ _ := by rw [project, (SW.lin_virtualTop ..).map_smul]; rfl

lemma a_wall : a wallAngle = 1 := by simp [a, wallAngle]

lemma pair_left {i} (r : K) (y z : KMat i i) : pair (r • y) z = r * pair y z := by
  simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma pair_right {i} (r : K) (y z : KMat i i) : pair y (r • z) = r * pair y z := by
  simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm r]

section
variable [SW.Theory]

lemma free_project (n f) : Free n (project n f) := by
  have h : a wallAngle ≠ 0 := a_wall ▸ one_ne_zero
  apply tt_free (σ := .plus) h
  apply (SW.Theory.symbol_eq_zero (setup h) (null h) (SW.Theory.slice_cut (gauge ..) _)).mp
  change EE.symbol _ _ _ (SW.virtualTop (g wallAngle) _ _ f) = _
  rw [SW.Theory.symbol_virtualTop (setup h), null h, zero_smul]

lemma Free.project_shore (hB : Free n B) : project n (shore B) = B := by
  rw [project, hB.virtualTop, a_wall, one_pow, one_smul, block_shore]

lemma Free.pair_project (hB : Free n B) (f) : pair B (project n f) = pair (shore B) f := by
  have h : a wallAngle ≠ 0 := a_wall ▸ one_ne_zero
  have e := SW.Theory.virtual_pair (setup (σ := .plus) (n := n) h) 1 (shore B) f
  rw [SW.virtual, SW.virtual, one_smul, one_smul, hB.virtualTop, a_wall, one_pow,
    one_smul] at e
  exact (pair_shore ..).symm.trans e.symm

end

/-! ## Ray divergence and parallelism -/

-- In compact units, i.e. Z times connection coefficients of physical metric.

private abbrev Γ (x : K) (n : KS2) := EE.christ (u x) (dg x n)

private lemma gamma (i j k) : Γ x n i j k =
    (1/2) * (ktx (-1) (fun _ : Fin 3 => (a x)⁻¹^2) i *
      (dg x n j k i + dg x n k j i - dg x n i j k)) := by
  simp [Γ, EE.christ, u, diag, Matrix.diagonal_apply, EE.half]

private lemma gamma_t (i) : Γ x n 0 i i = 0 := by
  rw [gamma]
  cases i using Fin.cases <;> simp [dg, diag]

private lemma gamma_st (i j : Fin 3) : Γ x n i.succ 0 j.succ = 0 := by
  simp [gamma, dg, diag, Ne.symm (Fin.succ_ne_zero _)]

private lemma gamma_tt (h : Live x) (i : Fin 3) :
    Γ x n i.succ 0 0 = S x / a x * n.val i := by
  simp only [gamma, dg, ktx_succ, Fin.cons_succ, Fin.cons_zero, Matrix.zero_apply, diag,
    Matrix.diagonal_apply_eq, ktx_zero]
  tensor_ring [mul_inv_cancel₀ h.aa]

private lemma ds (i j k : Fin 3) :
    dg x n i.succ j.succ k.succ =
      2 * S x * a x^2 * n.val i * (if j=k then 1 else 0) := by
  simp [dg, diag, Matrix.diagonal_apply]

private lemma gs (h : Live x) (i j k : Fin 3) :
    Γ x n i.succ j.succ k.succ =
      S x * (n.val j * (if k=i then 1 else 0) + n.val k * (if j=i then 1 else 0) -
        n.val i * (if j=k then 1 else 0)) := by
  simp only [gamma, ktx_succ, ds]
  tensor_ring [mul_inv_cancel₀ h.aa]

private lemma unit (n : KS2) : ∑ i : Fin 3, n.val i * n.val i = 1 := n.property

private lemma conn (h : Live x) (i j : Fin 3) :
    (∑ k, (u x *ᵥ p σ x n) k * Γ x n i.succ k j.succ) =
      -σ.val * S x / a x * (if j=i then 1 else 0) := by
  rw [Fin.sum_univ_succ, gamma_st, mul_zero, zero_add]
  simp only [gs h, ray h.aa, ktx_succ, Pi.smul_apply]
  tensor_ring [unit n]

private lemma nabla_diag (i) :
    EE.nablaCov (Γ x n) (p σ x n) (dp σ x n) i i =
      dp σ x n i i - ∑ j : Fin 3, Γ x n j.succ i i * (-σ.val * a x * n.val j) := by
  rw [EE.nablaCov, Fin.sum_univ_succ, gamma_t, zero_mul, zero_add]
  simp only [p, ktx_succ, Pi.smul_apply, smul_eq_mul]

private lemma div (h : Live x) :
    (∑ i, ∑ j, u x i j * EE.nablaCov (Γ x n) (p σ x n) (dp σ x n) i j)
        = -2 * σ.val / S x := by
  simp only [u, diag, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp only [nabla_diag]
  simp only [gamma_tt h, gs h, dp, Fin.cons_zero, Fin.cons_succ, ktx_succ,
    Pi.zero_apply, ktx_zero, ite_true]
  calc
    _ = -σ.val * Z x * (2/S x - S x / a x) - σ.val * S x * (1+1/a x) := by
      tensor_ring [unit n, mul_inv_cancel₀ h.aa]
    _ = _ := by
      field_simp [h.sn, h.aa]
      unfold a
      linear_combination -2 * σ.val * K.sin_sq_add_cos_sq x

/-- Physical stereographic factor on the matrix amplitude. -/
def oboe (x : K) := a x^2 / b x

/-- Connection and expansion coefficient. Also Z times the log derivative of `oboe`. -/
def reed (x : K) := 2 * S x / a x - 1 / S x

/-- If the ray derivative on physical amplitude is
`-σ ∂x (oboe x • B)`, this is the compact units version. -/
def Radial (σ : Dir) (x : K) (n : KS2) (y : KMat 4 4) (dy : Fin 4 → KMat 4 4)
    (B' : KMat 3 3) : Prop :=
  (∑ i, (u x *ᵥ p σ x n) i • dy i) =
    -σ.val • ((Z x * a x^2) • shore B' + reed x • y)

variable {dy : Fin 4 → KMat 4 4} {B' : KMat 3 3}

private lemma nabla_spatial (B : KMat 3 3) (i) (j k : Fin 3) :
    EE.nabla (Γ x n) (shore B) dy i j.succ k.succ =
      dy i j.succ k.succ - ∑ m : Fin 3,
        (Γ x n m.succ i j.succ * B m k + Γ x n m.succ i k.succ * B j m) := by
  rw [EE.nabla, Matrix.of_apply, Fin.sum_univ_succ]
  simp only [shore_ss, shore_top, shore_bot, mul_zero, zero_add]

private lemma block_transport (h : Live x) (hy : SW.Slice time y)
    (hr : Radial σ x n y dy B') :
    block (SW.transport (u x) (dg x n) (p σ x n) (dp σ x n) y dy) =
      (-2 * σ.val * Z x * a x^2) • B' := by
  rw [← shore_block hy] at hr ⊢
  simp only [SW.transport, div h]
  ext i j
  have rr := Matrix.ext_iff.mpr hr i.succ j.succ
  simp only [block, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    nabla_spatial, shore_ss, smul_eq_mul, reed] at rr ⊢
  tensor_ring [conn (σ := σ) (n := n) h, rr]

/-- TT transport. Pair with any free polarization C.
`dy` is in physical derivative units (scaled by `F Z³`); `y` scaled by `F Z²`. -/
lemma mid_pair [SW.Theory] (h : Live x)
    (hy : SW.TT (u x) (p σ x n) time y)
    (hd : ∀ i, (dy i).IsSymm)
    (hs : SW.stays (u x) (dg x n) (p σ x n) (dp σ x n) y dy)
    (hr : Radial σ x n y dy B') {C : KMat 3 3} (hC : Free n C) :
    pair (shore C)
      ((S x * a x^3) • SW.mid (g x) (u x) (dg x n) (p σ x n) (dp σ x n) y dy) =
    pair C ((2 * σ.val * b x * a x) • B') := by
  have raise : EE.raise (u x) (shore C) = _ := raise_shore _ _ _
  rw [pair_right, SW.Theory.mid_transport (setup h.aa) (null h.aa) (symm_dg _ _)
    (hC.tt h.aa) hy hd hs,
    raise, pair_left, pair_shore, block_transport h hy.slice hr,
    pair_right, pair_right, b]
  tensor_ring [mul_inv_cancel₀ h.aa]

/-! ## Spatial inversion -/

open Wave.Lab (mirDisk)

def rev (y : KMat 4 4) : KMat 4 4 := mirDisk * y * mirDisk
def revV (v : KV 4) : KV 4 := mirDisk *ᵥ v

lemma lin_rev : IsLinearMap K rev where
  map_add _ _ := by unfold rev; rw [mul_add, add_mul]
  map_smul _ _ := by unfold rev; rw [mul_smul_comm, smul_mul_assoc]

def sign : KV 4 := Fin.cons 1 (-1)

lemma rev_apply (y i j) : rev y i j = sign i * y i j * sign j := by
  rw [rev, mirDisk, Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl

lemma revV_apply (v i) : revV v i = sign i * v i := by
  rw [revV, mirDisk, Matrix.mulVec_diagonal]; rfl

lemma signs (i) : sign i * sign i = 1 := by
  cases i using Fin.cases <;> simp [sign]

lemma rev_g (x) : rev (g x) = g x := by
  ext i j
  rw [rev_apply, g, diag, Matrix.diagonal_apply]
  split
  · subst j; tensor_ring [signs]
  · simp

lemma rev_shore (B) : rev (shore B) = shore B := by
  ext i j
  rw [rev_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [sign]

lemma block_rev (y) : block (rev y) = block y := by
  ext i j
  simp [block, rev_apply, sign]

lemma revV_ktx (t r) : revV (ktx t r) = ktx t (-r) := by
  ext i
  cases i using Fin.cases <;> simp [revV_apply, sign]

lemma rev_time : revV time = time := by rw [time, revV_ktx, neg_zero]

lemma p_neg (σ x n) : p σ x (-n) = revV (p σ x n) := by
  rw [p, p, revV_ktx, ← smul_neg]; rfl

lemma rev_vecMulVec (v w) :
    Matrix.vecMulVec (revV v) (revV w) = rev (Matrix.vecMulVec v w) := by
  ext i j
  simp only [rev_apply, Matrix.vecMulVec_apply, revV_apply]
  karith

lemma rev_one : rev 1 = 1 := by
  ext i j
  by_cases e : i = j <;> simp [rev_apply, Matrix.one_apply, e, signs]

lemma rev_square : mirDisk * mirDisk = 1 := by simpa [rev] using rev_one

lemma rev_mul (M N) : rev M * rev N = rev (M * N) := by
  unfold rev
  rw [mul_assoc, ← mul_assoc mirDisk _ mirDisk, ← mul_assoc mirDisk mirDisk, rev_square]
  simp only [one_mul, mul_assoc]

lemma rev_pair (M N) : pair (rev M) (rev N) = pair M N := by
  simp only [EE.pair, rev_apply]
  tensor_ring [signs]

lemma rev_transpose (M) : (rev M)ᵀ = rev Mᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, rev_apply]
  karith

lemma rev_vec (M v) : rev M *ᵥ revV v = revV (M *ᵥ v) := by
  rw [rev, revV, Matrix.mulVec_mulVec, mul_assoc, rev_square, mul_one, revV,
    Matrix.mulVec_mulVec]

lemma rev_proj (p v) : SW.proj (revV p) (revV v) = rev (SW.proj p v) := by
  rw [SW.proj, rev_vecMulVec, SW.proj, lin_rev.map_sub, rev_one]

lemma rev_symm (M) : SW.symm (rev M) = rev (SW.symm M) := by
  rw [SW.symm, rev_transpose, ← lin_rev.map_add, ← lin_rev.map_smul]; rfl

lemma rev_test (p v M) : SW.test (revV p) (revV v) (rev M) = rev (SW.test p v M) := by
  rw [SW.test, rev_proj, rev_symm, rev_transpose, rev_mul, rev_mul]; rfl

lemma rev_cut (p v M) : SW.cut (revV p) (revV v) (rev M) = rev (SW.cut p v M) := by
  rw [SW.cut, rev_proj, rev_symm, rev_transpose, rev_mul, rev_mul]; rfl

lemma rev_virtualTop (G p v M) :
    SW.virtualTop (rev G) (revV p) (revV v) (rev M) = rev (SW.virtualTop G p v M) := by
  simp only [SW.virtualTop, EE.raise, rev_test, rev_pair, rev_mul, ← lin_rev.map_smul,
    ← lin_rev.map_sub, rev_cut]

lemma rev_sq (M p) : SW.sq (rev M) (revV p) = SW.sq M p := by
  rw [SW.sq, rev_vec, SW.sq]
  simp only [dotProduct, revV_apply]
  tensor_ring [signs]

lemma rev_partner (M p v) :
    SW.partner (rev M) (revV p) (revV v) = revV (SW.partner M p v) := by
  rw [SW.partner, rev_vec, rev_sq, SW.partner]
  simp only [revV, Matrix.mulVec_sub, Matrix.mulVec_smul]

lemma rev_sym (v w) : EE.sym (revV v) (revV w) = rev (EE.sym v w) := by
  ext i j
  simp only [rev_apply, EE.sym, Matrix.of_apply, revV_apply]
  karith

lemma rev_screen (M p v) :
    SW.screen (rev M) (revV p) (revV v) = rev (SW.screen M p v) := by
  rw [SW.screen, rev_partner, rev_sym, ← lin_rev.map_sub]; rfl

lemma rev_complement (G p v M) :
    SW.complement (rev G) (revV p) (revV v) (rev M) = rev (SW.complement G p v M) := by
  simp only [SW.complement, rev_screen, rev_partner, rev_test, rev_pair, rev_vecMulVec,
    rev_sq, rev_vec, rev_sym, ← lin_rev.map_smul, ← lin_rev.map_sub, ← lin_rev.map_add,
    rev_cut]

lemma project_rev (n y) : project (-n) (rev y) = project n y := by
  rw [project, p_neg, ← rev_g, ← rev_time, rev_virtualTop, block_rev]; rfl

end

/-! ## Pricing the symbolic algebra -/

open ZoomCalc Ext
open Echo.Rays (Dir)
open scoped Matrix

/-- Priced approximation between price-zero quantities. -/
structure PA {A : Type} [Prices A] [Sub A] (e : ℝ) (a b : A) : Prop where
  left : Price 0 a
  right : Price 0 b
  diff : Price e (a - b)

namespace PA

variable {e : ℝ}

section
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {a b c d : A}

lemma mkRight (he : 0 ≤ e) (h : Price 0 b) (g : Price e (a-b)) : PA e a b :=
  ⟨by simpa using (g.mono he).add h, h, g⟩

lemma refl (h : Price 0 a) : PA e a a := ⟨h, h, by simp⟩

lemma symm (h : PA e a b) : PA e b a := ⟨h.right, h.left, h.diff.sub_symm⟩

lemma trans (h : PA e a b) (g : PA e b c) : PA e a c :=
  ⟨h.left, g.right, h.diff.sub_trans g.diff⟩

lemma tiny (he : 0 ≤ e) (h : Price e a) : PA e a 0 := mkRight he .zero (by simpa)

omit [PriceGroup A] in
lemma small (h : PA e a 0) : Price e a := by simpa using h.diff

lemma zero : PA e (0 : A) 0 := .refl .zero

lemma add (h : PA e a b) (g : PA e c d) : PA e (a+c) (b+d) :=
  ⟨h.left.add g.left, h.right.add g.right, by rw [add_sub_add_comm]; exact h.diff.add g.diff⟩

lemma neg (h : PA e a b) : PA e (-a) (-b) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.symm.diff⟩

lemma sub (h : PA e a b) (g : PA e c d) : PA e (a-c) (b-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

lemma smul [Zoom] [Module K A] [PriceSMul K A] {x y : K} (h : PA e x y) (g : PA e a b) :
    PA e (x • a) (y • b) where
  left := (h.left.smul g.left).mono (zero_add _).ge
  right := (h.right.smul g.right).mono (zero_add _).ge
  diff := (show Price e (x • a - x • b) by
    rw [← smul_sub]; exact (h.left.smul g.diff).mono (zero_add _).ge).sub_trans (by
      rw [← sub_smul]; exact (h.diff.smul g.right).mono (add_zero _).ge)

end

variable [Zoom]

lemma one : PA e (1 : K) 1 := .refl .one

lemma half : PA e (EE.half : K) EE.half := .refl <| by
  have hh : (EE.half : K) = (2 : K)⁻¹ := by simp [EE.half]
  rw [hh]
  exact Price.one.of_le (by norm_num) (by norm_num)

lemma mul {x y z w : K} (h : PA e x y) (g : PA e z w) : PA e (x*z) (y*w) := h.smul g

variable {m n : ℕ} {X Y : KMat m n} {v w : KV m}

lemma entry (h : PA e X Y) (i j) : PA e (X i j) (Y i j) :=
  ⟨h.left i j, h.right i j, h.diff i j⟩

lemma mat (h : ∀ i j, PA e (X i j) (Y i j)) : PA e X Y :=
  ⟨fun i j => (h i j).left, fun i j => (h i j).right, fun i j => (h i j).diff⟩

lemma eval (h : PA e v w) (i) : PA e (v i) (w i) :=
  ⟨h.left i, h.right i, h.diff i⟩

lemma vec (h : ∀ i, PA e (v i) (w i)) : PA e v w :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).diff⟩

omit [Zoom] in
lemma mono {e e' : ℝ} {A : Type} [Prices A] [Sub A] {a b : A} (h : PA e a b) (he : e' ≤ e) :
    PA e' a b :=
  ⟨h.left, h.right, h.diff.mono he⟩

def guard (e : ℝ) : EE.Rel K K where
  r _ := PA e
  mono h _ := h
  add := add
  mul := mul
  neg := neg
  zero := zero
  one := one
  half := half

lemma transpo (h : PA e X Y) : PA e Xᵀ Yᵀ := mat fun i j => h.entry j i

lemma eye : PA e (1 : KMat m m) 1 := mat fun i j => by
  rw [Matrix.one_apply]; split; exact one; exact zero

lemma outer {v' w' : KV n} (h : PA e v w) (g : PA e v' w') :
    PA e (Matrix.vecMulVec v v') (Matrix.vecMulVec w w') :=
  mat fun i j => (h.eval i).mul (g.eval j)

lemma vecmul {X Y : KMat n m} (h : PA e X Y) (g : PA e v w) :
    PA e (X *ᵥ v) (Y *ᵥ w) :=
  vec ((guard e).mulVec (p := 0) (q := 0) h.entry g.eval)

lemma dot {v' w' : KV m} (h : PA e v w) (g : PA e v' w') :
    PA e (v ⬝ᵥ v') (w ⬝ᵥ w') :=
  (guard e).dotProduct (p := 0) (q := 0) h.eval g.eval

variable {A A' B B' C C' : KMat 4 4} {p p' v v' : KV 4}

lemma mm (h : PA e A A') (g : PA e B B') :
    PA e (A*B) (A'*B') :=
  mat ((guard e).mul_mat (p := 0) (q := 0) h.entry g.entry)

lemma pair (h : PA e A A') (g : PA e B B') :
    PA e (EE.pair A B) (EE.pair A' B') :=
  (guard e).pair (p := 0) (q := 0) h.entry g.entry

lemma sym (h : PA e p p') (g : PA e v v') :
    PA e (EE.sym p v) (EE.sym p' v') :=
  mat ((guard e).sym (p := 0) (q := 0) h.eval g.eval)

lemma square (h : PA e A A') (g : PA e p p') :
    PA e (SW.sq A p) (SW.sq A' p') :=
  g.dot (h.vecmul g)

lemma proj (hp : PA e p p') (hv : PA e v v') :
    PA e (SW.proj p v) (SW.proj p' v') :=
  eye.sub (hv.outer hp)

lemma symmetrize (h : PA e A A') : PA e (SW.symm A) (SW.symm A') :=
  half.smul (h.add h.transpo)

lemma test (hp : PA e p p') (hv : PA e v v') (h : PA e A A') :
    PA e (SW.test p v A) (SW.test p' v' A') :=
  let P := hp.proj hv
  (P.mm h.symmetrize).mm P.transpo

lemma cut (hp : PA e p p') (hv : PA e v v') (h : PA e A A') :
    PA e (SW.cut p v A) (SW.cut p' v' A') :=
  let P := hp.proj hv
  (P.transpo.mm h.symmetrize).mm P

lemma symbol (hg : PA e A A') (hu : PA e B B') (hp : PA e p p') (h : PA e C C') :
    PA e (EE.symbol A B p C) (EE.symbol A' B' p' C') :=
  mat ((guard e).symbol (p := 0) (q := 0) (r := 0) hg.entry hu.entry hp.eval h.entry)

lemma virtualTop (hg : PA e A A') (hp : PA e p p') (hv : PA e v v') (h : PA e B B') :
    PA e (SW.virtualTop A p v B) (SW.virtualTop A' p' v' B') :=
  let Z := hp.test hv h
  hp.cut hv (((hg.mm Z).mm hg).sub ((half.mul (hg.pair Z)).smul hg))

lemma partner (hg : PA e A A') (hp : PA e p p') (hv : PA e v v') :
    PA e (SW.partner A p v) (SW.partner A' p' v') :=
  (hg.vecmul hv).sub ((half.mul (hg.square hv)).smul hp)

lemma screen (hg : PA e A A') (hp : PA e p p') (hv : PA e v v') :
    PA e (SW.screen A p v) (SW.screen A' p' v') :=
  hg.sub (hp.sym (hg.partner hp hv))

lemma complement (hg : PA e A A') (hp : PA e p p') (hv : PA e v v') (h : PA e B B') :
    PA e (SW.complement A p v B) (SW.complement A' p' v' B') :=
  let r := hg.partner hp hv
  let s := hg.screen hp hv
  let z := hp.test hv h
  hp.cut hv ((((half.mul (s.pair z)).smul (r.outer r)).sub
    (r.sym (s.vecmul (z.vecmul r)))).add
    ((half.mul (z.square r)).smul s))

end PA

variable [Zoom]

lemma price_time : Price 0 time := Price.one.ktx Price.zero

lemma price_block {e : ℝ} {y} (h : Price e y) : Price e (block y) :=
  fun _ _ => h _ _

lemma price_shore {e : ℝ} {B} (h : Price e B) : Price e (shore B) := by
  intro i j
  cases i using Fin.cases with
  | zero => exact Price.zero
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [shore_bot]; exact Price.zero
    | succ j => rw [shore_ss]; exact h i j

lemma price_diag {e : ℝ} {c d} (h : Price e c) (g : Price e d) : Price e (diag c d) := by
  intro i j
  rw [diag, Matrix.diagonal_apply]
  split
  · exact h.ktx (fun _ => g) i
  · exact Price.zero

lemma price_a (x) : Price 0 (a x) := Price.one.add (Price.cos _)

lemma price_g (x) : Price 0 (g x) :=
  price_diag Price.one.neg ((price_a x).pow 2 |>.mono (by simp))

lemma price_u {x} (ha : ExactPrice 0 (a x)) : Price 0 (u x) :=
  price_diag Price.one.neg (ha.inv.price.pow 2 |>.mono (by simp))

lemma price_p (σ x n) : Price 0 (p σ x n) := by
  have pn : Price 0 n.val := KSph.price_zero n
  exact Price.one.ktx (((σ.price_val.neg.mul (price_a x)).smul pn).mono (by simp))

lemma price_project (n) {y} (hy : Price 0 y) : Price 0 (project n y) :=
  price_block (PA.virtualTop (e := 0) (.refl (price_g _)) (.refl (price_p _ _ _))
    (.refl price_time) (.refl hy)).left

/-! ## Approximate decomposition -/

section

variable {e : ℝ}

private lemma pair_symm (X Y : KMat 4 4) : EE.pair X Y = EE.pair Y X := by
  unfold EE.pair; tensor_ring

private lemma via_pair {f : KMat 4 4} (hf : f.IsSymm)
    (hp : ∀ y : KMat 4 4, y.IsSymm → Price 0 y → Price e (EE.pair y f)) :
    Price e f := by
  intro i j
  let X : KMat 4 4 := Matrix.single i j 1
  have pX : Price 0 X := by
    intro k l
    change Price 0 (Matrix.single i j (1 : K) k l)
    rw [Matrix.single_apply]
    split
    · exact .one
    · exact .zero
  have eq : EE.pair (SW.symm X) f = f i j := by
    rw [SW.symm, pair_left, (show (EE.half : K) = 2⁻¹ by simp [EE.half])]
    have dx (k l) : X k l = (if i=k then 1 else 0) * (if j=l then 1 else 0) := by
      by_cases h : i=k <;> simp [X, Matrix.single_apply, h]
    simp only [EE.pair, Matrix.add_apply, Matrix.transpose_apply, dx]
    tensor_ring [hf.apply]
  rw [← eq]
  refine hp _ ?_ (PA.refl (e := e) pX).symmetrize.left
  unfold Matrix.IsSymm SW.symm
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

private lemma price_sym_zero {v w : KV 4} (hv : Price 0 v) (hw : Price e w) :
    Price e (EE.sym v w) :=
  fun i j => (((hv i).mul (hw j)).mono (zero_add _).ge).add
    (((hw i).mul (hv j)).mono (add_zero _).ge)

lemma price_pair {r : ℝ} {X Y : KMat 4 4} (h : Price e X) (g : Price r Y) :
    Price (e+r) (EE.pair X Y) :=
  Price.sum fun i _ => Price.sum fun j _ => (h i j).mul (g i j)

variable [SW.Theory] {f : KMat 4 4}

private lemma ward_test (hf : f.IsSymm) {p v : KV 4} (hp : Price 0 p) (hv : Price 0 v)
    (hw : Price e (f *ᵥ p)) :
    Price e (f - SW.test p v f) := by
  have z : Price (0+e) (SW.sq f p) := by
    rw [SW.sq, dotProduct]; exact Price.sum fun i _ => (hp i).mul (hw i)
  conv => rhs; lhs; rw [← SW.Theory.test_decomp p v f hf]
  rw [add_sub_cancel_left]
  exact price_sym_zero hv (hw.sub ((((PA.half (e := 0)).left.mul z).smul hv).mono (by simp)))

/-- Correct a non-TT residual by the complementary inverse. The inputs are
a small defect of transversality and smallness when tested against TT. -/
lemma correct {σ : Dir} {x} {n} (ha : ExactPrice 0 (a x)) (hf : f.IsSymm)
    (hw : Price e (f *ᵥ p σ x n))
    (ht : ∀ C, Free n C → Price 0 C → Price e (EE.pair (shore C) f)) :
    Price e (f - EE.symbol (g x) (u x) (p σ x n)
      (SW.complement (g x) (p σ x n) time f)) := by
  have hx := ha.ne_zero
  have hs := setup (σ := σ) (n := n) hx
  have pp := price_p σ x n
  have hc := (SW.Theory.slice_complement hs.gauge (g x) f).1
  refine via_pair (hf.sub (SW.Theory.symbol_slice hs.g_symm hs.inv _ hc).1) ?_
  intro y hy py
  rw [(SW.lin_pair y).map_sub,
    ← SW.Theory.symbol_pair hs.g_symm hs.inv _ hy hc,
    ← SW.Theory.complement_pair hs (null hx)]
  refine Price.sub_trans (b := EE.pair (SW.cut (p σ x n) time y) f) ?_ ?_
  · rw [SW.Theory.pair_cut, ← (SW.lin_pair y).map_sub]
    exact (price_pair py (ward_test hf pp price_time hw)).mono (zero_add _).ge
  · rw [pair_symm _ f, pair_symm (SW.complement _ _ _ _) f, ← (SW.lin_pair f).map_sub,
      pair_symm f]
    have tt := SW.Theory.tt_sub_complement hs (null hx) hy
    rw [← shore_block tt.slice]
    apply ht _ (tt_free hx tt)
    apply price_block
    have pg := PA.refl (e := 0) (price_g x)
    exact ((PA.cut (.refl pp) (.refl price_time) (.refl py)).sub
      (pg.complement (.refl pp) (.refl price_time)
        (pg.symbol (.refl (price_u ha)) (.refl pp) (.refl py)))).left

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
