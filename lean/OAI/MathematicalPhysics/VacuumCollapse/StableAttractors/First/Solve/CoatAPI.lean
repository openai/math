module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.SolveCoat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Coat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.RowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Normalized -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Tiles -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalSmoothFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Selection of high-frequency prescriptions

Given the propagation hypothesis (`Damps`) construct the high positive-commutator
prescription at a finite set of orders. The result `coat` is at the bottom.

* Characteristic compression (`kernel_pos`): on a characteristic kernel
  vector only need strict increase of a scalar along the null Hamilton field.
* On a compact phase belt, construct such escapes with prescribed homogeneity
  and prescribed zero at launch (`escape`); uses reciprocal signed integrals
  along ray flow.
* Choose in families (`pattern`), separating off an odd sign observable.
  Then add a matrix lift to achieve full positivity (`fit`).

All constructions are for homogeneous symbols; cutoff and quantization elsewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

-- begin internal

namespace CoatProof
open Extensions

open scoped Matrix.Norms.Elementwise
open Normalized
open _root_.Filter Topology

/-! ## Characteristic compression -/

open StaffForm

abbrev Vec := StaffForm.Vec

section
open Matrix

def embed (u : Mat 4) : Vec := fun i => u i.1 i.2
def re (v : Vec) : Mat 4 := fun i j => (v (i, j)).re
def im (v : Vec) : Mat 4 := fun i j => (v (i, j)).im

lemma sp (v : Vec) : v = embed (re v) + Complex.I • embed (im v) := by
  ext
  all_goals simp [embed, re, im, mul_comm Complex.I]

lemma inj {a b : Mat 4} (h : embed a + Complex.I • embed b = 0) :
    a = 0 ∧ b = 0 := by
  constructor <;> ext i j
  · simpa [embed] using congrArg Complex.re (congrFun h (i, j))
  · simpa [embed] using congrArg Complex.im (congrFun h (i, j))

lemma dot_split (a b c d : Mat 4) :
    (star (embed a + Complex.I • embed b) ⬝ᵥ
      (embed c + Complex.I • embed d)).re = Tay.dot a c + Tay.dot b d := by
  simp [dotProduct, Fintype.sum_prod_type, Tay.dot, embed, ← Finset.sum_add_distrib]

variable {g : Mat 4} {ξ : X 4}

lemma pole_emb (hc : Root.Char g ξ) (u : Mat 4) :
    pole g ξ *ᵥ embed u = embed (Root.res g ξ u) :=
  funext (pole_mulVec_real _ hc.temp hc.ne u)

lemma pr_emb (hc : Root.Char g ξ) (u : Mat 4) :
    principal g ξ *ᵥ embed u = embed (Tay.lsym g ξ u) :=
  funext (principal_mulVec_real _ hc.temp u)

-- Complex quadratic positivity from the real DeWitt form.

lemma pole_pos (hc : Root.Char g ξ) (w : Vec) (hv : pole g ξ *ᵥ w ≠ 0) :
    0 < (star (pole g ξ *ᵥ w) ⬝ᵥ w).re := by
  rw [sp w, mulVec_add, mulVec_smul, pole_emb hc, pole_emb hc] at hv ⊢
  rw [dot_split]
  have a (u : Mat 4) : Tay.dot 0 u = 0 := by simp [Tay.dot]
  rcases hc.res_pos (re w) with h | h <;> rcases hc.res_pos (im w) with e | e
  · exact add_pos h e
  · rwa [e, a, add_zero]
  · rwa [h, a, zero_add]
  · have : embed 0 = 0 := by ext; simp [embed]
    rw [h, e, this, smul_zero, zero_add] at hv
    exact (hv rfl).elim

end

open Root (dq dq_eq dqk)

section
open Matrix

variable {g : Mat 4} {ξ : X 4} {v : Vec}

lemma kernel_char (hg : Temporal g) (hn : ξ ≠ 0) (hv : v ≠ 0)
    (hk : principal g ξ *ᵥ v = 0) : Root.Char g ξ := by
  refine ⟨hg, hn, ?_⟩
  have e := congrArg (fun A => A *ᵥ v) (principal_pole _ hg hn).2
  rw [← mulVec_mulVec, hk, mulVec_zero, smul_mulVec, one_mulVec] at e
  exact (smul_eq_zero.mp e.symm).resolve_right hv

-- Differentiate pole identities to represent v = pole w and
-- identify the compressed derivative. c = Re(v* w).

lemma kernel_deriv (hc : Root.Char g ξ) (hv : v ≠ 0)
    (hk : principal g ξ *ᵥ v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : Mat 4, h.Symm → ∀ η,
      qeval v (dpiField g ξ (h, η)) = c * dq g ξ (h, η) := by
  have gm := hc.temp.lorentz.isMetric
  let e := axis (X 4) 0
  have ne : dq g ξ (0, e) ≠ 0 := by
    rw [dqk gm, Mat.bil_axis_left]
    exact mul_ne_zero (by norm_num) hc.height_ne
  let w := (dq g ξ (0, e))⁻¹ • (dpiField g ξ (0, e) *ᵥ v)
  have pw : pole g ξ *ᵥ w = v := by
    have h := congrArg (fun A => A *ᵥ v) (principal_pole_variation _ e hc.temp hc.ne
      (show (0 : Mat 4).Symm from fun _ _ => rfl)).2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hk, mulVec_zero, add_zero,
      smul_mulVec, one_mulVec] at h
    unfold w dpiField dq
    rw [mulVec_smul, h, inv_smul_smul₀ ne]
  have pos := pole_pos hc w (by rwa [pw])
  rw [pw] at pos
  refine ⟨_, pos, fun h hh η => ?_⟩
  have m := congrArg (fun A => star v ⬝ᵥ (A *ᵥ w))
    (principal_pole_variation _ η hc.temp hc.ne hh).1
  rw [add_mulVec, ← mulVec_mulVec, pw, ← mulVec_mulVec, dotProduct_add,
    dot_move (principal g ξ), principal_star _ hc.temp, hk, star_zero, zero_dotProduct, add_zero,
    smul_mulVec, one_mulVec, dotProduct_smul] at m
  change (star v ⬝ᵥ (_ *ᵥ v)).re = _
  unfold dpiField
  rw [m, Complex.real_smul, Complex.re_ofReal_mul, mul_comm]

open Tay

lemma low_emb (p : Slot → Mat 4) (u : Mat 4) :
    rowOne p ξ *ᵥ embed u = embed (∑ s, vel ξ u s • p s) := by
  rw [sum_slot, sum_dr, rowOne, sum_mulVec]
  funext i
  simp only [embed, row, vel, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
    smul_of, of_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, zero_smul,
    Finset.sum_const_zero, smul_eq_mul, zero_add, Pi.zero_apply, add_zero, Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_right_comm ..

-- Gauge correction invisible on kernel.

lemma pair_low (hc : Root.Char g ξ) (hk : principal g ξ *ᵥ v = 0)
    (B G : Jt ℝ) :
    qeval v (rowOne (l B G) ξ) = qeval v (rowOne (d G) ξ) := by
  have nil {u : Mat 4} (h : lsym g ξ u = 0) :
      rowOne (l B G) ξ *ᵥ embed u = rowOne (d G) ξ *ᵥ embed u := by
    rw [low_emb, low_emb]
    exact congrArg embed (hc.lin_vel h B G)
  rw [sp v, mulVec_add, mulVec_smul, pr_emb hc, pr_emb hc] at hk
  have eq : rowOne (l B G) ξ *ᵥ v = rowOne (d G) ξ *ᵥ v := by
    rw [sp v, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
      nil (inj hk).1, nil (inj hk).2]
  exact congrArg (fun u => (star v ⬝ᵥ u).re) eq

end

def dg (g : Met) (x : X 4) (i : Fin 4) := len x • pd i g x

section
variable {g : Met} {x : X 4} (hx : x ≠ 0) (ht : Temporal (g x)) (hg : CAt 2 g x)
include ht hg

lemma catP (ξ : X 4) : CAt 2 (piField g) (x, ξ) :=
  ((principal_smooth ξ ht).lower le_top).comp (f := fun z : Loc => (g z.1, z.2)) (x, ξ)
    ((hg.comp (f := Prod.fst) (x, ξ) contDiffAt_fst).prodMk contDiffAt_snd)

lemma nxP (ξ : X 4) (i) :
    nx i (piField g) (x, ξ) = dpiField (g x) ξ (dg g x i, n x i • ξ) := by
  rw [nx_eq]
  refine (piField_fderiv (z := (x, ξ)) ht (hg.diff (by decide)) _).trans ?_
  simp [dx, dg, pd]

lemma nxP' (ξ : X 4) (i) :
    dpiField (g x) ξ (dg g x i, 0) =
      nx i (piField g) (x, ξ) - (n x i * 2) • piField g (x, ξ) := by
  have h := (principal_smooth ξ ht).diff le_top
  have p : HasDerivAt (fun t : ℝ => (g x, (t+1) • ξ)) (0, ξ) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (g x)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).add_const 1).smul_const ξ)
  have b : dpiField (g x) ξ (0, ξ) = (2 : ℝ) • piField g (x, ξ) := by
    apply (h.along_path p (by simp)).unique
    simp only [Function.uncurry, principal_homo]
    simpa using! (((hasDerivAt_id' (0 : ℝ)).add_const 1).fun_pow 2).smul_const (piField g (x, ξ))
  rw [nxP ht hg, show (dg g x i, n x i • ξ) =
      (dg g x i, 0) + n x i • (0, ξ) by simp, map_add, map_smul, b, mul_smul, add_sub_cancel_right]

include hx

-- Mixed term in left→Weyl conversion. Differentiate the
-- base variation at fixed scaled derivative of the metric.

lemma mixP (ξ : X 4) (i) :
    pd i (fun η : X 4 => dpiField (g x) η (dg g x i, 0)) ξ =
      nk i (nx i (piField g)) (x, ξ) - (n x i * 2) • nk i (piField g) (x, ξ) := by
  have cp := catP ht hg ξ
  have hn : DifferentiableAt ℝ (nx i (piField g)) (x, ξ) := by
    rw [show nx i (piField g) = _ from funext fun z => nx_eq (piField g) z i]
    exact (cp.fderiv_right (m := 1) le_rfl |>.differentiableAt (by simp)).clm_apply (by
      unfold dx n
      have := len_ne_zero.mpr hx
      fun_prop)
  rw [funext fun η => nxP' ht hg η i]
  have c := (hasFDerivAt_const (𝕜 := ℝ) x ξ).prodMk (hasFDerivAt_id ξ)
  have d := (hn.hasFDerivAt.comp (f := fun η => (x, η)) ξ c).sub
    (((cp.diff (by decide)).hasFDerivAt.comp (f := fun η => (x, η)) ξ c).const_smul (n x i * 2))
  exact DFunLike.congr_fun d.fderiv (axis _ i)

end

section
open Tay Matrix

def W (bg g : Met) (z : Loc) :=
  rowOne (l (atx bg z.1) (atx g z.1)) z.2 +
  (2 : ℝ)⁻¹ • ∑ i, nk i (nx i (piField g)) z

-- Compression of the imaginary Weyl term, by the Einstein
-- first-order coefficient identity (gauge term drops out).

lemma pair_W (bg : Met) {g : Met} {x ξ : X 4} (hx : x ≠ 0)
    (hc : Root.Char (g x) ξ) (hg : CAt 2 g x)
    {v : Vec} (hk : principal (g x) ξ *ᵥ v = 0) :
    qeval v (W bg g (x, ξ)) = ∑ i, n x i * qeval v (nk i (piField g) (x, ξ)) := by
  have p := congrArg (qeval v) (first_coeff_at (g := g) (x := x) hc.temp ξ)
  simp only [← dg.eq_def, mixP hx hc.temp hg] at p
  simp only [map_add, qeval_star, map_neg, map_sum, map_sub, map_smul, smul_eq_mul,
    mul_comm _ (2 : ℝ), mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at p
  simp only [W, map_add, pair_low hc hk, map_smul, map_sum, smul_eq_mul]
  linear_combination p/2

end

section
open Matrix

lemma null_right (v : Vec) (A : Staff) (hk : A *ᵥ v = 0) :
    qeval v A = 0 := by
  change (star v ⬝ᵥ (A *ᵥ v)).re = 0
  rw [hk, dotProduct_zero]
  rfl

lemma null_left (v : Vec) (A : Staff) (hk : star A *ᵥ v = 0)
    (B : Staff) : qeval v (A * B) = 0 := by
  change (star v ⬝ᵥ ((A * B) *ᵥ v)).re = 0
  rw [← mulVec_mulVec, dot_move, hk, star_zero, zero_dotProduct]
  rfl

def rpair (v : Vec) : Staff →ₗ[ℝ] ℝ :=
  (qeval v).comp ((-Complex.I / 2) • (LinearMap.id : Staff →ₗ[ℝ] Staff))

lemma rpair_I (v : Vec) (A : Staff) :
    rpair v (Complex.I • A) = (2 : ℝ)⁻¹ * qeval v A := by
  change qeval v ((_ : ℂ) • Complex.I • A) = _
  rw [smul_smul, div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg, one_div]
  rw [show (2 : ℂ)⁻¹ = ↑((2 : ℝ)⁻¹) by simp, Complex.coe_smul, map_smul]
  rfl

lemma pair_hash (v : Vec) (L M : Sheet) :
    qeval v (L.hash M).q = qeval v (L.q * M.a) + qeval v (L.a * M.q) +
      ∑ i, (rpair v (L.dk i * M.dx i) - rpair v (L.dx i * M.dk i)) := by
  simp only [← map_sub, ← map_sum]
  rw [← map_add]
  exact map_add (qeval v) _ _

def test (x : X 4) (S Y : Sheet) :=
  S.hash ((Sheet.vol x).hash Y)

lemma pair_test (v : Vec) (x : X 4) (S Y : Sheet)
    (B : ℝ) (Bx Bk : Fin 4 → ℝ)
    (ha : S.a = B • 1)
    (hx : ∀ i, S.dx i = Bx i • 1)
    (hk : ∀ i, S.dk i = Bk i • 1)
    (hY : Y.a *ᵥ v = 0) :
    qeval v (test x S Y).q =
    B * (qeval v Y.q + ∑ i, 4 * n x i * rpair v (Y.dk i)) +
      ∑ i, (Bk i * rpair v (Y.dx i) - Bx i * rpair v (Y.dk i)) := by
  let d (i) := -4 * x i / len x
  let V := (Sheet.vol x).hash Y
  have a : V.a = Y.a := one_mul _
  have vx (i) : V.dx i = d i • Y.a + Y.dx i := by
    change (d i • 1) * Y.a + 1 * Y.dx i = _
    rw [smul_mul_assoc, one_mul, one_mul]
  have vk (i) : V.dk i = Y.dk i := by
    change 0 * Y.a + 1 * Y.dk i = _
    simp
  have vq : qeval v V.q = qeval v Y.q + ∑ i, 4 * n x i * rpair v (Y.dk i) := by
    unfold V; rw [pair_hash]
    change qeval v (0 * Y.a) + qeval v (1 * Y.q) +
      ∑ i, (rpair v (0 * Y.dx i) - rpair v ((d i • 1) * Y.dk i)) = _
    simp [d, n, neg_div, mul_div_assoc]
  have e : rpair v Y.a = 0 :=
    null_right _ ((-Complex.I / 2) • Y.a) (by rw [smul_mulVec, hY, smul_zero])
  change qeval v (S.hash V).q = _
  rw [pair_hash, a, null_right _ _ (by rw [← mulVec_mulVec, hY, mulVec_zero])]
  simp [ha, hx, hk, vx, vk, vq, e]

-- Abstract sheet algebra. S stands for the already-adjointed
-- sheet of B; L for linearized operator; M for multiplier.
-- Only a first jet of each principal, and subprincipal of L
-- (through its compression), matter.

lemma compression (v : Vec) (x : X 4) (L M S : Sheet)
    (a B c : ℝ) (ax ak Bx Bk X K : Fin 4 → ℝ) (U : Staff)
    (hS : S.a = B • 1) (hSx : ∀ i, S.dx i = Bx i • 1) (hSk : ∀ i, S.dk i = Bk i • 1)
    (hM : M.a = Complex.I • a • 1)
    (hMx : ∀ i, M.dx i = Complex.I • ax i • 1)
    (hMk : ∀ i, M.dk i = Complex.I • ak i • 1)
    (hL : L.a *ᵥ v = 0) (hL' : star L.a *ᵥ v = 0)
    (hLx : ∀ i, qeval v (L.dx i) = -(c * K i))
    (hLk : ∀ i, qeval v (L.dk i) = c * X i)
    (hLq : L.q = Complex.I • U)
    (hU : qeval v U = ∑ i, n x i * qeval v (L.dk i)) :
    qeval v (test x S (L.hash M)).q =
      c * (B / 2 * (∑ i, (X i * ax i + K i * ak i))
        - a / 2 * (∑ i, (X i * Bx i + K i * Bk i))
        + a * B * ∑ i, X i * n x i) := by
  have hY : (L.hash M).a *ᵥ v = 0 := by
    change (L.a * M.a) *ᵥ v = 0
    simp [hM, smul_mulVec, hL]
  have xY (i) : (L.hash M).dx i = L.dx i * M.a + L.a * M.dx i := rfl
  have kY (i) : (L.hash M).dk i = L.dk i * M.a + L.a * M.dk i := rfl
  have e : L.q * M.a = -(a • U) := by
    rw [hLq, hM, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      mul_smul_comm, mul_one, neg_one_smul]
  rw [pair_test _ _ _ _ B Bx Bk hS hSx hSk hY, pair_hash, e, null_left _ _ hL', add_zero]
  simp only [xY, kY, hM, hMx, hMk, mul_smul_comm, mul_one, map_neg, map_add, rpair_I,
    map_smul, smul_eq_mul, hU, hLx, hLk, null_right _ _ hL, mul_zero, add_zero]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

def vel (g : Met) (z : Loc) := (g z.1).inv.mv z.2

def rayX (g : Met) (z : Loc) := (2 : ℝ) • vel g z

def rayK (g : Met) (z : Loc) : X 4 := fun i =>
  len z.1 * (pd i g z.1).bil (vel g z) (vel g z)

def rad (g : Met) (z : Loc) := ∑ i, rayX g z i * n z.1 i

/-- Rescaled Hamilton vector (on char). -/
def ham (g : Met) (z : Loc) : Loc :=
  (len z.1 • rayX g z, rad g z • z.2 + rayK g z)

def H (g : Met) (f : Loc → ℝ) (z : Loc) := fderiv ℝ f z (ham g z)

lemma H_sum (g : Met) (f : Loc → ℝ) (z : Loc) :
    H g f z = ∑ i, (rayX g z i * nx i f z + rayK g z i * nk i f z) := by
  have v : ham g z = ∑ i, (rayX g z i • dx z i + rayK g z i • dk i) := by
    apply Prod.ext
    · simp [ham, dx, dk, Prod.fst_sum, ← smul_comm (len z.1), ← Finset.smul_sum, sum_axes]
    · simp [ham, dx, dk, Prod.snd_sum, smul_smul, Finset.sum_add_distrib, rad,
        Finset.sum_smul, sum_axes]
  simp [H, v, nx_eq, nk_eq]

lemma len_der (g : Met) {z : Loc} (hx : z.1 ≠ 0) :
    fderiv ℝ len z.1 (ham g z).1 = len z.1 * rad g z := by
  dsimp only [ham]; rw [map_smul, smul_eq_mul]
  simp only [fderiv_len hx, dotProduct, Finset.sum_div,
    rad, n, ← mul_div_assoc, mul_comm (z.1 _)]

section
variable {f : Loc → ℝ} {z : Loc}

lemma dxC (T : ℝ →L[ℝ] ℂ) (h : DifferentiableAt ℝ f z) (i) :
    nx i (fun w => T (f w)) z = T (nx i f z) := by
  rw [nx_eq, nx_eq]
  exact DFunLike.congr_fun (T.hasFDerivAt.comp _ h.hasFDerivAt).fderiv _

lemma dkC (T : ℝ →L[ℝ] ℂ) (h : DifferentiableAt ℝ f z) (i) :
    nk i (fun w => T (f w)) z = T (nk i f z) :=
  DFunLike.congr_fun (T.hasFDerivAt.comp _ h.hasFDerivAt).fderiv (dk i)
end

section
open Matrix

-- Compression plus kinetic derivatives yields Hamilton transport.

lemma kernel_target (bg : Met) {g : Met} (ht : ∀ x, x ≠ 0 → Temporal (g x))
    (p : Coat) (s : ℝ) {z} (hz : z ∈ phase) (hg : CAt 2 g z.1)
    (ha : DifferentiableAt ℝ p.a z) (hs : DifferentiableAt ℝ (p.S s) z)
    {v : Vec} (hv : v ≠ 0) (hk : principal (g z.1) z.2 *ᵥ v = 0) :
    ∃ c : ℝ, 0 < c ∧ qeval v (p.target bg g s z) =
      c * (p.S s z / 2 * H g p.a z - p.a z / 2 * H g (p.S s) z
        + p.a z * p.S s z * rad g z) := by
  have t := ht _ hz.1
  have hc := kernel_char t hz.2 hv hk
  obtain ⟨c, hc', e⟩ := kernel_deriv hc hv hk
  refine ⟨c, hc', ?_⟩
  let L := linSheet bg g z
  have la : L.a = principal (g z.1) z.2 := add_zero _
  have lx i : L.dx i = nx i (piField g) z := add_zero _
  have lk i : L.dk i = nk i (piField g) z := add_zero _
  have hs' : ∀ᶠ x in 𝓝 z.1, (g x).Symm :=
    (eventually_ne_nhds hz.1).mono fun _ hx => (ht _ hx).isMetric.symm
  have sym i : (dg g z.1 i).Symm := (pd_symm hs' i).smul _
  let T := Complex.I • Complex.ofRealCLM
  have one (a : ℝ) : star (Complex.ofRealCLM a • (1 : Staff)) = a • 1 := by
    change star ((a : ℂ) • (1 : Staff)) = _
    rw [Complex.coe_smul, star_smul, star_one, star_trivial]
  have mi (a : ℝ) : T a • (1 : Staff) + 0 = Complex.I • a • 1 := by
    change (Complex.I * (a : ℂ)) • (1 : Staff) + 0 = _
    rw [add_zero, mul_smul, Complex.coe_smul]
  rw [H_sum, H_sum]
  apply compression v _ L (p.msheet z)
    (star (scalar (fun y => p.S s y) z)) _ _ _
    (fun i => nx i p.a z) (fun i => nk i p.a z)
    (fun i => nx i (p.S s) z) (fun i => nk i (p.S s) z)
    (rayX g z) (rayK g z) (W bg g z)
  · exact one _
  · intro i; rw [← one, ← dxC _ hs]; rfl
  · intro i; rw [← one, ← dkC _ hs]; rfl
  · exact mi _
  · intro i; rw [← mi, ← dxC _ ha]; rfl
  · intro i; rw [← mi, ← dkC _ ha]; rfl
  · rwa [la]
  · rwa [la, principal_star _ t]
  · intro i
    rw [lx]
    have nx := nxP t hg z.2 i
    rw [Prod.mk.eta] at nx
    have q : (g z.1).inv.bil z.2 z.2 = 0 := hc.null
    rw [nx, e _ (sym i), dq_eq t.lorentz.isMetric]
    simp [q, dg, vel, rayK]
  · intro i
    rw [lk]
    have nk := piField_nk (z := z) t (hg.diff (by decide)) i
    rw [nk, e _ (fun _ _ => rfl), dqk t.lorentz.isMetric, Mat.bil_axis_left]
    rfl
  · rw [W, smul_add, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, ← div_eq_mul_inv, add_comm]
    rfl
  · simp only [lk]
    exact pair_W bg hz.1 hc hg hk

namespace Flee

variable {z : Loc}

def r (z : Loc) := len z.1
def line (g : Met) (z : Loc) (t : ℝ) := z + t • ham g z

@[simp] lemma line_zero (g z) : line g z 0 = z := by simp [line]
lemma der_line (g z) : HasDerivAt (line g z) (ham g z) 0 :=
  hasDerivAt_affine ..

lemma rp (hz : z ∈ phase) : 0 < r z := len_pos.mpr hz.1

lemma r_c (hz : z ∈ phase) : CAt 1 r z :=
  (contDiffAt_len hz.1).comp (f := Prod.fst) z contDiffAt_fst

lemma r_line (g) (hz : z ∈ phase) :
    HasDerivAt (fun s => r (line g z s)) (r z * rad g z) 0 := by
  have a := ((contDiffAt_len (n := 1) hz.1).differentiableAt (by simp)).along_path
    (der_line g z).fst (by simp)
  rwa [len_der g hz.1] at a

end Flee

open Flee in
lemma kernel_pos (bg : Met) {g : Met} (ht : ∀ x, x ≠ 0 → Temporal (g x))
    (p : Coat) (s : ℝ) {z} (hz : z ∈ phase) (hg : CAt 2 g z.1)
    (ha : DifferentiableAt ℝ p.a z) (hs : DifferentiableAt ℝ (p.S s) z)
    (hpos : 0 < p.S s z)
    (he : Root.Char (g z.1) z.2 →
      0 < H g (fun w => len w.1 ^ 2 * p.a w / p.S s w) z)
    {v : Vec} (hv : v ≠ 0) (hk : principal (g z.1) z.2 *ᵥ v = 0) :
    0 < qeval v (p.target bg g s z) := by
  obtain ⟨c, hc, e⟩ := kernel_target bg ht p s hz hg ha hs hv hk
  rw [e]
  apply mul_pos hc
  have d := der_line g z
  have h := (((r_line g hz).fun_pow 2).mul (ha.along_path d (line_zero ..))).div
    (hs.along_path d (line_zero ..)) (by simpa using hpos.ne')
  let f (w : Loc) := r w ^ 2 * p.a w / p.S s w
  have df : DifferentiableAt ℝ f z := by
    simp only [f, div_eq_mul_inv]
    exact ((((r_c hz).diff le_rfl).pow 2).mul ha).mul (hs.inv hpos.ne')
  specialize he (kernel_char (ht _ hz.1) hz.2 hv hk)
  change 0 < fderiv ℝ f z _ at he
  rw [(df.along_path d (line_zero ..)).unique h] at he
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.mul_apply, line_zero] at he
  have hr := rp hz
  rw [div_pos_iff_of_pos_right (by positivity)] at he
  unfold H
  apply pos_of_mul_pos_right _ (show 0 ≤ 2 * r z ^ 2 by positivity)
  linear_combination he

lemma target_split (bg g : Met) (p : Coat) (s : ℝ) (z : Loc) :
    p.target bg g s z =
      Coat.target (p.b, 0, p.S) bg g s z +
        p.S s z • (principal (g z.1) z.2 * p.lift z) := by
  have m : p.msheet z =
      Coat.msheet (p.b, 0, p.S) z + Sheet.sub (p.lift z) := by
    change _ = ((_ : Sheet) + (0 : Sheet)) + _
    rw [add_zero]; rfl
  have a : (linSheet bg g z).a = principal (g z.1) z.2 := add_zero _
  have b : (Sheet.vol z.1).a = 1 := rfl
  have c : (star (scalar (fun y => p.S s y) z)).a = p.S s z • 1 := by
    change star ((p.S s z : ℂ) • (1 : Staff)) = _
    simp only [Complex.coe_smul, star_smul, star_one, star_trivial]
  dsimp only [Coat.target, Sheet.test]
  rw [m]
  simp only [Sheet.hash_add, Sheet.hash_subSheet, a, b, c, smul_mul_assoc, one_mul]
  rfl
end

/-! ## Homogeneous phase space -/

section Homogeneous

/-- Scaling regime (continuous or discrete). -/
structure Cad where
  css : Bool
  k : ℕ
  pos : 0 < k

structure Tick (c : Cad) (t : ℝ) : Prop where
  pos : 0 < t
  mode : c.css = true ∨ ∃ j : ℤ, t = ((2 : ℝ)^c.k)^j

lemma tick (c : Cad) (j : ℤ) : Tick c (((2 : ℝ)^c.k)^j) :=
  ⟨by positivity, .inr ⟨_, rfl⟩⟩

lemma tick_one (c : Cad) : Tick c 1 := by simpa using tick c 0

def Timed (c : Cad) (g : Met) := ∀ {t}, Tick c t → Gear.scale t g = g

def scale (t u : ℝ) (z : Loc) : Loc := (t • z.1, u • z.2)

lemma phase_scale {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (z : Loc) :
    scale t u z ∈ phase ↔ z ∈ phase := by simp [phase, scale, ht.ne', hu.ne']

/-- Compact testing region, meets every joint scaling orbit. -/
def belt (c : Cad) : Set Loc :=
  {z | len z.1 ∈ Set.Icc 1 (2^c.k) ∧ len z.2 = 1}

variable {c : Cad}

lemma belt_ph {z} (hz : z ∈ belt c) : z ∈ phase :=
  ⟨len_pos.mp (lt_of_lt_of_le zero_lt_one hz.1.1), len_pos.mp (by rw [hz.2]; norm_num)⟩

lemma compact_belt (c : Cad) : IsCompact (belt c) := by
  apply (isCompact_closedBall (0 : Loc) (2^c.k)).of_isClosed_subset
  · exact (isClosed_Icc.preimage (show Continuous (fun z : Loc => len z.1) by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ((norm_le_len _).trans hz.1.2)
      ((norm_le_len _).trans (by rw [hz.2]; exact one_le_pow₀ (by norm_num)))

lemma to_belt (c : Cad) {z} (hz : z ∈ phase) :
    ∃ t u : ℝ, Tick c t ∧ 0 < u ∧ scale t u z ∈ belt c := by
  have r := len_pos.mpr hz.1
  have s := len_pos.mpr hz.2
  have k : (1 : ℝ) < 2^c.k := one_lt_pow₀ (by norm_num) c.pos.ne'
  obtain ⟨j, h, g⟩ := exists_mem_Ico_zpow r k
  rw [zpow_add₀ (by positivity), zpow_one] at g
  refine ⟨_, (len z.2)⁻¹, tick c (-j), by positivity, ?_, ?_⟩
  · dsimp only [scale]
    rw [len_smul, abs_of_pos (by positivity), zpow_neg]
    exact ⟨(le_inv_mul_iff₀ (by positivity)).mpr (by rwa [mul_one]),
      (inv_mul_le_iff₀ (by positivity)).mpr g.le⟩
  · dsimp only [scale]
    rw [len_smul, abs_of_pos (by positivity), inv_mul_cancel₀ s.ne']

def rev (z : Loc) : Loc := (z.1, -z.2)

lemma phase_rev {z} (hz : z ∈ phase) : rev z ∈ phase := ⟨hz.1, neg_ne_zero.mpr hz.2⟩
lemma belt_rev {z} (hz : z ∈ belt c) : rev z ∈ belt c :=
  ⟨hz.1, by simpa [rev] using hz.2⟩
@[simp] lemma rev_rev (z : Loc) : rev (rev z) = z := by simp [rev]

lemma rev_scale (t u : ℝ) (z : Loc) : rev (scale t u z) = scale t u (rev z) := by
  simp [rev, scale]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Rough C¹, scaling on phase only; fine smooth there, scaling everywhere.

structure Rough (c : Cad) (m : ℝ) (f : Loc → E) : Prop where
  reg : COn 1 f phase
  scl {t u} : Tick c t → 0 < u → ∀ z ∈ phase, f (scale t u z) = u ^ m • f z

structure Fine (c : Cad) (m : ℝ) (f : Loc → E) : Prop where
  reg : COn ⊤ f phase
  scl {t u} : Tick c t → 0 < u → ∀ z, f (scale t u z) = u ^ m • f z

variable {m : ℝ} {f : Loc → E}

lemma Fine.rough (h : Fine c m f) : Rough c m f :=
  ⟨fun z hz => (h.reg z hz).lower le_top, fun ht hu z _ => h.scl ht hu z⟩

lemma Fine.ticked (h : Fine c m f) {t} (ht : Tick c t) (x ξ) :
    f (t • x, ξ) = f (x, ξ) := by
  simpa [scale] using h.scl ht zero_lt_one (x, ξ)

lemma Fine.conic (h : Fine c m f) : Conic c.css c.k m f where
  smooth := h.reg
  per ξ x := h.ticked (by simpa using tick c 1) x ξ
  stat hc _ ht := h.ticked ⟨ht, .inl hc⟩
  homo z _ _ ht := by simpa [scale] using h.scl (tick_one _) ht z

lemma Fine.clm (h : Fine c m f) (T : E →L[ℝ] F) : Fine c m (fun z => T (f z)) where
  reg _ hz := T.contDiff.comp_contDiffAt _ (h.reg _ hz)
  scl ht hu z := by rw [h.scl ht hu, map_smul]

lemma Fine.flip (h : Fine c m f) : Fine c m (fun z => f (rev z)) where
  reg z hz := (h.reg _ (phase_rev hz)).comp z (by unfold rev; fun_prop)
  scl ht hu z := by rw [rev_scale, h.scl ht hu]

lemma Fine.add {g} (h : Fine c m f) (k : Fine c m g) :
    Fine c m (fun z => f z + g z) where
  reg z hz := (h.reg z hz).add (k.reg z hz)
  scl ht hu z := by rw [h.scl ht hu, k.scl ht hu, smul_add]

lemma Fine.smul (h : Fine c m f) (a : ℝ) : Fine c m (fun z => a • f z) :=
  h.clm (a • ContinuousLinearMap.id ℝ E)

/-- Jointly C¹ path to fine approximations. -/
structure Smooth (c : Cad) (m : ℝ) (f : Loc → E) (g : ℝ → Loc → E) : Prop where
  fine {t} : t ≠ 0 → Fine c m (g t)
  init : ∀ z ∈ phase, g 0 z = f z
  reg (t) (z) : z ∈ phase → CAt 1 (Function.uncurry g) (t, z)

section
open Real

-- Work in extended coordinates (log-radius independent of base). The
-- symbol needed on the unit directions extends here by a simple cutoff,
-- vanishing near both excluded loci. Convolution preserves all needed
-- translations in log-radius. Pull back and restore homogeneity.

def back (p : ℝ × Loc) : Loc := (exp p.1 • p.2.1, p.2.2)
def knob (z : Loc) := 2 * len z.1 * len z.2 - 1
def raw (f : Loc → E) (p : ℝ × Loc) : E :=
  smoothTransition (knob p.2) • f (back p)

lemma knob_low {z} (hz : z ∉ phase) : knob z < 0 := by
  simp only [phase, Set.mem_ofPred_eq, not_and_or, not_not] at hz
  rcases hz with h | h <;> simp [knob, h]

lemma back_ph (p : ℝ × Loc) (hp : p.2 ∈ phase) : back p ∈ phase :=
  ⟨smul_ne_zero (exp_pos _).ne' hp.1, hp.2⟩

lemma raw_diff (h : Rough c m f) :
    ContDiff ℝ 1 (raw f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 ∈ phase
  · have k : CAt 1 (fun q => knob q.2) p := by
      have := hp.1
      have := hp.2
      unfold CAt knob
      fun_prop
    exact (smoothTransition.contDiff.comp_contDiffAt _ k).smul
      ((h.reg _ (back_ph p hp)).comp p (by unfold back; fun_prop))
  refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
  have a : ContinuousAt (fun q => knob q.2) p := by unfold knob; fun_prop
  filter_upwards [a.eventually (gt_mem_nhds (knob_low hp))] with q (hq : knob q.2 < 0)
  rw [raw, smoothTransition.zero_of_nonpos hq.le, zero_smul]

def repeatAt (c : Cad) (g : ℝ × Loc → E) :=
  ∀ ⦃t⦄, Tick c t → ∀ p, g (p+(log t, 0)) = g p

lemma raw_repeat (h : Rough c m f) : repeatAt c (raw f) := by
  intro t ht p
  have e : back (p+(log t, 0)) = scale t 1 (back p) := by
    simp [back, scale, exp_add, exp_log ht.pos, mul_comm _ t, mul_smul]
  rw [raw, raw, e, Prod.snd_add]
  simp only [add_zero]
  by_cases hp : p.2 ∈ phase
  · rw [h.scl ht zero_lt_one _ (back_ph _ hp), one_rpow, one_smul]
  · rw [smoothTransition.zero_of_nonpos (knob_low hp).le, zero_smul, zero_smul]

lemma raw_sm [CompleteSpace E] (h : Rough c m f) :
    ∃ g : ℝ → ℝ × Loc → E, ContDiff ℝ 1 (Function.uncurry g) ∧
      g 0 = raw f ∧ (∀ s ≠ 0, ContDiff ℝ (⊤ : ℕ∞) (g s)) ∧ ∀ s, repeatAt c (g s) := by
  let L : (ℝ × Loc) ≃L[ℝ] X _ :=
    (Module.finBasis ℝ (ℝ × Loc)).equivFun.toContinuousLinearEquiv
  obtain ⟨g, d, e, b, _, _, eq⟩ := StableAttractors.Loc.smooth_family (k := 1)
    ((raw_diff h).comp L.symm.contDiff)
  refine ⟨fun t => g t ∘ L, d.comp
    (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)), by ext; simp [e],
    fun t ht => (b t ht).comp L.contDiff, ?_⟩
  intro s t ht p
  simp only [Function.comp_apply, eq]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  rw [add_sub_right_comm, raw_repeat h ht]

def front (z : Loc) : ℝ × Loc :=
  (log (len z.1), (len z.1)⁻¹ • z.1, (len z.2)⁻¹ • z.2)

lemma front_scale {z} (hz : z ∈ phase) {t u} (ht : 0 < t) (hu : 0 < u) :
    front (scale t u z) = front z + (log t, 0) := by
  simp [front, scale, abs_of_pos ht, abs_of_pos hu,
    log_mul ht.ne' (len_ne_zero.mpr hz.1), add_comm (log t), smul_smul,
    ht.ne', hu.ne']

lemma front_raw (h : Rough c m f) {z} (hz : z ∈ phase) :
    len z.2 ^ m • raw f (front z) = f z := by
  have r := len_pos.mpr hz.1
  have s := len_pos.mpr hz.2
  have b : back (front z) = scale 1 (len z.2)⁻¹ z := by
    simp [back, front, scale, exp_log r, smul_smul, r.ne']
  have k : 1 ≤ knob (front z).2 := by
    norm_num [knob, front, r.ne', s.ne']
  rw [raw, smoothTransition.one_of_one_le k, one_smul, b,
    h.scl (tick_one _) (by positivity) _ hz, inv_rpow s.le, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

lemma front_reg (k : ℕ∞) {z} (hz : z ∈ phase) : CAt k front z := by
  have := hz.1
  have := hz.2
  have := len_ne_zero.mpr hz.1
  have := len_ne_zero.mpr hz.2
  unfold CAt front; fun_prop

lemma freq_reg (k : ℕ∞) (m : ℝ) {z} (hz : z ∈ phase) :
    CAt k (fun w => len w.2 ^ m) z := by
  have := hz.2
  have := len_ne_zero.mpr hz.2
  unfold CAt; fun_prop

lemma Rough.smooth [CompleteSpace E] (h : Rough c m f) :
    ∃ g, Smooth c m f g := by
  classical
  obtain ⟨g, d, e, b, r⟩ := raw_sm h
  refine ⟨fun s z => if z ∈ phase then len z.2 ^ m • g s (front z) else 0,
    fun {s} hs => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    have l := (freq_reg (⊤ : ℕ∞) m hz).smul ((b s hs).comp_contDiffAt _ (front_reg _ hz))
    exact l.congr_of_eventuallyEq
      ((isOpen_phase.eventually_mem hz).mono fun _ hw => ite_eq_left hw)
  · intro t u ht hu z
    rw [phase_scale ht.pos hu]
    split
    · rename_i hz
      rw [front_scale hz ht.pos hu, r s ht]
      dsimp only [scale]
      rw [len_smul, abs_of_pos hu, mul_rpow hu.le (len_nonneg _), mul_smul]
    · rw [smul_zero]
  · intro z hz
    rw [ite_eq_left hz, e, front_raw h hz]
  · intro t z hz
    have l := (freq_reg 1 m hz).comp (f := Prod.snd) (t, z) contDiffAt_snd
    have j := (front_reg 1 hz).comp (f := Prod.snd) (t, z) contDiffAt_snd
    have a := l.smul (d.comp_contDiffAt _ (contDiffAt_fst.prodMk j))
    apply a.congr_of_eventuallyEq
    exact (continuousAt_snd.eventually (isOpen_phase.eventually_mem hz)).mono fun _ hw => ite_eq_left hw

lemma Rough.smooth_parity [CompleteSpace E] (h : Rough c m f)
    (σ : ℝ) (hσ : σ * σ = 1) (hf : ∀ z ∈ phase, f (rev z) = σ • f z) :
    ∃ g, Smooth c m f g ∧ ∀ t z, g t (rev z) = σ • g t z := by
  obtain ⟨g, hg⟩ := h.smooth
  refine ⟨fun t z => (2 : ℝ)⁻¹ • (g t z + σ • g t (rev z)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    exact ((hg.fine ht).add ((hg.fine ht).flip.smul _)).smul _
  · intro z hz
    rw [hg.init _ hz, hg.init _ (phase_rev hz), hf z hz, smul_smul σ, hσ, one_smul]
    module
  · intro t z hz
    have d := (hg.reg t _ (phase_rev hz)).comp
      (f := fun p => (p.1, rev p.2)) (t, z) (by unfold rev; fun_prop)
    exact contDiffAt_const.smul ((hg.reg t z hz).add (contDiffAt_const.smul d))
  · intro t z
    dsimp only
    rw [rev_rev, smul_comm σ, smul_add σ, smul_smul σ, hσ, one_smul, add_comm]

lemma Rough.smooth_even [CompleteSpace E] (h : Rough c m f)
    (hf : ∀ z ∈ phase, f (rev z) = f z) :
    ∃ g, Smooth c m f g ∧ ∀ t z, g t (rev z) = g t z := by
  simpa using h.smooth_parity 1 (by norm_num) (by simpa using hf)

end

lemma large_coeff {Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    (F G : Y → ℝ)
    (h : ∀ y ∈ K, ContinuousAt F y ∧ ContinuousAt G y ∧ 0 ≤ G y ∧ (0 < F y ∨ 0 < G y)) :
    ∀ᶠ c in atTop, ∀ y ∈ K, 0 < F y + c * G y := by
  suffices ∀ᶠ c in atTop, ∀ y ∈ K, 0 ≤ G y → 0 < F y + c * G y from
    this.mono fun _ hc y hy => hc y hy (h y hy).2.2.1
  refine hK.induction_on (p := fun V => ∀ᶠ c in atTop, ∀ y ∈ V, 0 ≤ G y → 0 < F y + c * G y)
    (by simp)
    (fun _ _ sub ht => ht.mono fun _ hc y hy => hc y (sub hy))
    (fun _ _ hs ht => (hs.and ht).mono fun _ hc y hy => hy.elim (hc.1 y) (hc.2 y)) ?_
  intro y hy
  obtain ⟨f, g, _, hfg⟩ := h y hy
  have ⟨b, p⟩ : ∃ b, 0 < F y + b * G y := by
    rcases hfg with a | a
    · exact ⟨0, by simpa⟩
    · exact ⟨(1-F y)/G y, by rw [div_mul_cancel₀ _ a.ne']; linarith only⟩
  exact ⟨{x | 0 < F x + b * G x},
    mem_nhdsWithin_of_mem_nhds ((f.add (continuousAt_const.mul g)).eventually (lt_mem_nhds p)),
    (eventually_ge_atTop b).mono fun _ hc x hx gx =>
      lt_of_lt_of_le hx (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc gx))⟩

/-! ## Belt of future null frequencies -/

def q (g : Met) (z : Loc) := Root.q (g z.1) z.2
def Cone (g : Met) (z : Loc) := q g z = 0 ∧ 0 ≤ vel g z 0
def tip (c : Cad) (g : Met) : Set Loc := {z | z ∈ belt c ∧ Cone g z}

lemma vel_rev (g : Met) (z : Loc) : vel g (rev z) = -vel g z := by simp [vel, rev]

lemma cone_or {g : Met} {z} (h : q g z = 0) : Cone g z ∨ Cone g (rev z) := by
  rcases le_total 0 (vel g z 0) with a | a
  · exact .inl ⟨h, a⟩
  · exact .inr ⟨by simpa [rev, q, Root.q] using h, by simpa [vel_rev]⟩

lemma Cone.vel_pos {g : Met} {z} (h : Cone g z) (hz : z ∈ phase)
    (ht : Temporal (g z.1)) : 0 < vel g z 0 := by
  have hc : Root.Char (g z.1) z.2 := ⟨ht, hz.2, h.1⟩
  exact h.2.lt_of_ne hc.height_ne.symm

structure Scene (c : Cad) (g : Met) : Prop where
  timed : Timed c g
  reg : COn 2 g {0}ᶜ
  temp (x) : x ≠ 0 → Temporal (g x)

section
variable {g : Met}

lemma Scene.vel_scl (h : Scene c g) {t} (ht : Tick c t) (u) (z) :
    vel g (scale t u z) = u • vel g z := by
  have e : g (t • z.1) = _ := congrFun (h.timed ht) z.1
  simp [vel, scale, e]

lemma Scene.vel_reg (h : Scene c g) : COn 1 (vel g) phase := by
  intro z hz
  have a : CAt 1 (fun w : Loc => g w.1) z :=
    ((h.reg _ hz.1).lower (by decide : (1 : ℕ∞) ≤ 2)).comp (f := Prod.fst) z contDiffAt_fst
  exact (a.matInv (h.temp _ hz.1).isMetric.det).mv contDiffAt_snd

lemma q_eq (g : Met) (z) : q g z = z.2 ⬝ᵥ vel g z := Mat.bil_eq_dot ..

lemma cont_dot {Y : Type} [TopologicalSpace Y] {y : Y}
    {x v : Y → X 4} (a : ContinuousAt x y) (b : ContinuousAt v y) :
    ContinuousAt (fun y => ∑ i, x y i * v y i) y := by
  have dot : Continuous (fun p : Loc => p.1 ⬝ᵥ p.2) := by unfold dotProduct; fun_prop
  exact dot.continuousAt.comp (a.prodMk b)

def frontSet : Set (ℝ × ℝ) := {0} ×ˢ Set.Ici 0

lemma closed_frontSet : IsClosed frontSet := isClosed_singleton.prod isClosed_Ici

lemma cone_cont {Y : Type} [TopologicalSpace Y] {y : Y} {z : Y → Loc} {f : Y → Met}
    (a : ContinuousAt z y) (b : ContinuousAt (fun y => vel (f y) (z y)) y) :
    ContinuousAt (fun y => (q (f y) (z y), vel (f y) (z y) 0)) y := by
  simp only [q_eq]
  exact (cont_dot a.snd b).prodMk (tendsto_pi_nhds.mp b 0)

lemma Scene.compact_tip (h : Scene c g) : IsCompact (tip c g) := by
  let v : Loc → ℝ × ℝ := fun z => (q g z, vel g z 0)
  have hv : ContinuousOn v (belt c) := by
    intro z hz
    have a := (h.vel_reg z (belt_ph hz)).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact cone_cont (z := id) (f := fun _ => g) continuousAt_id a
  exact (compact_belt c).of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed (compact_belt c).isClosed closed_frontSet)
    (fun _ h => h.1)
end

lemma cont_bil {Y : Type} [TopologicalSpace Y] {y : Y}
    {A : Y → Mat 4} {x : Y → X 4} (a : ContinuousAt A y) (b : ContinuousAt x y) :
    ContinuousAt (fun y => (A y).bil (x y) (x y)) y :=
  Mat.smooth_bil.continuous.continuousAt.comp (f := fun y => (A y, x y, x y))
    (a.prodMk (b.prodMk b))

lemma ham_cont {Y : Type} [TopologicalSpace Y] {y : Y}
    {g : Y → Met} {z : Y → Loc} (hz : z y ∈ phase)
    (a : ContinuousAt z y)
    (b : ContinuousAt (fun y => vel (g y) (z y)) y)
    (d : ∀ i, ContinuousAt (fun y => pd i (g y) (z y).1) y) :
    ContinuousAt (fun y => ham (g y) (z y)) y := by
  have r := continuous_len.continuousAt.comp a.fst
  have x : ContinuousAt (fun y => rayX (g y) (z y)) y := (continuousAt_const (y := (2 : ℝ))).smul b
  have n' : ContinuousAt (fun y => n (z y).1) y :=
    tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp a.fst i).div r (len_ne_zero.mpr hz.1)
  have rad' : ContinuousAt (fun y => rad (g y) (z y)) y :=
    cont_dot x n'
  have k : ContinuousAt (fun y => rayK (g y) (z y)) y :=
    tendsto_pi_nhds.mpr fun i => r.mul (cont_bil (d i) b)
  exact (r.smul x).prodMk ((rad'.smul a.snd).add k)

lemma Scene.ham_cont {g} (h : Scene c g) {z} (hz : z ∈ phase) :
    ContinuousAt (ham g) z :=
  CoatProof.ham_cont (z := id) (g := fun _ => g) hz continuousAt_id
    (h.vel_reg _ hz).continuousAt (fun i =>
      (((h.reg _ hz.1).pd (l := 1) i le_rfl).continuousAt.comp
        (f := Prod.fst) continuousAt_fst))

lemma ham_rev (g : Met) (z : Loc) :
    ham g (rev z) = -rev (ham g z) := by
  have x : rayX g (rev z) = -rayX g z := by simp [rayX, vel_rev]
  have k : rayK g (rev z) = rayK g z := by
    ext i; simp only [rayK, vel_rev]
    simp [rev]
  simp only [ham, rad, x, k]
  simp [rev]

lemma H_rev (g : Met) {f : Loc → ℝ} (e : ∀ z, f (rev z) = -f z)
    {z} (h : DifferentiableAt ℝ f (rev z)) :
    H g f (rev z) = H g f z := by
  have a := h.hasFDerivAt.comp (f := rev) z
    (hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg)
  have b := a.neg
  rw [show f ∘ rev = -f from funext e, neg_neg] at b
  rw [H, H, ham_rev, map_neg, b.fderiv]
  rfl

/-- Quantity differentiated in escape condition. -/
def span (f : Loc → ℝ) (z : Loc) := len z.1 * z.1 0 * f z

structure Esc (c : Cad) (g : Met) (f : Loc → ℝ) : Prop where
  pos : ∀ z ∈ belt c, 0 < f z
  rise : ∀ z ∈ tip c g, 0 < H g (span f) z

lemma Esc.pos_phase {g f} (e : Esc c g f) (hf : Fine c m f) {z} (hz : z ∈ phase) :
    0 < f z := by
  obtain ⟨t, u, ht, hu, h⟩ := to_belt c hz
  have a := e.pos _ h
  rw [hf.scl ht hu] at a
  exact pos_of_mul_pos_right a (by positivity)

lemma cat_span {k : ℕ∞} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P → Loc} {p : P} (hz : z p ∈ phase)
    (a : CAt k z p) {f : P → Loc → ℝ} (b : CAt k (fun x => f x (z x)) p) :
    CAt k (fun x => span (f x) (z x)) p :=
  (((contDiffAt_len hz.1).comp (f := fun x => (z x).1) p a.fst).mul
    ((show ContDiffAt ℝ k (fun x : X 4 => x 0) (z p).1 by fun_prop).comp
      (f := fun x => (z x).1) p a.fst)).mul b

lemma span_reg {k} {z} (hz : z ∈ phase) {f : Loc → ℝ} (b : CAt k f z) :
    CAt k (span f) z := cat_span (f := fun _ => f) hz contDiffAt_id b

end Homogeneous

open Red

/-! ## Escape symbol -/

/-! Ray construction of an escape symbol at one order for one background. -/

namespace Flee

variable {c : Cad} {g : Met} {z : Loc}

def tail (z : Loc) := X.tail z.2

-- Pass from scaled full covector to physical spatial ray frequency.

def drop (z : Loc) : RayPt := (z.1, (r z)⁻¹ • tail z)

lemma tail_c (z) : CAt 1 tail z :=
  ((X.tailL 3).contDiff.comp contDiff_snd).contDiffAt

lemma drop_c (hz : z ∈ phase) : CAt 1 drop z :=
  contDiffAt_fst.prodMk (((r_c hz).inv (rp hz).ne').smul (tail_c z))

lemma tail_ne (h : Scene c g) (hz : z ∈ phase) (j : Cone g z) : tail z ≠ 0 := by
  have t := h.temp _ hz.1
  exact (Ray.radicand_zero_pos t).mp (Ray.radicand_tail_pos t
    (by rw [neg_zero]; exact j.1) (j.vel_pos hz t).ne')

lemma drop_mem (hz : z ∈ phase) (h : tail z ≠ 0) : drop z ∈ rays :=
  ⟨hz.1, smul_ne_zero (inv_ne_zero (rp hz).ne') h⟩

lemma ray_vel (h : Scene c g) (hz : z ∈ phase) (j : Cone g z) :
    Ray.vel (g z.1) 0 (drop z).2 = (r z)⁻¹ • vel g z := by
  have t := h.temp _ hz.1
  have e := Ray.vel_dil (g z.1) 0 (inv_nonneg.mpr (rp hz).le) (X.tail z.2)
  rw [mul_zero] at e
  exact e.trans (by rw [Ray.vel, Ray.cov_tail t (by rw [neg_zero]; exact j.1) j.2]; rfl)

lemma rscale {t u : ℝ} (ht : 0 < t) (z) : r (scale t u z) = t * r z := by
  simp [r, scale, abs_of_pos ht]
lemma tails (t u z) : tail (scale t u z) = u • tail z := rfl

lemma ham_to_ray (h : Scene c g) (hz : z ∈ phase) (j : Cone g z) :
    (2 * vel g z 0) • rayField g (drop z) =
      ((ham g z).1, (r z)⁻¹ • X.tail (rayK g z)) := by
  have t := h.temp _ hz.1
  have v := j.vel_pos hz t
  have l := rp hz
  have e : Ray.event (z.1 0) (X.tail z.1, (drop z).2) = z.1 := by simp [Ray.event]
  have good : Ray.Good g 0 (z.1 0) (X.tail z.1, (drop z).2) := by
    rw [Ray.good_null, e]
    exact ⟨⟨h.reg _ hz.1, (eventually_ne_nhds hz.1).mono fun y hy => h.temp y hy⟩,
      (drop_mem hz (tail_ne h hz j)).2⟩
  have rhs := good.rhs_eq
  rw [e, Pi.zero_apply, fderiv_zero] at rhs
  change (_ : ℝ) • r z • wind g z.1 (drop z).2 = _
  unfold wind
  rw [rhs]
  simp only [Ray.rhsJet, Ray.speed, Ray.delta, Ray.clock_eq t, ray_vel h hz j,
    Pi.smul_apply, smul_eq_mul, Mat.bil_smul_left, Mat.bil_smul_right]
  ext i
  · cases i using Fin.cases <;> simp [ham, rayX, X.tail, show len z.1 = r z from rfl] <;> field_simp
  · simp [rayK, X.tail, pd, show len z.1 = r z from rfl]
    field_simp
    rfl

-- Projection of ham to ray variables on the future cone.

lemma der_drop (h : Scene c g) (hz : z ∈ phase) (j : Cone g z) :
    HasDerivAt (fun s => drop (line g z s))
      ((2 * vel g z 0) • rayField g (drop z)) 0 := by
  rw [ham_to_ray h hz j]
  suffices w : HasDerivAt (fun s => (drop (line g z s)).2)
      ((r z)⁻¹ • X.tail (rayK g z)) 0 from (der_line g z).fst.prodMk w
  have a := (X.tailL 3).hasFDerivAt.comp_hasDerivAt _ (der_line g z).snd
  have l := rp hz
  convert! ((r_line g hz).inv (by simpa using l.ne')).smul a using 1
  ext
  simp [ham, X.tail]
  field_simp
  ring

/-! ## Damped integrals -/

open Real

def cost (d : ℝ) (p : RayPt) := (rayFreq p)^d / (len p.1)^2

def val (g : Met) (d T : ℝ) (p : RayPt) :=
  ∫ t in (0 : ℝ)..T, cost d (rayFlow g t p)

variable {d T : ℝ} {p : RayPt}

lemma freq_pos (hp : p ∈ rays) : 0 < rayFreq p :=
  mul_pos (len_pos.mpr hp.1) (len_pos.mpr hp.2)

lemma cost_pos (d) (hp : p ∈ rays) : 0 < cost d p :=
  div_pos (Real.rpow_pos_of_pos (freq_pos hp) _) (pow_pos (len_pos.mpr hp.1) _)

lemma cost_c (d) (hp : p ∈ rays) : CAt 1 (cost d) p := by
  have := hp.1
  have := hp.2
  unfold CAt cost rayFreq
  fun_prop (disch := first | assumption | positivity)

lemma cost_flow_c (w : Wild g) (d) (hp : p ∈ rays) (t) :
    CAt 1 (fun y : ℝ × RayPt => cost d (rayFlow g y.1 y.2)) (t, p) :=
  (cost_c _ (w.flows hp t).2).comp (f := Function.uncurry (rayFlow g)) (t, p) (w.flow_cAt_one hp t)

lemma cost_flow_cont (w : Wild g) (d) (hp : p ∈ rays) :
    Continuous (fun t => cost d (rayFlow g t p)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (cost_flow_c w d hp t).continuousAt.comp (x := t) (f := fun t => (t, p))
      (continuousAt_id.prodMk continuousAt_const)

lemma val_c (w : Wild g) (d T) (hp : p ∈ rays) : CAt 1 (val g d T) p :=
  contDiffAt_intervalIntegral (f := fun t p => cost d (rayFlow g t p))
    fun t _ => joint_of_contDiffAt (cost_flow_c w d hp t)

open intervalIntegral

lemma val_pos (w : Wild g) (d) (ht : T ≠ 0) (hp : p ∈ rays) :
    0 < T * val g d T p := by
  have pos t := cost_pos d (w.flows hp t).2
  have m {a b : ℝ} (h : a < b) :=
    integral_pos h (cost_flow_cont w d hp).continuousOn (fun t _ => (pos t).le)
      ⟨a, ⟨le_rfl, h.le⟩, pos _⟩
  rcases lt_or_gt_of_ne ht with h | h
  · apply mul_pos_of_neg_of_neg h
    rw [val, integral_symm, neg_neg_iff_pos]
    exact m h
  · exact mul_pos h (m h)

-- Derivative along flow reduces to endpoint difference, signed integral convention.

lemma val_der (w : Wild g) (d T) (hp : p ∈ rays) :
    fderiv ℝ (val g d T) p (rayField g p) =
      cost d (rayFlow g T p) - cost d p := by
  have path := w.deriv hp 0
  rw [w.zero hp] at path
  apply (DifferentiableAt.along_path ((val_c w d T hp).diff le_rfl) path (w.zero hp)).unique
  let f := fun t => cost d (rayFlow g t p)
  let A := fun s => ∫ t in (0 : ℝ)..s, f t
  have c : Continuous f := cost_flow_cont w d hp
  have eq s : val g d T (rayFlow g s p) = A (s+T) - A s := by
    simp only [val, ← w.add hp]
    rw [integral_comp_add_left f, add_zero]
    exact (eq_sub_iff_add_eq').mpr (integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _))
  simp_rw [eq]
  have a (s) : HasDerivAt A (f s) s := integral_hasDerivAt_right
    (c.intervalIntegrable _ _) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  simpa [f, w.zero hp] using! (((a _).comp 0 ((hasDerivAt_id' 0).add_const T)).sub (a 0))

lemma val_scale (w : Wild g) (h : Scene c g) (d T) (hp : p ∈ rays)
    {t u} (ht : Tick c t) (hu : 0 < u) :
    val g d T (t • p.1, (u/t) • p.2) = u^d / t^2 * val g d T p := by
  rw [val, val, ← integral_const_mul]
  have a := ht.pos
  refine integral_congr fun s _ => ?_
  rw [w.flow_scale a (div_pos hu a) hp, h.timed ht]
  set q := rayFlow g s p
  have f : rayFreq (t • q.1, (u/t) • q.2) = u * rayFreq q := by
    simp [rayFreq, abs_of_pos a, abs_of_pos (div_pos hu a)]
    field_simp
  simp only [cost, f, len_smul, abs_of_pos a,
    mul_rpow hu.le (show 0 ≤ rayFreq q from (freq_pos (w.flows hp s).2).le), mul_pow]
  ring

lemma drop_scale (z : Loc) {t} (ht : 0 < t) (u) :
    drop (scale t u z) = (t • (drop z).1, (u/t) • (drop z).2) := by
  simp only [drop, rscale ht, tails]
  rw [smul_smul, smul_smul, show (t*r z)⁻¹*u = u/t*(r z)⁻¹ by ring]
  rfl

structure Loss (g : Met) (d T : ℝ) : Prop where
  ne : T ≠ 0
  less (p : RayPt) : p ∈ rays → 0 ≤ T * p.1 0 → cost d (rayFlow g T p) < cost d p

-- Damping and radial growth give uniform drop at some fixed outgoing duration.

lemma losses {k n : ℕ} {M : ℝ} (h : Base k 20 g M) (hg : Damps n g)
    (d0 : 0 ≤ d) (db : d ≤ 2 * n + 1) :
    ∃ T : ℝ, 0 < T ∧ Loss g d T ∧ Loss g d (-T) := by
  obtain ⟨ν, hν, L, a⟩ := hg
  obtain ⟨C, b⟩ := h.radius (by norm_num)
  have e : 0 < 2 - ν*d := by
    have m := (lt_div_iff₀ (by positivity)).mp hν.2
    linarith only [m, mul_le_mul_of_nonneg_left db hν.1, hν.1]
  let K := |L| + 1
  have k : 0 < K := by unfold K; positivity
  obtain ⟨B, t⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop e).eventually (eventually_gt_atTop (K^d)))
  obtain ⟨T, tp, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tendsto_exp_atTop.eventually (eventually_ge_atTop ((|C| + 1)*B)))).exists
  suffices main : ∀ S : ℝ, |S| = T → Loss g d S from
    ⟨T, tp, main T (abs_of_pos tp), main (-T) (by rw [abs_neg, abs_of_pos tp])⟩
  intro S eq
  refine ⟨abs_pos.mp (eq.symm ▸ tp), fun p hp ps => ?_⟩
  set q := rayFlow g S p
  have hq : q ∈ rays := ((h.wild (by norm_num)).flows hp S).2
  have r := len_pos.mpr hp.1
  have r' := len_pos.mpr hq.1
  let u := len q.1 / len p.1
  have up : 0 < u := div_pos r' r
  have un : B ≤ u := by
    rw [show u = _ from rfl, le_div_iff₀ r]
    apply le_of_mul_le_mul_left _ (show 0 < |C|+1 by positivity)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right big r.le).trans
      ((show exp T * len p.1 ≤ C * len q.1 by rw [← eq]; exact b p hp S ps).trans
        (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C]) r'.le))
  have pow := t u un
  rw [rpow_sub up, rpow_two, rpow_mul up.le, lt_div_iff₀ (by positivity)] at pow
  have f := freq_pos hp
  rw [cost, cost, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ (K * u ^ ν * rayFreq p) ^ d := by
      refine rpow_le_rpow (freq_pos hq).le ((a p hp S ps).trans ?_) d0
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold K; linarith only [le_abs_self L])
          (Real.rpow_nonneg up.le ν)) f.le
    _ < u^2 * rayFreq p ^ d := by
      rw [mul_rpow (by positivity) f.le, mul_rpow k.le (by positivity)]
      exact mul_lt_mul_of_pos_right pow (by positivity)
    _ = _ := by unfold u; ring

/-! ## Cutoffs -/

/-- Future-localizing cutoff; zero when spatial tail vanishes. -/
structure Shade (c : Cad) (g : Met) (s : Loc → ℝ) : Prop extends Rough c 0 s where
  pos (z : Loc) : z ∈ phase → 0 ≤ s z
  ambient (z : Loc) : z ∈ phase → tail z = 0 → ∀ᶠ w in 𝓝 z, s w = 0
  cone (z : Loc) : z ∈ tip c g → ∀ᶠ w in 𝓝 z, s w = 1 ∧ s (rev w) = 0

-- A single sign observable will serve both to localize in frequency
-- here and (after smoothing) to enforce the orientation in the coat.

lemma signal (h : Scene c g) :
    ∃ f : Loc → ℝ, Rough c 0 f ∧ (∀ z, f (rev z) = -f z) ∧
      (∀ z ∈ tip c g, 2 < f z) ∧ (∀ z, tail z = 0 → f z = 0) := by
  let a z := vel g z 0 * len (tail z)^2 / len z.2^3
  have reg {z} (hz : z ∈ phase) : CAt 1 a z := by
    have k := (show ContDiffAt ℝ 1 (fun x : X 4 => x 0) (vel g z) by fun_prop).comp
      z (h.vel_reg z hz)
    exact (k.mul (contDiff_len_sq.comp_contDiffAt z (tail_c z))).div
      (((contDiffAt_len hz.2).comp (f := Prod.snd) z contDiffAt_snd).pow 3)
      (pow_ne_zero _ (len_ne_zero.mpr hz.2))
  obtain ⟨N, n⟩ := (large_coeff h.compact_tip (fun _ => -2) a (fun z hz => by
    have ph := belt_ph hz.1
    have x := len_pos.mpr (tail_ne h ph hz.2)
    have y := len_pos.mpr ph.2
    have v := hz.2.vel_pos ph (h.temp _ ph.1)
    have p : 0 < a z := by unfold a; positivity
    exact ⟨continuousAt_const, (reg ph).continuousAt, p.le, .inr p⟩)).exists
  refine ⟨fun z => N * a z, ⟨fun _ hz => contDiffAt_const.mul (reg hz), ?_⟩,
    ?_, fun z hz => by linarith only [n z hz], fun z tz => by simp [a, tz]⟩
  · intro t u ht hu z hz
    dsimp only [a]; rw [h.vel_scl ht, tails]
    dsimp only [scale]
    rw [len_smul, len_smul, abs_of_pos hu, Pi.smul_apply, smul_eq_mul, rpow_zero, one_smul]
    congr 1
    field_simp
  · intro z
    dsimp only [a]; rw [vel_rev, show tail (rev z) = -tail z from rfl]
    simp [rev, neg_div]

lemma shade (h : Scene c g) : ∃ s, Shade c g s := by
  obtain ⟨f, hf, odd, pos, van⟩ := signal h
  refine ⟨fun z => smoothTransition (f z - 1),
    ⟨?_, ?_⟩, fun _ _ => smoothTransition.nonneg _, ?_, ?_⟩
  · exact fun z hz => smoothTransition.contDiff.comp_contDiffAt _
      ((hf.reg z hz).sub contDiffAt_const)
  · intro t u ht hu z hz; simp [hf.scl ht hu _ hz]
  · intro z hz tz
    have u : f z < 1 := by simp [van z tz]
    exact ((hf.reg z hz).continuousAt.eventually (gt_mem_nhds u)).mono
      fun _ hw => smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw.le)
  · intro z hz
    filter_upwards [((hf.reg _ (belt_ph hz.1)).continuousAt.eventually
      (lt_mem_nhds (pos z hz)))] with w (hw : 2 < f w)
    rw [odd]
    exact ⟨smoothTransition.one_of_one_le (by linarith only [hw]),
      smoothTransition.zero_of_nonpos (by linarith only [hw])⟩

def height (z : Loc) := z.1 0 / r z

lemma height_r (c) : Rough c 0 height := by
  constructor
  · intro z hz
    exact (show CAt 1 (fun z : Loc => z.1 0) z by unfold CAt; fun_prop).div
      (r_c hz) (rp hz).ne'
  · intro t u ht hu z _
    rw [height, rscale ht.pos]
    simp [height, scale, mul_div_mul_left _ _ ht.pos.ne']

/-! ## The signed correction -/

-- Correction; its span on tip is the switched reciprocal (switched off near launch).

def patch (s : Loc → ℝ) (g : Met) (d T N : ℝ) (z : Loc) :=
  s z * smoothTransition (N*T*height z - 1) / (r z * z.1 0 * val g d T (drop z))

variable {s : Loc → ℝ} {N : ℝ}

lemma patch_c (w : Wild g) (a : Shade c g s) (ht : T ≠ 0)
    (d N) (hz : z ∈ phase) : CAt 1 (patch s g d T N) z := by
  by_cases ty : tail z = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact (a.ambient z hz ty).mono fun _ e => by simp [patch, e]
  have y := (height_r c).reg z hz
  by_cases x : z.1 0 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have b : N*T*height z < 1 := by simp [height, x]
    exact ((y.continuousAt.const_mul (N*T)).eventually (gt_mem_nhds b)).mono
      fun _ e => by simp [patch, smoothTransition.zero_of_nonpos (sub_nonpos.mpr e.le)]
  have p := drop_mem hz ty
  exact ((a.reg z hz).mul (smoothTransition.contDiff.comp_contDiffAt _
    ((contDiffAt_const.mul y).sub contDiffAt_const))).div
    (((r_c hz).mul (show CAt 1 (fun z : Loc => z.1 0) z by unfold CAt; fun_prop)).mul
      ((val_c w d T p).comp (f := drop) z (drop_c hz)))
    (mul_ne_zero (mul_ne_zero (rp hz).ne' x)
      (right_ne_zero_of_mul (val_pos w d ht p).ne'))

lemma patch_r (w : Wild g) (h : Scene c g) (a : Shade c g s)
    (ht : T ≠ 0) (d N) : Rough c (-d) (patch s g d T N) := by
  refine ⟨fun _ hz => patch_c w a ht d N hz, ?_⟩
  intro t u k hu z hz
  rw [patch, a.scl k hu _ hz, patch]
  by_cases ty : tail z = 0
  · simp [(a.ambient z hz ty).self_of_nhds]
  rw [(height_r c).scl k hu _ hz, rscale k.pos, drop_scale z k.pos,
    val_scale w h _ _ (drop_mem hz ty) k hu, rpow_zero, one_smul, one_smul, rpow_neg hu.le]
  have v := k.pos
  dsimp only [scale]
  rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have e (r x a L : ℝ) :
      t*r * (t*x) * (a / t^2 * L) = (r*x*L)*a := by field_simp
  rw [e, div_mul_eq_div_div, div_eq_inv_mul (s z * _ / _)]

lemma patch_nonneg (w : Wild g) (a : Shade c g s) (ht : T ≠ 0)
    (n : 0 < N) (d) (hz : z ∈ phase) : 0 ≤ patch s g d T N z := by
  rw [patch]
  by_cases ty : tail z = 0
  · simp [(a.ambient z hz ty).self_of_nhds]
  rcases le_or_gt (N*T*height z - 1) 0 with j | j
  · simp [smoothTransition.zero_of_nonpos j]
  refine div_nonneg (mul_nonneg (a.pos _ hz) (smoothTransition.nonneg _)) ?_
  have tx : 0 < T * z.1 0 := by
    have q : 0 < N*(T*z.1 0 / r z) := by unfold height at j; rw [mul_div_assoc]; linarith only [j]
    exact (div_pos_iff_of_pos_right (rp hz)).mp (pos_of_mul_pos_right q n.le)
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero ht)
  have p := mul_pos (mul_pos (rp hz) tx) (val_pos w d ht (drop_mem hz ty))
  linear_combination p.le

lemma span_patch (s : Loc → ℝ) (g : Met) (d T N : ℝ) (z) :
    span (patch s g d T N) z =
      s z * smoothTransition (N*T*height z - 1) / val g d T (drop z) := by
  rw [span, patch]
  by_cases x : r z * z.1 0 = 0
  · have y : height z = 0 := by
      rcases mul_eq_zero.mp x with e | e <;> simp [height, e]
    rw [y, smoothTransition.zero_of_nonpos (by linarith only)]
    simp
  rw [← r, ← mul_div_assoc, mul_div_mul_left _ _ x]

-- Derivative of the switched reciprocal: nonnegative (in the transition
-- zone the height derivative helps), positive past the switch.

lemma pos_diff {T N y I vy vI : ℝ} (n : 0 < N) (i : 0 < T*I)
    (j : 0 ≤ T*y → vI < 0)
    (k : 0 ≤ N*T*y → N*T*y ≤ 2 → 0 < vy) :
    let d := (deriv smoothTransition (N*T*y - 1) * (N*T*vy) * I -
        smoothTransition (N*T*y - 1) * vI) / I^2
    0 ≤ d ∧ (2 < N*T*y → 0 < d) := by
  have ip := sq_pos_of_ne_zero (right_ne_zero_of_mul i.ne')
  rcases lt_or_ge (N*T*y) 0 with l | l
  · have e : smoothTransition =ᶠ[𝓝 (N*T*y - 1)] (fun _ => 0) :=
      (gt_mem_nhds (show N*T*y - 1 < 0 by linarith only [l])).mono fun _ h =>
        smoothTransition.zero_of_nonpos h.le
    simp [e.self_of_nhds, e.deriv_eq]
    linarith only [l]
  have v := j (nonneg_of_mul_nonneg_right (by rwa [← mul_assoc]) n)
  rcases lt_or_ge 2 (N*T*y) with r | r
  · have e : smoothTransition =ᶠ[𝓝 (N*T*y - 1)] (fun _ => 1) :=
      (lt_mem_nhds (show 1 < N*T*y - 1 by linarith only [r])).mono fun _ h =>
        smoothTransition.one_of_one_le h.le
    have b := div_pos (neg_pos.mpr v) ip
    rw [e.self_of_nhds, e.deriv_eq, deriv_const, zero_mul, zero_mul, one_mul, zero_sub]
    exact ⟨b.le, fun _ => b⟩
  refine ⟨div_nonneg (sub_nonneg.mpr ?_) ip.le, fun m => (r.not_gt m).elim⟩
  apply le_trans (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) v.le)
  rw [mul_assoc, show N*T*vy*I = N*vy*(T*I) by ring]
  exact mul_nonneg smoothTransition.monotone.deriv_nonneg
    (mul_pos (mul_pos n (k l r)) i).le

lemma H_der {f : Loc → ℝ} (g) (h : CAt 1 f z) :
    HasDerivAt (fun t => f (line g z t)) (H g f z) 0 :=
  (h.diff le_rfl).along_path (der_line g z) (by simp)

lemma val_line (w : Wild g) (h : Scene c g) (hz : z ∈ tip c g) (L : Loss g d T) :
    ∃ v, HasDerivAt (fun t => val g d T (drop (line g z t))) v 0 ∧
      (0 ≤ T * height z → v < 0) := by
  have ph := belt_ph hz.1
  have dp := drop_mem ph (tail_ne h ph hz.2)
  refine ⟨_, ((val_c w d T dp).diff le_rfl).along_path
    (der_drop h ph hz.2) (by simp), fun b => ?_⟩
  rw [map_smul, val_der w _ _ dp, smul_eq_mul]
  apply mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hz.2.vel_pos ph (h.temp _ ph.1)))
  apply sub_neg.mpr
  refine L.less _ dp ?_
  change 0 ≤ T * z.1 0
  rw [height, ← mul_div_assoc, le_div_iff₀ (rp ph), zero_mul] at b
  exact b

structure Form (c : Cad) (d : ℝ) (f : Loc → ℝ) : Prop extends Rough c (-d) f where
  even (z : Loc) : f (rev z) = f z
  nn (z : Loc) : z ∈ phase → 0 ≤ f z

def sym (f : Loc → ℝ) (z : Loc) := f z + f (rev z)

lemma sym_patch (w : Wild g) (h : Scene c g) (a : Shade c g s)
    (l : Loss g d T) (n : 0 < N) :
    Form c d (sym (patch s g d T N)) := by
  have r := patch_r w h a l.ne d N
  refine ⟨⟨?_, ?_⟩, fun z => by simp [sym, add_comm], fun z hz =>
    add_nonneg (patch_nonneg w a l.ne n d hz) (patch_nonneg w a l.ne n d (phase_rev hz))⟩
  · intro z hz
    exact (r.reg z hz).add ((r.reg _ (phase_rev hz)).comp z (by unfold rev; fun_prop))
  · intro t u ht hu z hz
    rw [sym, sym, rev_scale, r.scl ht hu _ hz, r.scl ht hu _ (phase_rev hz), smul_add]

def rise (g : Met) (f : Loc → ℝ) (z : Loc) := H g (span f) z

lemma patch_rise (w : Wild g) (h : Scene c g) (a : Shade c g s)
    (l : Loss g d T) (n : 0 < N) (hz : z ∈ tip c g)
    (k : 0 ≤ N*T*height z → N*T*height z ≤ 2 → 0 < H g height z) :
    0 ≤ rise g (sym (patch s g d T N)) z ∧
      (2 < N*T*height z → 0 < rise g (sym (patch s g d T N)) z) := by
  have ph := belt_ph hz.1
  have p := val_pos w d l.ne (drop_mem ph (tail_ne h ph hz.2))
  obtain ⟨v, dv, bv⟩ := val_line w h hz l
  have dy := H_der g ((height_r c).reg _ ph)
  have b := (((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    _).hasDerivAt.comp 0 ((dy.const_mul (N*T)).sub_const 1)).div dv
      (by simpa using right_ne_zero_of_mul p.ne')
  have r := H_der g (span_reg ph ((sym_patch w h a l n).reg z ph))
  have t : Tendsto (line g z) (𝓝 0) (𝓝 z) := by simpa using (der_line g z).continuousAt.tendsto
  have eq := r.unique (b.congr_of_eventuallyEq ((t.eventually (a.cone z hz)).mono (by
    intro u hu
    have nil : patch s g d T N (rev (line g z u)) = 0 := by simp [patch, hu.2]
    dsimp only [span, sym]
    rw [nil, add_zero]
    change span _ _ = _
    rw [span_patch, hu.1, one_mul]
    rfl)))
  unfold rise
  rw [eq]
  simp only [Function.comp_apply, line_zero]
  exact pos_diff n p bv k

/-! ## Launch and assembly -/

def seed (d : ℝ) (z : Loc) := len z.2 ^ (-d)

lemma seed_pos (d) (hz : z ∈ phase) : 0 < seed d z :=
  rpow_pos_of_pos (len_pos.mpr hz.2) _

lemma seed_form (c d) : Form c d (seed d) where
  reg _ hz := freq_reg _ _ hz
  scl _ hu z _ := by simp [seed, scale, abs_of_pos hu, mul_rpow hu.le (len_nonneg _)]
  even z := by simp [seed, rev]
  nn _ hz := (seed_pos d hz).le

lemma launch (h : Scene c g) (hz : z ∈ tip c g) (d) (e : height z = 0) :
    0 < H g height z ∧ 0 < rise g (seed d) z := by
  have ph := belt_ph hz.1
  have y : z.1 0 = 0 := by rwa [height, div_eq_zero_iff, or_iff_left (rp ph).ne'] at e
  have dx : HasDerivAt (fun t => (line g z t).1 0) ((ham g z).1 0) 0 :=
    ((ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _
      (der_line g z).fst
  have x : 0 < (ham g z).1 0 :=
    mul_pos (rp ph) (mul_pos (by norm_num) (hz.2.vel_pos ph (h.temp _ ph.1)))
  have dr := r_line g ph
  constructor
  · rw [(H_der g ((height_r c).reg _ ph)).unique
      (dx.div dr (by simpa using (rp ph).ne'))]
    simpa [y] using div_pos (mul_pos x (rp ph)) (pow_pos (rp ph) 2)
  · have s := (seed_form c d).reg z ph
    rw [rise, (H_der g (span_reg ph s)).unique ((dr.mul dx).mul (H_der g s))]
    simpa [y] using mul_pos (mul_pos (rp ph) x) (seed_pos d ph)

lemma Hcont (h : Scene c g) {f} (hz : z ∈ phase) (a : CAt 1 f z) :
    ContinuousAt (H g f) z :=
  (a.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply (h.ham_cont hz)

lemma rise_cont (h : Scene c g) {f} (b : Form c d f) (hz : z ∈ tip c g) :
    ContinuousAt (rise g f) z :=
  Hcont h (belt_ph hz.1) (span_reg (belt_ph hz.1) (b.reg z (belt_ph hz.1)))

-- Switch within a narrow strip where height and seed are increasing.

lemma width (h : Scene c g) (d : ℝ) (t : 0 < T) :
    ∃ N : ℝ, 0 < N ∧ ∀ z ∈ tip c g, |N*T*height z| ≤ 2 →
      0 < H g height z ∧ 0 < rise g (seed d) z := by
  have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ tip c g, |height z| ≤ δ →
      0 < H g height z ∧ 0 < rise g (seed d) z := by
    apply h.compact_tip.eventually_forall_of_forall_eventually
    intro z hz
    have ph := belt_ph hz.1
    have a := (height_r c).reg z ph
    have u : Tendsto Prod.snd (𝓝 ((0 : ℝ), z)) (𝓝 z) := continuousAt_snd
    by_cases y : height z = 0
    · have e := launch h hz d y
      exact (u.eventually (((Hcont h ph a).eventually (lt_mem_nhds e.1)).and
        ((rise_cont h (seed_form c d) hz).eventually (lt_mem_nhds e.2)))).mono fun _ p _ => p
    · exact (continuousAt_fst.eventually_lt (a.continuousAt.abs.tendsto.comp u)
        (abs_pos.mpr y)).mono fun _ p m => (p.not_ge m).elim
  obtain ⟨δ, p, q⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨2/δ/T, by positivity, fun z hz v => q z hz ?_⟩
  rw [div_mul_cancel₀ _ t.ne', abs_mul, abs_of_pos (show 0 < 2/δ by positivity)] at v
  exact le_of_mul_le_mul_left (by rwa [div_mul_cancel₀ _ p.ne']) (show 0 < 2/δ by positivity)

lemma add_form {f j} (a : Form c d f) (b : Form c d j) {m} (p : 0 ≤ m) :
    Form c d (fun z => f z + m * j z) where
  reg _ hz := (a.reg _ hz).add (contDiffAt_const.mul (b.reg _ hz))
  scl ht hu z hz := by rw [a.scl ht hu _ hz, b.scl ht hu _ hz]; simp only [smul_eq_mul]; ring
  even z := by rw [a.even, b.even]
  nn z hz := add_nonneg (a.nn z hz) (mul_nonneg p (b.nn z hz))

lemma rise_mix {f j} (g) (hz : z ∈ phase) (a : CAt 1 f z) (b : CAt 1 j z) (r s : ℝ) :
    rise g (r • f + s • j) z = r * rise g f z + s * rise g j z := by
  apply (H_der g (span_reg hz ((contDiffAt_const.smul a).add
    (contDiffAt_const.smul b)))).unique
  refine (((H_der g (span_reg hz a)).const_mul r).add
    ((H_der g (span_reg hz b)).const_mul s)).congr_of_eventuallyEq
    (.of_forall fun _ => ?_)
  simp [span]; ring

lemma rise_add {f j} (a : Form c d f) (b : Form c d j)
    (m) (g) (hz : z ∈ phase) :
    rise g (fun z => f z + m * j z) z = rise g f z + m * rise g j z := by
  simpa only [one_smul, one_mul] using! rise_mix g hz (a.reg z hz) (b.reg z hz) 1 m

-- Combine the two corrections. Its span derivative and that of the seed
-- together cover all of tip; multiplying by a large constant will suffice.

lemma gain (w : Wild g) (h : Scene c g) (tp : 0 < T)
    (l : Loss g d T) (r : Loss g d (-T)) :
    ∃ f, Form c d f ∧ ∀ z ∈ tip c g,
      0 ≤ rise g f z ∧ (0 < rise g (seed d) z ∨ 0 < rise g f z) := by
  obtain ⟨s, a⟩ := shade h
  obtain ⟨N, n, b⟩ := width h d tp
  have u := sym_patch w h a l n
  have v := sym_patch w h a r n
  refine ⟨_, add_form u v zero_le_one, fun z hz => ?_⟩
  have x := patch_rise w h a l n hz (fun i j => (b z hz (by rwa [abs_of_nonneg i])).1)
  have y := patch_rise w h a r n hz (fun i j =>
    (b z hz (abs_le.mpr ⟨by linarith only [i, j], by linarith only [i, j]⟩)).1)
  rw [rise_add u v 1 g (belt_ph hz.1), one_mul]
  refine ⟨add_nonneg x.1 y.1, ?_⟩
  rcases lt_or_ge 2 (N*T*height z) with i | i
  · exact .inr (add_pos_of_pos_of_nonneg (x.2 i) y.1)
  rcases lt_or_ge 2 (N*(-T)*height z) with j | j
  · exact .inr (add_pos_of_nonneg_of_pos x.1 (y.2 j))
  exact .inl (b z hz (abs_le.mpr ⟨by linarith only [j], i⟩)).2

end Flee

open Flee in
theorem escape {n : ℕ} {c : Cad} {g : Met} (h : Scene c g)
    (hg : Gear.Has c.k 20 g) (hd : Damps n g) (d : ℝ)
    (d0 : 0 ≤ d) (db : d ≤ 2 * n + 1) :
    ∃ f, Rough c (-d) f ∧ (∀ z, f (rev z) = f z) ∧ Esc c g f := by
  obtain ⟨_, B⟩ := Base.exists c.pos hg h.temp
  obtain ⟨_, tp, l, r⟩ := losses B hd d0 db
  obtain ⟨j, b, e⟩ := gain (B.wild (by norm_num)) h tp l r
  have a := seed_form c d
  obtain ⟨m, p, u⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (large_coeff h.compact_tip (rise g (seed d)) (rise g j) (fun z hz =>
      ⟨rise_cont h a hz, rise_cont h b hz, e z hz⟩))).exists
  have f := add_form a b p
  refine ⟨_, f.toRough, f.even, fun z hz => add_pos_of_pos_of_nonneg (seed_pos d (belt_ph hz))
    (mul_nonneg p (b.nn z (belt_ph hz))), ?_⟩
  exact fun z hz => (u z hz).trans_eq (rise_add a b m g (belt_ph hz.1)).symm

/-! ## Parameter selection -/

section Selection

variable {Y : Type} [MetricSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped NNReal

/-- Locally represented through a Lipschitz parameter and jointly smooth function.
Used to retain local-Lipschitz dependence in all phase derivatives, even after
taking nonlinear expressions. -/
def Face (p : Y → Loc → E) : Prop :=
  ∀ y, ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (l : Y → P) (q : P → Loc → E) (K : ℝ≥0), ∃ U ∈ 𝓝 y,
      LipschitzOnWith K l U ∧
      (∀ z ∈ phase, CAt ⊤ (Function.uncurry q) (l y, z)) ∧
      ∀ x ∈ U, p x = q (l x)

variable {p : Y → Loc → E}

lemma Face.post (a : Face p) (f : E → F) (hf : ∀ y z, z ∈ phase → CAt ⊤ f (p y z)) :
    Face (fun y z => f (p y z)) := by
  intro y
  obtain ⟨P, _, _, l, q, K, U, u, k, r, e⟩ := a y
  refine ⟨P, inferInstance, inferInstance, l, fun x z => f (q x z), K, U, u, k, ?_, ?_⟩
  · intro z hz
    have d := hf y z hz
    rw [e y (mem_of_mem_nhds u)] at d
    exact d.comp (f := Function.uncurry q) _ (r z hz)
  · intro x hx; simp only [e x hx]

lemma Face.pair {f : Y → Loc → F} (a : Face p) (b : Face f) :
    Face (fun y z => (p y z, f y z)) := by
  intro y
  obtain ⟨P, _, _, l, q, K, U, u, k, r, e⟩ := a y
  obtain ⟨P', _, _, l', q', K', U', u', k', r', e'⟩ := b y
  refine ⟨P × P', inferInstance, inferInstance, fun x => (l x, l' x),
    fun x z => (q x.1 z, q' x.2 z), _, _, inter_mem u u',
    (k.mono Set.inter_subset_left).prodMk (k'.mono Set.inter_subset_right), ?_, ?_⟩
  · intro z hz
    exact ((r z hz).comp (f := fun x => (x.1.1, x.2)) ((l y, l' y), z) (by fun_prop)).prodMk
      ((r' z hz).comp (f := fun x => (x.1.2, x.2)) ((l y, l' y), z) (by fun_prop))
  · intro x hx; simp only [e x hx.1, e' x hx.2]

lemma uncurry_der {q : E → Loc → F} {x z} {k l : ℕ∞}
    (r : CAt k (Function.uncurry q) (x, z)) (h : l + 1 ≤ k) :
    CAt l (fun p => fderiv ℝ (q p.1) p.2) (x, z) := by
  let q' := fun p : E × Loc => q p.1
  have c : CAt k (Function.uncurry q') ((x, z), z) :=
    r.comp (f := fun x : (E × Loc) × Loc => (x.1.1, x.2)) ((x, z), z) (by fun_prop)
  exact c.fderiv (g := Prod.snd) contDiffAt_snd (by exact_mod_cast h)

lemma Face.partial (a : Face p) (i : Fin 4 ⊕ Fin 4) :
    Face (fun y => pd i (p y)) := by
  intro y
  obtain ⟨P, _, _, l, q, K, U, u, k, r, e⟩ := a y
  refine ⟨P, inferInstance, inferInstance, l, fun x => pd i (q x), K, U, u, k, ?_,
    fun x hx => by simp only [e x hx]⟩
  intro z hz
  exact (uncurry_der (r z hz) le_top).clm_apply contDiffAt_const

lemma Face.lip (a : Face p) : ParamLip p := by
  intro y z hz w
  have j : Face (fun x => pds w (p x)) := by
    induction w with
    | nil => exact a
    | cons i w ih => exact ih.partial i
  obtain ⟨P, _, _, l, q, K, U, u, k, r, e⟩ := j y
  obtain ⟨L, V, v, h⟩ := ((r z hz).lower (l := 1) le_top).exists_lipschitzOnWith
  have c := k.continuousOn.continuousAt u
  have ev : ∀ᶠ p in 𝓝 (y, z), p.1 ∈ U ∧ (l p.1, p.2) ∈ V :=
    Eventually.and ((show ContinuousAt Prod.fst (y, z) from continuousAt_fst) u)
      (((c.comp (f := Prod.fst) (x := (y, z)) continuousAt_fst).prodMk continuousAt_snd) v)
  obtain ⟨δ, pos, t⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨δ, L*K, pos, fun s r x hs hr hx => ?_⟩
  have g {s} (hs : dist s y < δ) : s ∈ U ∧ (l s, x) ∈ V :=
    @t (s, x) (by simpa [Metric.mem_ball, Prod.dist_eq] using And.intro hs hx)
  dsimp only at e
  rw [e _ (g hs).1, e _ (g hr).1, ← dist_eq_norm, mul_assoc]
  refine (h.dist_le_mul _ (g hs).2 _ (g hr).2).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  simpa [Prod.dist_eq] using k.dist_le_mul s (g hs).1 r (g hr).1

lemma Face.jet (a : Face p) {y : ℋ Y} {z : ℋ Loc} {y₀ z₀}
    (hy : Cv y y₀) (hz : Cv z z₀) (ph : z₀ ∈ phase) :
    CvJet 2 (p y) z (p y₀) z₀ := by
  obtain ⟨P, _, _, l, q, K, U, u, k, r, e⟩ := a y₀
  have j := ((CvJet.const (k := 2) (hy.post (k.continuousOn.continuousAt u))).prodMk
    (CvJet.id hz)).smooth ((r z₀ ph).lower le_top)
  apply j.congr
  · exact (hy.eventually (show ∀ᶠ x in 𝓝 y₀, x ∈ U from u)).mono fun _ h =>
      Eventually.of_forall (congrFun (e _ h))
  · exact Eventually.of_forall (congrFun (e _ (mem_of_mem_nhds u)))

-- Select by locally finite Lipschitz partition, for use three times.

lemma select (good : Y → Set (Loc → E))
    (locality : ∀ y, ∃ f, COn ⊤ f phase ∧ ∀ᶠ x in 𝓝 y, f ∈ good x)
    (convex : ∀ y, Convex ℝ (good y)) :
    ∃ p, Face p ∧ ∀ y, p y ∈ good y := by
  choose f reg ok using locality
  obtain ⟨w, t⟩ := exists_tiles (U := fun y => {x | f y ∈ good x}) ok
  let p := fun y => ∑ᶠ i, w i y • f i
  have e (S : Finset Y) (x) (h : ∀ i ∉ S, w i x = 0) :
      p x = ∑ i ∈ S, w i x • f i :=
    finsum_eq_sum_of_support_subset _ (fun i hi =>
      by_contradiction fun hn => hi (by simp [h i hn]))
  refine ⟨p, fun y => ?_, fun y => ?_⟩
  · obtain ⟨S, U, u, K, k, _, a, b⟩ := t y
    let l := fun x (i : ↥S) => w i x
    have kl : LipschitzOnWith ⟨K, k.le⟩ l U := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (dist_pi_le_iff (by positivity)).mpr fun i => b x hx y hy i
    refine ⟨↥S → ℝ, inferInstance, inferInstance, l,
      fun v z => ∑ i : ↥S, v i • f i z, _, U, u, kl, ?_, ?_⟩
    · intro z hz
      unfold CAt Function.uncurry
      apply ContDiffAt.sum
      intro i _
      exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun p => p.1 i) (l y, z) by fun_prop).smul
        ((reg i z hz).comp (f := Prod.snd) (l y, z) contDiffAt_snd)
    · intro x hx
      rw [e S x (a x hx).2.2, ← Finset.sum_attach]
      funext z; rw [Finset.sum_apply]
      rfl
  · obtain ⟨S, U, u, K, _, sub, a, _⟩ := t y
    obtain ⟨i, j, k⟩ := a y (mem_of_mem_nhds u)
    rw [e S y k]
    exact (convex y).sum_mem (fun z _ => i z) j (fun z hz => sub z hz (mem_of_mem_nhds u))

-- Regularity we actually need of the input families. The lemma `family`
-- at the bottom verifies it.

structure Family (c : Cad) (g : Y → Met) : Prop where
  scene (y) : Scene c (g y)
  jet {y : ℋ Y} {x : ℋ (X 4)} {y₀ x₀} : Cv y y₀ → Cv x x₀ → x₀ ≠ 0 →
    CvJet 2 (g y) x (g y₀) x₀

variable {c : Cad} {g : Y → Met}

namespace Family

lemma vel_cont (h : Family c g) (y) {z} (hz : z ∈ phase) :
    ContinuousAt (fun p => vel (g p.1) p.2) (y, z) := by
  have a : ContinuousAt (fun p => g p.1 p.2.1) (y, z) := by
    apply tendsto_of_follows
    intro p hp
    change Cv p (y, z) at hp
    exact (h.jet (hp.post continuousAt_fst)
      (hp.post (f := fun p => p.2.1) (by fun_prop)) hz.1).val
  have b := (Mat.continuousAt_inv ((h.scene y).temp _ hz.1).isMetric.det).comp_of_eq a rfl
  exact Mat.smooth_mv.continuous.continuousAt.comp
    (f := fun p : Y × Loc => ((g p.1 p.2.1).inv, p.2.2))
    (b.prodMk continuousAt_snd.snd)

lemma ham_cont (h : Family c g) (y) {z} (hz : z ∈ phase) :
    ContinuousAt (fun p => ham (g p.1) p.2) (y, z) := by
  refine CoatProof.ham_cont (y := (y, z)) (g := fun p => g p.1) (z := Prod.snd)
    hz continuousAt_snd (h.vel_cont y hz) (fun i => ?_)
  apply tendsto_of_follows
  intro p hp
  change Cv p (y, z) at hp
  exact ((h.jet (hp.post continuousAt_fst)
    (hp.post (f := fun p => p.2.1) (by fun_prop)) hz.1).pd (l := 1) i le_rfl).val

-- Stability of strict constraints on moving tip, with simultaneous
-- variation of smoothing parameter.

lemma on_tip (h : Family c g) {P : ℝ × Y → Loc → Prop} {y : ℝ × Y}
    (a : ∀ z ∈ tip c (g y.2), ∀ᶠ p in 𝓝 (y, z), P p.1 p.2) :
    ∀ᶠ x in 𝓝 y, ∀ z ∈ tip c (g x.2), P x z := by
  suffices ∀ᶠ x in 𝓝 y, ∀ z ∈ belt c, Cone (g x.2) z → P x z from
    this.mono fun _ e z hz => e z hz.1 hz.2
  apply (compact_belt c).eventually_forall_of_forall_eventually
  intro z hz
  by_cases j : Cone (g y.2) z
  · exact (a z ⟨hz, j⟩).mono fun _ e _ => e
  have c := cone_cont (z := Prod.snd) (f := fun p => g p.1)
    continuousAt_snd (h.vel_cont y.2 (belt_ph hz))
  have w := (c.eventually (closed_frontSet.isOpen_compl.mem_nhds j))
  have t : Tendsto (fun p => (p.1.2, p.2)) (𝓝 (y, z)) (𝓝 (y.2, z)) :=
    (continuousAt_fst.snd.prodMk continuousAt_snd)
  exact (t.eventually w).mono fun _ e m => (e m).elim

end Family

lemma mix_gt {a b m x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1)
    (hx : m < x) (hy : m < y) : m < a*x + b*y :=
  (convex_Ioi m) hx hy ha hb e

lemma Fine.mix {m : ℝ} {p q : Loc → E} (f : Fine c m p) (g : Fine c m q)
    (a b : ℝ) : Fine c m (a • p + b • q) :=
  (f.smul a).add (g.smul b)

lemma now {P : ℝ × Y → Prop} {y} (h : ∀ᶠ p in 𝓝 (0, y), P p) :
    ∃ t, t ≠ 0 ∧ ∀ᶠ x in 𝓝 y, P (t, x) := by
  rw [nhds_prod_eq] at h
  exact ((show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).and
    (h.curry.filter_mono nhdsWithin_le_nhds)).exists

lemma select_sign (h : Family c g) :
    ∃ p : Y → Loc → ℝ, Face p ∧ ∀ y, Fine c 0 (p y) ∧
      (∀ z, p y (rev z) = -p y z) ∧ ∀ z ∈ tip c (g y), 1 < p y z := by
  refine select (fun y => {f | Fine c 0 f ∧
    (∀ z, f (rev z) = -f z) ∧ ∀ z ∈ tip c (g y), 1 < f z}) ?_ ?_
  · intro y
    obtain ⟨f, hf, o, pos, _⟩ := Flee.signal (h.scene y)
    obtain ⟨l, a, b⟩ := hf.smooth_parity (-1) (by norm_num) (fun z _ => by simp [o])
    have p : ∀ᶠ x in 𝓝 (0, y), ∀ z ∈ tip c (g x.2), 1 < l x.1 z := by
      apply h.on_tip (P := fun x z => 1 < l x.1 z)
      intro z hz
      have ph := belt_ph hz.1
      have u : 1 < l 0 z := by rw [a.init z ph]; linarith only [pos z hz]
      exact ((continuousAt_fst (p := (((0 : ℝ), y), z))).fst.prodMk continuousAt_snd).eventually
        ((a.reg 0 z ph).continuousAt.eventually (lt_mem_nhds u))
    obtain ⟨t, ht, e⟩ := now p
    exact ⟨_, (a.fine ht).reg, e.mono fun _ j => ⟨a.fine ht, by simp [b], j⟩⟩
  · rintro y f ⟨hf, u, v⟩ q ⟨hq, u', v'⟩ a b ha hb e
    exact ⟨hf.mix hq _ _, fun z => by simp [u, u', add_comm], fun z hz =>
      mix_gt ha hb e (v z hz) (v' z hz)⟩

lemma select_escape {n : ℕ} (h : Family c g)
    (hg : ∀ y, Gear.Has c.k 20 (g y)) (hd : ∀ y, Damps n (g y)) (d : ℝ)
    (d0 : 0 ≤ d) (db : d ≤ 2 * n + 1) :
    ∃ p, Face p ∧ ∀ y, Fine c (-d) (p y) ∧
      (∀ z, p y (rev z) = p y z) ∧ Esc c (g y) (p y) := by
  refine select (fun y => {f | Fine c (-d) f ∧
    (∀ z, f (rev z) = f z) ∧ Esc c (g y) f}) ?_ ?_
  · intro y
    obtain ⟨f, hf, e, r⟩ := escape (h.scene y) (hg y) (hd y) d d0 db
    obtain ⟨l, a, b⟩ := hf.smooth_even (fun z _ => e z)
    have p : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ belt c, 0 < l t z := by
      apply (compact_belt c).eventually_forall_of_forall_eventually
      intro z hz
      have pos : 0 < l 0 z := by rw [a.init _ (belt_ph hz)]; exact r.pos z hz
      exact (a.reg 0 _ (belt_ph hz)).continuousAt.eventually (lt_mem_nhds pos)
    have q : ∀ᶠ x in 𝓝 (0, y), ∀ z ∈ tip c (g x.2), 0 < H (g x.2) (span (l x.1)) z := by
      apply h.on_tip (P := fun x z => 0 < H (g x.2) (span (l x.1)) z)
      intro z hz
      have ph := belt_ph hz.1
      have v : span (l 0) =ᶠ[𝓝 z] span f :=
        (isOpen_phase.eventually_mem ph).mono fun _ hw => by rw [span, span, a.init _ hw]
      have pos : 0 < H (g y) (span (l 0)) z := by rw [H, v.fderiv_eq]; exact r.rise z hz
      have c : CAt 1 (Function.uncurry (fun t => span (l t))) (0, z) :=
        cat_span (f := fun p => l p.1) ph contDiffAt_snd (a.reg 0 z ph)
      let x := (((0 : ℝ), y), z)
      have fst := continuousAt_fst (p := x)
      have d := (uncurry_der c (l := 0) le_rfl).continuousAt.comp
        (x := x) (f := fun p : (ℝ × Y) × Loc => (p.1.1, p.2)) (fst.fst.prodMk continuousAt_snd)
      have k := (h.ham_cont y ph).comp (x := x) (f := fun p : (ℝ × Y) × Loc => (p.1.2, p.2))
        (fst.snd.prodMk continuousAt_snd)
      exact (d.clm_apply k).eventually (lt_mem_nhds pos)
    obtain ⟨t, ht, k⟩ := now (q.and (continuousAt_fst.eventually p))
    exact ⟨_, (a.fine ht).reg, k.mono fun _ j => ⟨a.fine ht, b t, j.2, j.1⟩⟩
  · rintro y f ⟨hf, u, v⟩ q ⟨hq, u', v'⟩ a b ha hb e
    have k := hf.mix hq a b
    refine ⟨k, fun z => by simp [u, u'], fun z hz =>
      mix_gt ha hb e (v.pos z hz) (v'.pos z hz), fun z hz => ?_⟩
    have ph := belt_ph hz.1
    exact (mix_gt ha hb e (v.rise z hz) (v'.rise z hz)).trans_eq
      (Flee.rise_mix (g y) ph (hf.rough.reg z ph) (hq.rough.reg z ph) a b).symm

/-! ## Scalar part of the prescription -/

structure Bare where
  b : Loc → ℝ
  S : ℝ → Loc → ℝ

def Bare.use (p : Bare) (A : Loc → Staff) : Coat := (p.b, A, p.S)

-- Single-background scalar constraints.

structure Bare.Ready (c : Cad) (g : Met) (I : Set ℝ) (p : Bare) : Prop where
  bFine : Fine c (-1) p.b
  sFine (s) : s ∈ I → Fine c (2*s) (p.S s)
  tick ⦃t⦄ : Tick c t → ∀ s x ξ, p.S s (t • x, ξ) = p.S s (x, ξ)
  odd (z) : p.b (rev z) = -p.b z
  even (s z) : p.S s (rev z) = p.S s z
  zero : ∀ z ∈ phase, p.S 0 z = 1
  pos (s) : s ∈ I → ∀ z ∈ phase, 0 < p.S s z
  nz : ∀ z ∈ belt c, q g z = 0 → p.b z ≠ 0
  rise (s) : s ∈ I → ∀ z ∈ belt c, q g z = 0 →
    0 < H g (fun w => len w.1 ^ 2 * (p.use 0).a w / p.S s w) z

structure Pattern (c : Cad) (g : Y → Met) (I : Set ℝ) (p : Y → Bare) : Prop where
  ready (y) : Bare.Ready c (g y) I (p y)
  bFace : Face (fun y => (p y).b)
  sFace (s) : s ∈ I → Face (fun y => (p y).S s)

def clip (x : ℝ) := Real.smoothTransition x - Real.smoothTransition (-x)

lemma clip_odd (x) : clip (-x) = -clip x := by simp [clip]
lemma clip_hi {x} (h : 1 < x) : clip x = 1 := by
  rw [clip, Real.smoothTransition.one_of_one_le h.le,
    Real.smoothTransition.zero_of_nonpos (by linarith only [h]), sub_zero]
lemma clip_c (x) : CAt ⊤ clip x :=
  Real.smoothTransition.contDiff.contDiffAt.sub
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt)

-- Allocate the escape symbols v_s simultaneously by dividing v₀.
-- ρ clamps the degree parameter for unrequested orders.

def make (f : Loc → ℝ) (v : ℝ → Loc → ℝ) : Bare where
  b z := clip (f z) * v 0 z
  S s z := v 0 z / v s z

lemma ready {g : Met} (I : Set ℝ) (ρ : ℝ → ℝ)
    (h0 : 0 ∈ I) (e : ∀ s ∈ I, ρ s = s)
    {f : Loc → ℝ} {v : ℝ → Loc → ℝ}
    (hf : Fine c 0 f) (o : ∀ z, f (rev z) = -f z)
    (fp : ∀ z ∈ tip c g, 1 < f z)
    (r : ∀ s, Fine c (-(2 * ρ s + 1)) (v s))
    (a : ∀ s z, v s (rev z) = v s z)
    (b : ∀ s, Esc c g (v s)) :
    Bare.Ready c g I (make f v) := by
  have pos s {z} (hz : z ∈ phase) := (b s).pos_phase (r s) hz
  have k : Fine c (-1) (v 0) := by simpa [e _ h0] using r 0
  constructor
  · refine ⟨fun z hz => ((clip_c _).comp z (hf.reg z hz)).mul (k.reg z hz), ?_⟩
    intro t u ht hu z
    simp only [make, hf.scl ht hu, k.scl ht hu, Real.rpow_zero, one_smul, mul_smul_comm]
  · intro s hs
    refine ⟨fun z hz => (k.reg z hz).div ((r s).reg z hz) (pos s hz).ne', ?_⟩
    intro t u ht hu z
    simp only [make, k.scl ht hu, (r s).scl ht hu, e _ hs, smul_eq_mul]
    rw [mul_div_mul_comm, ← Real.rpow_sub hu, show (-1 : ℝ) - -(2*s+1) = 2*s by ring]
  · intro t ht s x ξ; simp only [make, k.ticked ht, (r s).ticked ht]
  · intro z; simp [make, o, a, clip_odd]
  · intro s z; simp [make, a]
  · exact fun z hz => div_self (pos 0 hz).ne'
  · exact fun s _ z hz => div_pos (pos 0 hz) (pos s hz)
  · intro z hz eq
    refine mul_ne_zero ?_ (pos 0 (belt_ph hz)).ne'
    rcases cone_or eq with l | l
    · rw [clip_hi (fp z ⟨hz, l⟩)]
      norm_num
    · rw [← neg_ne_zero, ← clip_odd, ← o,
        clip_hi (fp _ ⟨belt_rev hz, l⟩)]
      norm_num
  · intro s _ z hz eq
    -- On the future cone the escape inequality gives what we want
    -- directly; extend by parity.
    let p := make f v
    let F := fun w => len w.1 ^ 2 * (p.use 0).a w / p.S s w
    have odd w : F (rev w) = -F w := by
      dsimp only [F, Coat.a, Coat.b, Bare.use, p, make]; rw [o, clip_odd, a, a]
      simp [rev, neg_div]
    have posH z (hz : z ∈ tip c g) : DifferentiableAt ℝ F z ∧ 0 < H g F z := by
      have ph := belt_ph hz.1
      have E : F =ᶠ[𝓝 z] span (v s) := by
        filter_upwards [isOpen_phase.eventually_mem ph,
          (hf.reg z ph).continuousAt.eventually (lt_mem_nhds (fp z hz))] with w hw h
        have l := len_pos.mpr hw.1
        have v0 := pos 0 hw
        dsimp only [F, Coat.a, Bare.use, p, make, Coat.b, span]
        rw [clip_hi h]
        field_simp
      refine ⟨((span_reg ph ((r s).reg _ ph)).diff le_top).congr_of_eventuallyEq E, ?_⟩
      rw [H, E.fderiv_eq]; exact (b s).rise z hz
    rcases cone_or eq with j | j
    · exact (posH z ⟨hz, j⟩).2
    · obtain ⟨d, h⟩ := posH _ ⟨belt_rev hz, j⟩
      rw [H_rev g odd d] at h
      exact h

lemma pattern {n : ℕ} (h : Family c g)
    (hg : ∀ y, Gear.Has c.k 20 (g y)) (hd : ∀ y, Damps n (g y))
    (I : Set ℝ) (h0 : 0 ∈ I) (hi : I ⊆ Set.Icc 0 n) :
    ∃ p, Pattern c g I p := by
  classical
  let ρ s := if s ∈ I then s else (0 : ℝ)
  have r s : ρ s ∈ Set.Icc 0 (n : ℝ) := hi (by unfold ρ; split <;> assumption)
  obtain ⟨f, ff, hf⟩ := select_sign h
  choose v fv hv using fun s => select_escape h hg hd (2*ρ s+1)
    (by linarith only [(r s).1]) (by linarith only [(r s).2])
  refine ⟨fun y => make (f y) (fun s => v s y), ?_, ?_, ?_⟩
  · intro y
    exact ready I ρ h0 (by simp +contextual [ρ])
      (hf y).1 (hf y).2.1 (hf y).2.2
      (fun s => (hv s y).1) (fun s => (hv s y).2.1) (fun s => (hv s y).2.2)
  · exact ((ff.post clip (fun _ _ _ => clip_c _)).pair (fv 0)).post
      (fun x => x.1*x.2) (fun _ _ _ => contDiffAt_fst.mul contDiffAt_snd)
  · intro s _
    exact ((fv 0).pair (fv s)).post (fun x => x.1 / x.2)
      (fun y z hz => contDiffAt_fst.div contDiffAt_snd
        ((hv s y).2.2.pos_phase (hv s y).1 hz).ne')

end Selection

/-! ## Adding a positive lift -/

-- Hard linear constraints on the lift (impose evenness separately).

def neutral : Submodule ℝ Staff where
  carrier := {A | Commutes A ∧ ∀ i j, star (A i j) = A i j}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => star_zero _⟩
  add_mem' := by
    rintro A B ⟨a, b⟩ ⟨x, y⟩
    exact ⟨fun i j => by simp [a i j, x i j], fun i j => by
      rw [Matrix.add_apply, star_add, b, y]⟩
  smul_mem' := by
    rintro c A ⟨a, b⟩
    exact ⟨fun i j => by simp [a i j],
      fun i j => by rw [Matrix.smul_apply, star_smul, b, star_trivial]⟩

lemma neutral_proj : ∃ P : Staff →L[ℝ] Staff,
    (∀ A, P A ∈ neutral) ∧ ∀ A ∈ neutral, P A = A := by
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl neutral
  exact ⟨(neutral.projection L hL).toContinuousLinearMap,
    Submodule.projection_apply_mem hL,
    fun _ => Submodule.projection_apply_of_mem_left hL⟩

def arena (c : Cad) := belt c ×ˢ Metric.sphere (0 : Vec) 1

lemma compact_arena (c) : IsCompact (arena c) :=
  (compact_belt c).prod (isCompact_sphere _ _)

/-- Only the value of the lift at the point is needed. -/
def testVal (bg g : Met) (p : Bare) (s : ℝ) (x : Loc × Vec) (A : Staff) : ℝ :=
  qeval x.2 ((p.use (fun _ => A)).target bg g s x.1)

lemma split (bg g : Met) (p : Bare) (s : ℝ) (x : Loc × Vec) (A : Staff) :
    testVal bg g p s x A = testVal bg g p s x 0 +
      p.S s x.1 * qeval x.2 (principal (g x.1.1) x.1.2 * A) := by
  rw [testVal, target_split, map_add, map_smul]; rfl

lemma realized (bg g : Met) (p : Bare) (s : ℝ) (x : Loc × Vec) (A : Loc → Staff) :
    qeval x.2 ((p.use A).target bg g s x.1) = testVal bg g p s x (A x.1) := by
  rw [target_split, map_add, map_smul, split]; rfl

variable {c : Cad} {I : Set ℝ}

-- Success for a lift on the compact arena, for fixed scalar data.
-- Will suffice by covariance (Trial.good).

structure Trial (c : Cad) (I : Set ℝ) (bg g : Met) (p : Bare) (A : Loc → Staff) : Prop where
  fine : Fine c (-2) A
  flip (z) : A (rev z) = A z
  safe (z) : A z ∈ neutral
  testPos (s) : s ∈ I → ∀ x ∈ arena c, 0 < testVal bg g p s x (A x.1)

lemma trial_convex (c I bg g p) : Convex ℝ {A | Trial c I bg g p A} := by
  rintro A ⟨af, ae, as', ap⟩ B ⟨bf, be, bs, bp⟩ a b ha hb e
  refine ⟨af.mix bf a b, fun z => by simp [ae, be],
    fun z => neutral.add_mem (neutral.smul_mem _ (as' z)) (neutral.smul_mem _ (bs z)), ?_⟩
  intro s hs x hx
  refine (mix_gt ha hb e (ap s hs x hx) (bp s hs x hx)).trans_eq ?_
  rw [split bg g p s x (A x.1), split bg g p s x (B x.1), split _ _ _ _ _ ((a • A+b • B) x.1),
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mul_add (principal _ _),
    mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  linear_combination (testVal bg g p s x 0) * e

section
variable {bg g : Met} {p : Bare} {s : ℝ}

def firstLift (g : Met) (z : Loc) := (len z.2 ^ 4)⁻¹ • principal (g z.1) z.2

lemma firstLift_rough (h : Scene c g) : Rough c (-2) (firstLift g) := by
  constructor
  · intro z hz
    have k := (principal_smooth z.2 (h.temp _ hz.1)).lower (show 1 ≤ _ from le_top)
    have a : CAt 1 (fun w : Loc => len w.2) z :=
      (contDiffAt_len hz.2).comp (f := Prod.snd) z contDiffAt_snd
    exact ((a.pow 4).inv (pow_ne_zero _ (len_ne_zero.mpr hz.2))).smul
      (k.comp (f := fun w : Loc => (g w.1, w.2)) z
        ((((h.reg _ hz.1).lower (by decide : (1 : ℕ∞) ≤ 2)).comp
          (f := Prod.fst) z contDiffAt_fst).prodMk contDiffAt_snd))
  · intro t u ht hu z _
    have e : g (t • z.1) = g z.1 := congrFun (h.timed ht) z.1
    simp [firstLift, scale, e, abs_of_pos hu, principal_homo, mul_pow,
      Real.rpow_neg hu.le, smul_smul]
    congr 1; field_simp

lemma firstLift_flip (g) (z) : firstLift g (rev z) = firstLift g z := by
  have n := principal_homo (g z.1) z.2 (-1)
  norm_num at n
  simp [firstLift, rev, n]

lemma firstLift_safe (h : Scene c g) {z} (hz : z ∈ phase) : firstLift g z ∈ neutral :=
  neutral.smul_mem _ ⟨principal_commutes _ (h.temp _ hz.1), principal_real _ _⟩

variable (h : Scene c g) (r : Bare.Ready c g I p)
include h r

lemma kernel_step (hs : s ∈ I) {x} (hx : x ∈ arena c)
    (k : (principal (g x.1.1) x.1.2).mulVec x.2 = 0) :
    0 < testVal bg g p s x 0 := by
  have ph := belt_ph hx.1
  have ba : CAt 1 (p.use 0).a x.1 :=
    ((Flee.height_r c).reg _ ph).mul ((r.bFine.reg _ ph).lower le_top)
  have vn : x.2 ≠ 0 := by
    have e : dist x.2 0 = 1 := hx.2
    intro v; simp [v] at e
  exact kernel_pos bg h.temp (p.use 0) s ph (h.reg _ ph.1)
    (ba.diff le_rfl) (((r.sFine s hs).reg _ ph).diff le_top)
    (r.pos s hs _ ph)
    (fun j => r.rise s hs x.1 hx.1 j.null) vn k

-- Lifting adds a PSD quadratic form (on arena firstLift = principal).
-- Compactness, and positivity already on the kernel, do the rest.

lemma firstLift_large (hs : s ∈ I)
    (cont : ∀ x ∈ arena c, ∀ A : Loc × Vec → Staff, ContinuousAt A x →
      ContinuousAt (fun x => testVal bg g p s x (A x)) x) :
    ∀ᶠ m : ℝ in atTop, ∀ x ∈ arena c, 0 < testVal bg g p s x (m • firstLift g x.1) := by
  let F := fun x => testVal bg g p s x 0
  let G := fun x => testVal bg g p s x (firstLift g x.1) - F x
  have eq x : G x =
      p.S s x.1 * qeval x.2 (principal (g x.1.1) x.1.2 * firstLift g x.1) := by
    unfold G F; rw [split]; ring
  suffices a : ∀ᶠ m in atTop, ∀ x ∈ arena c, 0 < F x + m * G x by
    refine a.mono (fun m v x hx => ?_)
    have b := v x hx
    rw [eq] at b
    rw [split, mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm]
    exact b
  refine large_coeff (compact_arena c) F G (fun x hx => ?_)
  have ph := belt_ph hx.1
  have c0 : ContinuousAt F x := cont x hx _ continuousAt_const
  have cr : ContinuousAt (fun y : Loc × Vec => firstLift g y.1) x :=
    ((firstLift_rough h).reg _ ph).continuousAt.comp (x := x) (f := Prod.fst) continuousAt_fst
  refine ⟨c0, (cont x hx _ cr).sub c0, ?_⟩
  rw [eq, firstLift, hx.1.2, one_pow, inv_one, one_smul,
    qeval_square _ _ (principal_star _ (h.temp _ ph.1))]
  have pos := r.pos s hs _ ph
  refine ⟨mul_nonneg pos.le (size_nonneg _), ?_⟩
  by_cases k : (principal (g x.1.1) x.1.2).mulVec x.2 = 0
  · exact .inl (kernel_step h r hs hx k)
  · have ⟨i, e⟩ := Function.ne_iff.mp k
    exact .inr (mul_pos pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr e) _⟩))

end

section
variable {bg g : Met} {p : Bare} {A : Loc → Staff}

lemma scale_tick (h : p.Ready c g I) (a : Fine c (-2) A) {t} (ht : Tick c t) :
    Coat.scale t (p.use A) = p.use A := by
  exact Prod.ext (funext fun _ => h.bFine.ticked ht ..)
    (Prod.ext (funext fun _ => a.ticked ht _ _) (funext fun _ => funext fun _ => h.tick ht ..))

lemma Trial.style (h : p.Ready c g I) (j : Trial c I bg g p A) :
    Coat.Style c.css c.k I (p.use A) :=
  ⟨h.bFine.conic, j.fine.conic, fun _ hs => (h.sFine _ hs).conic, h.zero,
    fun z _ => h.odd z, fun s _ z _ => h.even s z,
    fun z _ i k => by
      change A (rev z) i k = star (A z i k)
      rw [j.flip]; exact ((j.safe z).2 i k).symm,
    fun z _ => (j.safe z).1⟩

lemma Trial.good (h : p.Ready c g I) (hb : Timed c bg) (hg : Timed c g)
    (j : Trial c I bg g p A) : Coat.Good c.css c.k I bg g (p.use A) := by
  have st := j.style h
  refine ⟨st, h.pos, ?_, ?_⟩
  · intro z hz qz
    obtain ⟨t, u, ht, hu, w⟩ := to_belt c hz
    have q' : q g (scale t u z) = 0 := by
      have e : g (t • z.1) = g z.1 := congrFun (hg ht) z.1
      simp [q, Root.q, scale, e, qz]
    have k := h.nz _ w q'
    rw [h.bFine.scl ht hu] at k
    exact right_ne_zero_of_mul k
  intro s hs z hz v hv
  obtain ⟨t, u, ht, hu, w⟩ := to_belt c hz
  have e := Coat.target_scale (p.use A) bg g s ht.pos (z.1, u • z.2)
  rw [scale_tick h j.fine ht, hb ht, hg ht, st.target_homo _ _ hs hu hz] at e
  have vn := norm_pos_iff.mpr hv
  have x : (scale t u z, ‖v‖⁻¹ • v) ∈ arena c :=
    ⟨w, by simp [norm_smul, vn.ne']⟩
  have pos := j.testPos s hs _ x
  rw [← realized] at pos
  change 0 < qeval (‖v‖⁻¹ • v) ((p.use A).target bg g s (t • z.1, u • z.2)) at pos
  rw [← e, qeval_smul, map_smul, smul_eq_mul] at pos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right pos (by positivity)) (by positivity)

end

section
variable {Y : Type} [MetricSpace Y]
  {bg g : Y → Met} {p : Y → Bare}
  (hb : Family c bg) (hg : Family c g) (hp : Pattern c g I p)
include hb hg hp

lemma test_cv {s} (hs : s ∈ I) {y : ℋ Y} {z : ℋ Loc} {v : ℋ Vec} {A : ℋ Staff}
    {y₀ z₀ v₀ A₀} (hy : Cv y y₀) (hz : Cv z z₀) (hv : Cv v v₀) (ha : Cv A A₀)
    (ph : z₀ ∈ phase) :
    Cv (testVal (bg y) (g y) (p y) s (z, v) A)
      (testVal (bg y₀) (g y₀) (p y₀) s (z₀, v₀) A₀) := by
  have cx := hz.post continuousAt_fst
  have t := Coat.target_cv (pb := (p y).use (fun _ => A))
    (pb₀ := (p y₀).use (fun _ => A₀)) s hz ph.1
    ((hg.scene y₀).temp _ ph.1) ((hb.scene y₀).temp _ ph.1)
    (hg.jet hy cx ph.1) (hb.jet hy cx ph.1)
    (hp.bFace.jet hy hz ph) ha ((hp.sFace s hs).jet hy hz ph)
  exact Cv.post (hv.prodMk_nhds t) continuous_qeval.continuousAt

lemma test_cont {s} (hs : s ∈ I) {Z : Type} [MetricSpace Z] {t : Z}
    {y : Z → Y} {x : Z → Loc × Vec} {A : Z → Staff} (ph : (x t).1 ∈ phase)
    (hy : ContinuousAt y t) (hx : ContinuousAt x t) (ha : ContinuousAt A t) :
    ContinuousAt (fun u => testVal (bg (y u)) (g (y u)) (p (y u)) s (x u) (A u)) t := by
  apply tendsto_of_follows
  intro u hu
  change Cv u t at hu
  exact test_cv hb hg hp hs (hu.post hy) (hu.post hx.fst) (hu.post hx.snd) (hu.post ha) ph

-- Smooth the lift at y, using projection for exact constraints;
-- strict inequalities still hold near y.

lemma trial_near (fi : I.Finite) (y : Y) :
    ∃ A, COn ⊤ A phase ∧ ∀ᶠ t in 𝓝 y, Trial c I (bg t) (g t) (p t) A := by
  obtain ⟨P, k, r⟩ := neutral_proj
  have h := hg.scene y
  obtain ⟨m, v⟩ := ((eventually_all_finite fi).mpr fun s hs =>
    firstLift_large (bg := bg y) h (hp.ready y) hs (fun x hx _ =>
      test_cont hb hg hp hs (belt_ph hx.1) continuousAt_const continuousAt_id)).exists
  obtain ⟨f, a, b⟩ := (firstLift_rough h).smooth_even (fun z _ => firstLift_flip _ z)
  let A := fun t z => m • P (f t z)
  have e : ∀ᶠ t in 𝓝 (0, y), ∀ s ∈ I, ∀ x ∈ arena c,
      0 < testVal (bg t.2) (g t.2) (p t.2) s x (A t.1 x.1) := by
    refine (eventually_all_finite fi).mpr fun s hs =>
      (compact_arena c).eventually_forall_of_forall_eventually fun x hx => ?_
    have ph := belt_ph hx.1
    have pos : 0 < testVal (bg y) (g y) (p y) s x (A 0 x.1) := by
      unfold A; rw [a.init _ ph, r _ (firstLift_safe h ph)]
      exact v s hs x hx
    have ca : ContinuousAt (fun p => A p.1.1 p.2.1) (((0 : ℝ), y), x) :=
      (continuousAt_const (y := m)).smul (P.continuous.continuousAt.comp
        ((a.reg 0 _ ph).continuousAt.comp (x := ((0, y), x)) (f := fun p => (p.1.1, p.2.1))
          (by fun_prop)))
    exact (test_cont hb hg hp hs ph continuousAt_fst.snd continuousAt_snd ca).eventually
      (lt_mem_nhds pos)
  obtain ⟨t, ne, i⟩ := now e
  have fine : Fine c (-2) (A t) := ((a.fine ne).clm P).smul _
  exact ⟨_, fine.reg, i.mono fun _ j =>
    ⟨fine, fun z => by simp [A, b], fun _ => neutral.smul_mem _ (k _), j⟩⟩

lemma fit (fi : I.Finite) :
    ∃ w, Coat.Continuous I w ∧ ∀ y, Coat.Good c.css c.k I (bg y) (g y) (w y) := by
  obtain ⟨a, f, j⟩ := select (fun y => {A | Trial c I (bg y) (g y) (p y) A})
    (trial_near hb hg hp fi) (fun _ => trial_convex ..)
  exact ⟨fun y => (p y).use (a y), ⟨hp.bFace.lip, f.lip, fun s hs => (hp.sFace s hs).lip⟩,
    fun y => (j y).good (hp.ready y) (hb.scene y).timed (hg.scene y).timed⟩

end

lemma family (c : Cad) {Y : Type} [MetricSpace Y] {g : Y → Met}
    (hh : ∀ y, Gear.Has c.k 20 (g y)) (ht : ∀ y, Temp (g y))
    (hs : c.css = true → ∀ y, Gear.CSS (g y)) (hc : Gear.ContinuousOn c.k 20 g Set.univ) :
    Family c g := by
  constructor
  · intro y
    refine ⟨?_, ?_, ht y⟩
    · intro t a
      rcases a.mode with e | ⟨i, rfl⟩
      · exact hs e y t a.pos
      · funext x
        let u := (2 : ℝ)^c.k
        have v : 0 < u := by unfold u; positivity
        have p : Function.Periodic (fun j : ℤ => g y (u^j • x)) 1 := by
          intro j; dsimp only; rw [add_comm, zpow_add₀ v.ne', zpow_one, mul_smul]
          exact (hh y).2.per _
        change g y (u^i • x) = _
        simpa using p.zsmul i 0
    · simpa using ((hh y).c (n := 2) (by norm_num)).2
  · intro y x y₀ x₀ hy hx hz
    have tiny := hc.toTiny (fun y _ => hh y) (Set.mem_univ y₀) hy (Ev.all (by intro; trivial))
    have slim := (tiny.uloc (Ev.all c.pos)).stripLim
    have f := slim.frost (n := 2) (Ev.all (hh _)) (hh y₀) (by norm_num)
    exact f x₀ hz x hx

end CoatProof

-- end internal

open Red
open CoatProof -- internal

/-- Choose a good high prescription simultaneously for the finite levels `I`,
including zero. Parameter dependence of symbols is locally Lipschitz (all derivatives). -/
public theorem coat {Y : Type} [MetricSpace Y] (css : Bool) (k n : ℕ) (hk : 0 < k)
    (I : Set ℝ) (hf : I.Finite) (h0 : 0 ∈ I) (hr : I ⊆ Set.Icc 0 (n : ℝ))
    (bg g : Y → Met)
    (hm : ∀ y, Gear.Has k 20 (g y) ∧ Gear.Has k 20 (bg y) ∧ Temp (g y) ∧ Temp (bg y))
    (hs : css = true → ∀ y, Gear.CSS (g y) ∧ Gear.CSS (bg y))
    (hc : Gear.ContinuousOn k 20 g Set.univ)
    (hb : Gear.ContinuousOn k 20 bg Set.univ)
    (hd : ∀ y, Damps n (g y)) :
    ∃ p : Y → Coat, Coat.Continuous I p ∧ ∀ y, Coat.Good css k I (bg y) (g y) (p y) := /-impl-/ by
  let c : Cad := ⟨css, k, hk⟩
  have has := fun y => (hm y).1
  have G : Family c g := family c has (fun y => (hm y).2.2.1)
    (fun h y => (hs h y).1) hc
  have B : Family c bg := family c (fun y => (hm y).2.1) (fun y => (hm y).2.2.2)
    (fun h y => (hs h y).2) hb
  obtain ⟨p, r⟩ := pattern G has hd I h0 hr
  exact fit B G r hf

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
