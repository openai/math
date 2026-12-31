module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.HoloSpec
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator

section

variable {g h : Mat} {k l : ℝ}

/-! ## Matrix units -/

/-- Nonzero determinant. Wrapper for dot notation. -/
def UnitMat (g : Mat) : Prop := g.det ≠ 0

lemma Special.unit (hg : Special g) : UnitMat g :=
  hg.det.trans_ne one_ne_zero

lemma det_inv (g : Mat) : g⁻¹.det = g.det⁻¹ :=
  (Matrix.det_nonsing_inv g).trans (Ring.inverse_eq_inv _)

lemma isOpen_unitMat : IsOpen {a | UnitMat a} :=
  isOpen_ne_fun continuous_id.matrix_det continuous_const

namespace UnitMat

lemma isUnit_det (hg : UnitMat g) : IsUnit g.det := isUnit_iff_ne_zero.mpr hg

lemma isUnit (hg : UnitMat g) : IsUnit g :=
  (Matrix.isUnit_iff_isUnit_det g).mpr hg.isUnit_det

lemma mul (hg : UnitMat g) (hh : UnitMat h) : UnitMat (g * h) :=
  (Matrix.det_mul g h).trans_ne (mul_ne_zero hg hh)

lemma inv (hg : UnitMat g) : UnitMat g⁻¹ :=
  (det_inv g).trans_ne (inv_ne_zero hg)

lemma mul_inv (hg : UnitMat g) : g * g⁻¹ = 1 :=
  Matrix.mul_nonsing_inv g hg.isUnit_det

lemma inv_mul (hg : UnitMat g) : g⁻¹ * g = 1 :=
  Matrix.nonsing_inv_mul g hg.isUnit_det

lemma mul_inv_cancel (hg : UnitMat g) (a : Mat) : g * (g⁻¹ * a) = a :=
  Matrix.mul_nonsing_inv_cancel_left g a hg.isUnit_det

lemma inv_mul_cancel (hg : UnitMat g) (a : Mat) : g⁻¹ * (g * a) = a :=
  Matrix.nonsing_inv_mul_cancel_left g a hg.isUnit_det

lemma inv_inv (hg : UnitMat g) : g⁻¹⁻¹ = g :=
  Matrix.nonsing_inv_nonsing_inv g hg.isUnit_det

lemma eventually (hg : UnitMat g) : ∀ᶠ a in 𝓝 g, UnitMat a :=
  isOpen_unitMat.mem_nhds hg

lemma analytic (hg : UnitMat g) : AnalyticAt ℝ (fun a => a⁻¹) g := by
  rw [show (fun a : Mat => a⁻¹) = Ring.inverse from
    funext Matrix.nonsing_inv_eq_ringInverse]
  exact analyticAt_inverse hg.isUnit.unit

lemma continuous (hg : UnitMat g) : ContinuousAt (fun a => a⁻¹) g :=
  hg.analytic.continuousAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat} {x : E}

lemma analytic_inv (hf : UnitMat (f x)) (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (f y)⁻¹) x :=
  hf.analytic.comp h

lemma contDiff_inv {n : ℕ∞ω} (hf : UnitMat (f x)) (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (f y)⁻¹) x :=
  hf.analytic.contDiffAt.comp x h

end UnitMat

/-! ## Action -/

lemma column_act (g : Mat) (v : Tri) :
    column (act g v) = g.mulVec (column v) :=
  column.apply_symm_apply _

lemma act_ext (hgh : ∀ v, act g v = act h v) : g = h :=
  act.injective (ContinuousLinearMap.ext hgh)

lemma act_one (v : Tri) : act 1 v = v :=
  column.injective ((column_act _ v).trans (Matrix.one_mulVec _))

lemma act_mul (g h : Mat) (v : Tri) :
    act (g * h) v = act g (act h v) := by
  apply column.injective
  rw [column_act, column_act, column_act, Matrix.mulVec_mulVec]

lemma act_coords (g : Mat) (j x y : ℝ) :
    act g (j, x, y) =
      (g 2 0 * x + g 2 1 * y + g 2 2 * j,
        g 0 0 * x + g 0 1 * y + g 0 2 * j,
        g 1 0 * x + g 1 1 * y + g 1 2 * j) := by
  apply column.injective
  rw [column_act]
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> rfl

lemma lin_apply (g : Mat) (x : Plane) : lin g x = (act g (0, x)).2 := rfl
lemma shift_def (g : Mat) : shift g = (act g (1, 0)).2 := rfl

lemma act_snd (g : Mat) (j : ℝ) (x : Plane) :
    (act g (j, x)).2 = lin g x + j • shift g := by
  have h : ((0, x) : Tri) + j • (1, 0) = (j, x) :=
    Prod.ext ((zero_add _).trans (mul_one _))
      ((congrArg (x + ·) (smul_zero j)).trans (add_zero x))
  rw [← h, map_add, map_smul, lin_apply, shift_def]
  rfl

lemma lin_coords (g : Mat) (x y : ℝ) :
    lin g (x, y) = (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  rw [lin_apply, act_coords]
  simp only [mul_zero, add_zero]

lemma shift_coords (g : Mat) : shift g = (g 0 2, g 1 2) := by
  rw [shift_def, show (0 : Plane) = (0, 0) from rfl, act_coords]
  simp only [mul_zero, zero_add, mul_one]

lemma lin_one : lin 1 = 1 :=
  ContinuousLinearMap.ext fun x => (lin_apply _ _).trans
    (congrArg Prod.snd (act_one (0, x)))

lemma shift_one : shift 1 = 0 :=
  (shift_def _).trans (congrArg Prod.snd (act_one _))

lemma det_plane (X : Plane →L[ℝ] Plane) :
    X.det = (X (1, 0)).1 * (X (0, 1)).2 - (X (0, 1)).1 * (X (1, 0)).2 := by
  let e := (LinearEquiv.piFinTwo ℝ (fun _ => ℝ)).symm
  refine (LinearMap.det_conj X.toLinearMap e).symm.trans ?_
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  rfl

lemma det_lin (g : Mat) :
    (lin g).det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
  rw [det_plane, lin_coords, lin_coords]
  simp only [mul_one, mul_zero, zero_add, add_zero]

/-! ## Matrices scaling the spin coordinate -/

/-- The last row is (0,0,k). -/
def HasSpin (g : Mat) (k : ℝ) : Prop := ∀ v, (act g v).1 = k * v.1

lemma HasSpin.action (hg : HasSpin g k) (j : ℝ) (x : Plane) :
    act g (j, x) = (k * j, lin g x + j • shift g) :=
  Prod.ext (hg _) (act_snd g j x)

lemma hasSpin_iff :
    HasSpin g k ↔ g 2 0 = 0 ∧ g 2 1 = 0 ∧ g 2 2 = k := by
  constructor
  · intro hg
    have a := hg (0, 1, 0)
    have b := hg (0, 0, 1)
    have c := hg (1, 0, 0)
    simp only [act_coords, mul_one, mul_zero, zero_add, add_zero] at a b c
    exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩ ⟨j, x, y⟩
    rw [act_coords]
    simp only [a, b, c, zero_mul, zero_add]

lemma hasSpin_one_iff :
    HasSpin g 1 ↔ ∀ i, g 2 i = (1 : Mat) 2 i := by
  rw [hasSpin_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

lemma hasSpin_zero_iff :
    HasSpin g 0 ↔ ∀ i, g 2 i = 0 := by
  rw [hasSpin_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

namespace HasSpin

lemma ext (hg : HasSpin g k) (hh : HasSpin h k)
    (hl : lin g = lin h) (hs : shift g = shift h) : g = h := by
  apply act_ext
  rintro ⟨j, x⟩
  rw [hg.action, hh.action, hl, hs]

lemma det (hg : HasSpin g k) : g.det = (lin g).det * k := by
  obtain ⟨a, b, c⟩ := hasSpin_iff.mp hg
  rw [Matrix.det_fin_three, det_lin, a, b, c]
  simp only [mul_zero, sub_zero, add_zero, sub_mul]

lemma lin_mul (hh : HasSpin h k) (g : Mat) :
    lin (g * h) = lin g * lin h := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [lin_apply, act_mul, hh.action, mul_zero, zero_smul, add_zero, ← lin_apply]
  rfl

lemma shift_mul (hh : HasSpin h k) (g : Mat) :
    shift (g * h) = lin g (shift h) + k • shift g := by
  rw [shift_def, act_mul, hh.action, mul_one, one_smul, map_zero, zero_add, act_snd]

lemma mul (hg : HasSpin g k) (hh : HasSpin h l) : HasSpin (g * h) (k * l) := by
  intro v
  rw [act_mul, hg, hh, mul_assoc]

lemma ne_zero (hg : HasSpin g k) (hu : UnitMat g) : k ≠ 0 :=
  (mul_ne_zero_iff.mp (hg.det.symm.trans_ne hu)).2

lemma inv (hg : HasSpin g k) (hu : UnitMat g) : HasSpin g⁻¹ k⁻¹ := by
  intro v
  have he := hg (act g⁻¹ v)
  rw [← act_mul, hu.mul_inv, act_one] at he
  exact ((congrArg (k⁻¹ * ·) he).trans (inv_mul_cancel_left₀ (hg.ne_zero hu) _)).symm

lemma zeroRow_mul (hg : HasSpin g 0) (a : Mat) : HasSpin (g * a) 0 := by
  intro v
  rw [act_mul, hg, zero_mul, zero_mul]

end HasSpin

/-! ## Special affine group -/

lemma special_iff : Special g ↔ HasSpin g 1 ∧ (lin g).det = 1 := by
  constructor
  · rintro ⟨hd, hr⟩
    have hg := hasSpin_one_iff.mpr hr
    rw [hg.det, mul_one] at hd
    exact ⟨hg, hd⟩
  · rintro ⟨hg, hd⟩
    exact ⟨hg.det.trans ((mul_one _).trans hd), hasSpin_one_iff.mp hg⟩

namespace Special

lemma spin (hg : Special g) : HasSpin g 1 := (special_iff.mp hg).1

lemma lin_det (hg : Special g) : (lin g).det = 1 := (special_iff.mp hg).2

lemma action (hg : Special g) (j : ℝ) (x : Plane) :
    act g (j, x) = (j, lin g x + j • shift g) := by
  rw [hg.spin.action, one_mul]

lemma lin_mul (hh : Special h) (g : Mat) :
    lin (g * h) = lin g * lin h := hh.spin.lin_mul g

lemma shift_mul (hh : Special h) (g : Mat) :
    shift (g * h) = lin g (shift h) + shift g := by
  rw [hh.spin.shift_mul, one_smul]

lemma one : Special 1 := ⟨Matrix.det_one, fun _ => rfl⟩

lemma mul (hg : Special g) (hh : Special h) : Special (g * h) := by
  have hs := hg.spin.mul hh.spin
  rw [one_mul] at hs
  exact ⟨by rw [Matrix.det_mul, hg.det, hh.det, one_mul], hasSpin_one_iff.mp hs⟩

lemma inv (hg : Special g) : Special g⁻¹ := by
  have hs := hg.spin.inv hg.unit
  rw [inv_one] at hs
  exact ⟨by rw [det_inv, hg.det, inv_one], hasSpin_one_iff.mp hs⟩

lemma ext (hg : Special g) (hh : Special h)
    (hl : lin g = lin h) (hs : shift g = shift h) : g = h :=
  hg.spin.ext hh.spin hl hs

end Special

/-- Individual entry as a functional. -/
def elem (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma elem_apply (i j : Fin 3) (g : Mat) : elem i j g = g i j := rfl

lemma isClosed_special : IsClosed {g | Special g} := by
  have : {g | Special g} =
      {g : Mat | g.det = 1} ∩ ⋂ i, {g : Mat | g 2 i = (1 : Mat) 2 i} :=
    Set.ext fun _ => ⟨fun h => ⟨h.det, mem_iInter.mpr h.row⟩,
      fun h => ⟨h.1, mem_iInter.mp h.2⟩⟩
  rw [this]
  exact (isClosed_eq continuous_id.matrix_det continuous_const).inter
    (isClosed_iInter fun i => isClosed_eq (elem 2 i).continuous continuous_const)

/-! ## Block coordinates -/

open ContinuousLinearMap in
/-- Block matrix with last row (0,0,k). -/
@[no_expose] def pack (p : ℝ × (Plane →L[ℝ] Plane) × Plane) : Mat :=
  act.symm ((p.1 • fst ..).prod
    (p.2.1.comp (snd ..) + (fst ..).smulRight p.2.2))

lemma act_pack (k : ℝ) (X : Plane →L[ℝ] Plane) (y : Plane) (j : ℝ) (x : Plane) :
    act (pack (k, X, y)) (j, x) = (k * j, X x + j • y) := by
  rw [pack, act.apply_symm_apply]
  rfl

lemma lin_pack (k : ℝ) (X : Plane →L[ℝ] Plane) (y : Plane) :
    lin (pack (k, X, y)) = X := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [lin_apply, act_pack, zero_smul, add_zero]

lemma shift_pack (k : ℝ) (X : Plane →L[ℝ] Plane) (y : Plane) :
    shift (pack (k, X, y)) = y := by
  rw [shift_def, act_pack, map_zero, one_smul, zero_add]

lemma hasSpin_pack (k : ℝ) (X : Plane →L[ℝ] Plane) (y : Plane) :
    HasSpin (pack (k, X, y)) k := by
  rintro ⟨j, x⟩
  rw [act_pack]

lemma HasSpin.pack_eq (hg : HasSpin g k) :
    pack (k, lin g, shift g) = g :=
  (hasSpin_pack _ _ _).ext hg (lin_pack ..) (shift_pack ..)

/-- The affine transformation with linear part X and shift y. -/
def aff (X : Plane →L[ℝ] Plane) (y : Plane) : Mat :=
  pack (1, X, y)

lemma lin_aff (X : Plane →L[ℝ] Plane) (y : Plane) : lin (aff X y) = X := lin_pack ..

lemma shift_aff (X : Plane →L[ℝ] Plane) (y : Plane) : shift (aff X y) = y := shift_pack ..

lemma special_aff {X : Plane →L[ℝ] Plane} (hX : X.det = 1) (y : Plane) :
    Special (aff X y) :=
  special_iff.mpr ⟨hasSpin_pack 1 X y, by rw [lin_aff, hX]⟩

/-! ## Lie algebra -/

lemma mem_lieSpace : g ∈ lieSpace ↔ g.trace = 0 ∧ HasSpin g 0 := by
  rw [hasSpin_zero_iff]
  rfl

lemma mem_lieSpace_iff : g ∈ lieSpace ↔ HasSpin g 0 ∧ g 0 0 + g 1 1 = 0 := by
  rw [mem_lieSpace, and_comm, Matrix.trace_fin_three]
  exact and_congr_right fun hg => by rw [(hasSpin_zero_iff.mp hg) 2, add_zero]

lemma mem_lieSpace_lin : g ∈ lieSpace ↔
    HasSpin g 0 ∧ (lin g (1, 0)).1 + (lin g (0, 1)).2 = 0 := by
  rw [mem_lieSpace_iff, lin_coords, lin_coords]
  simp only [mul_zero, mul_one, add_zero, zero_add]

lemma pack_mem_lieSpace (X : Plane →L[ℝ] Plane) (y : Plane) :
    pack (0, X, y) ∈ lieSpace ↔ (X (1, 0)).1 + (X (0, 1)).2 = 0 := by
  rw [mem_lieSpace_lin, lin_pack, and_iff_right (hasSpin_pack _ _ _)]

lemma lieClosed_lieSpace : LieClosed lieSpace := by
  intro a b ha hb
  have hab := hasSpin_zero_iff.mp ((mem_lieSpace.mp ha).2.zeroRow_mul b)
  have hba := hasSpin_zero_iff.mp ((mem_lieSpace.mp hb).2.zeroRow_mul a)
  exact ⟨by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self],
    fun i => by rw [Matrix.sub_apply, hab, hba, sub_self]⟩

/-- Adjoint action (also on the ambient matrix algebra). -/
def adj (g : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mulLeftRight ℝ Mat g g⁻¹

lemma adj_apply (g a : Mat) : adj g a = g * a * g⁻¹ :=
  ContinuousLinearMap.mulLeftRight_apply ..

lemma adj_one (a : Mat) : adj 1 a = a := by
  rw [adj_apply, inv_one, one_mul, mul_one]

lemma adj_mul (g h a : Mat) : adj (g * h) a = adj g (adj h a) := by
  simp only [adj_apply, Matrix.mul_inv_rev, mul_assoc]

namespace UnitMat

lemma adj_inv_cancel (hg : UnitMat g) (a : Mat) : adj g (adj g⁻¹ a) = a := by
  rw [← adj_mul, hg.mul_inv, adj_one]

lemma inv_adj_cancel (hg : UnitMat g) (a : Mat) : adj g⁻¹ (adj g a) = a := by
  rw [← adj_mul, hg.inv_mul, adj_one]

lemma adj_product (hg : UnitMat g) (a b : Mat) :
    adj g (a * b) = adj g a * adj g b := by
  simp only [adj_apply, mul_assoc, hg.inv_mul_cancel]

lemma adj_bracket (hg : UnitMat g) (a b : Mat) :
    adj g (a * b - b * a) = adj g a * adj g b - adj g b * adj g a := by
  rw [map_sub, hg.adj_product, hg.adj_product]

end UnitMat

lemma HasSpin.adj_mem (hg : HasSpin g k) (hu : UnitMat g) {a : Mat} (ha : a ∈ lieSpace) :
    adj g a ∈ lieSpace := by
  obtain ⟨hta, hsa⟩ := mem_lieSpace.mp ha
  rw [adj_apply, mem_lieSpace, Matrix.trace_mul_cycle, hu.inv_mul, one_mul]
  have h := hg.mul hsa
  rw [mul_zero] at h
  exact ⟨hta, h.zeroRow_mul _⟩

lemma HasSpin.adj_mem_iff (hg : HasSpin g k) (hu : UnitMat g) {a : Mat} :
    adj g a ∈ lieSpace ↔ a ∈ lieSpace :=
  ⟨fun ha => hu.inv_adj_cancel a ▸ (hg.inv hu).adj_mem hu.inv ha, hg.adj_mem hu⟩

lemma HasSpin.adj_special (hg : HasSpin g k) (hu : UnitMat g) (hh : Special h) :
    Special (adj g h) := by
  rw [adj_apply]
  have hs := (hg.mul hh.spin).mul (hg.inv hu)
  rw [mul_one, mul_inv_cancel₀ (hg.ne_zero hu)] at hs
  exact ⟨by rw [Matrix.det_mul, Matrix.det_mul, hh.det, det_inv, mul_one, mul_inv_cancel₀ hu],
    hasSpin_one_iff.mp hs⟩

lemma Special.adj_mem (hg : Special g) {a : Mat} (ha : a ∈ lieSpace) :
    adj g a ∈ lieSpace :=
  hg.spin.adj_mem hg.unit ha

/-! ## Scaling -/

lemma act_diag (d : Fin 3 → ℝ) (j x y : ℝ) :
    act (Matrix.diagonal d) (j, x, y) = (d 2 * j, d 0 * x, d 1 * y) := by
  apply column.injective
  rw [column_act]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> rfl

lemma act_stretch (ρ j x y : ℝ) :
    act (stretch ρ) (j, x, y) = (j, (Real.sqrt ρ)⁻¹ * x, y) := by
  rw [stretch, act_diag]
  exact Prod.ext (one_mul _) (Prod.ext rfl (one_mul _))

lemma stretch_spin (ρ : ℝ) : HasSpin (stretch ρ) 1 := by
  rintro ⟨j, x, y⟩
  rw [act_stretch, one_mul]

lemma stretch_unit {ρ : ℝ} (h : 0 < ρ) : UnitMat (stretch ρ) := by
  rw [UnitMat, stretch, Matrix.det_diagonal, Fin.prod_univ_three]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 h).ne') one_ne_zero) one_ne_zero

end

/-!
## Lie coordinates

`compose` and `entry` give a basis of `lieSpace`.
We also show that a proper Lie subalgebra containing certain elements
has no translation part, for the positive-energy rank argument.
-/

namespace LieCoords

/-- The five matrix entries (ordered for the obstruction calculation). -/
def shape (f h e p q : ℝ) : Mat := !![h, e, p; f, -h, q; 0, 0, 0]

variable {X : Mat}

lemma shape_self (hx : X ∈ lieSpace) :
    shape (X 1 0) (X 0 0) (X 0 1) (X 0 2) (X 1 2) = X := by
  obtain ⟨hs, ht⟩ := mem_lieSpace_iff.mp hx
  have hr := hasSpin_zero_iff.mp hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (hr _).symm | exact (eq_neg_of_add_eq_zero_right ht).symm

def e : Mat := Matrix.single 0 1 1

def f : Mat := Matrix.single 1 0 1

def p : Mat := Matrix.single 0 2 1

def q : Mat := Matrix.single 1 2 1

def weight : Fin 3 → ℝ := ![1, -1, 0]

def h : Mat := Matrix.diagonal weight

lemma shape_sum (F H E P Q : ℝ) :
    shape F H E P Q = F • f + (H • h + (E • e + (P • p + Q • q))) := by
  simp only [f, h, e, p, q, Matrix.smul_single, ← Matrix.diagonal_smul, weight,
    Matrix.smul_cons, smul_eq_mul, mul_one, mul_neg, mul_zero, Matrix.smul_empty]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;>
    simp +decide only [↓reduceIte, zero_add, add_zero] <;> rfl

lemma f_comm (X : Mat) : (f * X - X * f) 0 1 = 0 := by
  rw [Matrix.sub_apply, f, Matrix.single_mul_apply_of_ne, Matrix.mul_single_apply_of_ne,
    sub_zero] <;> decide

private lemma h_comm (X : Mat) (i j) :
    (h * X - X * h) i j = (weight i - weight j) * X i j := by
  rw [h, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul,
    mul_comm (weight j)]

variable {D : Submodule ℝ Mat}

private lemma drop_fh (hf : f ∈ D) (hh : h ∈ D) (hx : X ∈ lieSpace) :
    X ∈ D ↔ X 0 1 • e + (X 0 2 • p + X 1 2 • q) ∈ D := by
  nth_rw 1 [← shape_self hx]
  rw [shape_sum, D.add_mem_iff_right (D.smul_mem _ hf),
    D.add_mem_iff_right (D.smul_mem _ hh)]

private lemma isolate (hD : D ≤ lieSpace) (hL : LieClosed D)
    (hf : f ∈ D) (hh : h ∈ D) (hx : X ∈ D) (hne : X 0 1 ≠ 0) :
    e ∈ D := by
  -- (ad h)^2 - id kills translations.
  have hy := D.sub_mem (hL hh (hL hh hx)) hx
  replace hy := (drop_fh hf hh (hD hy)).mp hy
  have hj (i j) :
      (h * (h * X - X * h) - (h * X - X * h) * h - X) i j =
        ((weight i - weight j) ^ 2 - 1) * X i j := by
    rw [Matrix.sub_apply, h_comm, h_comm, sub_mul _ 1, one_mul, pow_two, mul_assoc]
  rw [hj, hj, hj, show weight 0 = 1 by rfl, show weight 1 = -1 by rfl,
    show weight 2 = 0 by rfl] at hy
  simp only [sub_zero, neg_sq, one_pow, sub_self, zero_mul, zero_smul, add_zero] at hy
  exact (D.smul_mem_iff (mul_ne_zero (by norm_num) hne)).mp hy

/-- If D contains f, h and a matrix with nonzero e component then it contains
all of sl₂; if proper, it has no translation part. -/
lemma last_col (hD : D ≤ lieSpace) (hL : LieClosed D)
    (hf : f ∈ D) (hh : h ∈ D) (hx : X ∈ D) (hne : X 0 1 ≠ 0)
    (hp : ¬ lieSpace ≤ D) :
    ∀ Y ∈ D, Y 0 2 = 0 ∧ Y 1 2 = 0 := by
  have he := isolate hD hL hf hh hx hne
  have mem {Y} (hy : Y ∈ lieSpace) : Y ∈ D ↔ Y 0 2 • p + Y 1 2 • q ∈ D :=
    (drop_fh hf hh hy).trans (D.add_mem_iff_right (D.smul_mem _ he))
  have notboth (h1 : p ∈ D) (h2 : q ∈ D) : False :=
    hp fun _ hy => (mem hy).mpr (D.add_mem (D.smul_mem _ h1) (D.smul_mem _ h2))
  -- Bracketing with e gives the p direction.
  have py {Y} (hy : Y ∈ D) (hn : Y 1 2 ≠ 0) : p ∈ D := by
    have hz := hL he hy
    have ha := (mem (hD hz)).mp hz
    rw [e, Matrix.sub_apply, Matrix.sub_apply, Matrix.single_mul_apply_same,
      Matrix.single_mul_apply_of_ne, Matrix.mul_single_apply_of_ne,
      Matrix.mul_single_apply_of_ne, one_mul, sub_zero, sub_zero, zero_smul, add_zero] at ha
    · exact (D.smul_mem_iff hn).mp ha
    all_goals decide
  -- Having a translation would give both p and q.
  have bottom {Y} (hy : Y ∈ D) : Y 1 2 = 0 := by
    by_contra hn
    have hp' := py hy hn
    have hq := hL hf hp'
    rw [f, p, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, one_mul,
      sub_zero] at hq
    · exact notboth hp' hq
    · decide
  intro Y hy
  have h0 := bottom (hL hf hy)
  rw [f, Matrix.sub_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne,
    sub_zero, one_mul] at h0
  · exact ⟨h0, bottom hy⟩
  · decide

/-- Coordinates on the Lie algebra. -/
def entry : Mat →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun m := ![m 1 0, m 0 0, m 0 1, m 0 2, m 1 2]
  map_add' _ _ := funext fun i => by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i => by fin_cases i <;> rfl

/-- Inverse to `entry` on the Lie algebra. -/
def compose : (Fin 5 → ℝ) →ₗ[ℝ] Mat where
  toFun v := shape (v 0) (v 1) (v 2) (v 3) (v 4)
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (add_zero 0).symm | exact neg_add (u 1) (v 1)
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (mul_zero r).symm | exact (mul_neg r (v 1)).symm

lemma compose_mem (v) : compose v ∈ lieSpace := by
  refine mem_lieSpace_iff.mpr ⟨hasSpin_zero_iff.mpr (fun i => ?_), add_neg_cancel (v 1)⟩
  fin_cases i <;> rfl

lemma entry_compose (v) : entry (compose v) = v := by
  funext i
  fin_cases i <;> rfl

lemma compose_entry (hx : X ∈ lieSpace) : compose (entry X) = X :=
  shape_self hx

end LieCoords

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
