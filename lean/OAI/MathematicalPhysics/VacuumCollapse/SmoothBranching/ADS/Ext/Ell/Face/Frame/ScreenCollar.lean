module

import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Frame.ScreenFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot.Rotate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerLens
import Mathlib.Analysis.Calculus.TangentCone.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley

/-!
# Estimates at the boundary

We keep the through-boundary representative throughout; in the
conclusion `HCWithin` allows changing the representative off the domain,
as needed for regularity gain.

We also prove the convergence statement for the full list of data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Frame

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Boundary symbol test at the pole

We test symmetric Hessians annihilated by the principal bulk
symbol; each row is assumed annihilated by the boundary symbol.
In the tensor case we work on symmetric matrices. The kinematic
boundary symbol is obtained by *differentiating in tangential
directions*. These equations imply that in tangential indices
the Hessian is pure trace. The mean curvature and gauge
equations then give a short triangular system. First the normal-normal
second derivative has zero tangential trace and zero normal-normal
entry. If these vanishing conditions hold for all second derivatives,
that whole second derivative is zero. Thus we use the version of the
boundary test with an intermediate subspace (`Reg.BoundaryTest`).
-/

section

open _root_.Filter Ax Chart Engine
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Pole
open Ell.Reg

abbrev I := Fin 4

def north : S2 := ⟨Pi.single 2 1, by simp⟩

def d (i : I) : ℝ := if i = 3 then 3 else if i = 0 then -1/3 else 1
def e (i : I) : ℝ := if i = 3 then 1/3 else if i = 0 then -3 else 1

def T : Finset I := Finset.univ.erase 3

theorem mem {i} : i ∈ T ↔ i ≠ 3 := by simp [T]
theorem plus_normal {E : Type} [AddCommMonoid E] (f : I → E) :
    ∑ i, f i = (∑ i ∈ T, f i) + f 3 :=
  (Finset.sum_erase_add _ f (Finset.mem_univ 3)).symm

theorem ed (i) : e i * d i = 1 := by
  unfold e d; split_ifs <;> norm_num

open _root_.Matrix

theorem rad_eq : radV north = Pi.single 3 1 := by
  funext i
  fin_cases i <;> rfl

private theorem outer_single (i : I) :
    vecMulVec (Pi.single i (1:ℝ)) (Pi.single i 1) = diagonal (Pi.single i 1) := by
  ext j k
  simp only [vecMulVec_apply, Pi.single_apply, diagonal_apply]
  split_ifs <;> simp_all

theorem bl [Kerr.BLTheory] : Kerr.bl 0 (pt north) = diagonal d := by
  have a : dr (pt north) = Pi.single 3 1 := by
    rw [dr, srad_pt, pt, sp_tx, inv_smul_smul₀ (by norm_num : (3:ℝ) ≠ 0)]
    exact rad_eq
  rw [Kerr.bl_zero (by rw [srad_pt]; norm_num), srad_pt, a, dt_eq]
  rw [Kerr.square, Kerr.square, outer_single, outer_single]
  rw [eta, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp +decide [d] <;> norm_num

theorem bl_inv [Kerr.BLTheory] : (Kerr.bl 0 (pt north))⁻¹ = diagonal e := by
  rw [bl]
  apply inv_eq_left_inv
  simp only [diagonal_mul_diagonal, ed]
  exact diagonal_one

theorem tang_eq : tang north = diagonal (fun i => if i=3 then 0 else 1) := by
  rw [tang, rad_eq, outer_single, ← diagonal_one, diagonal_sub]
  congr 1; funext i; simp [Pi.single_apply]; split <;> simp

theorem gam_eq : gam north = diagonal (fun i => if i=3 then 0 else d i) := by
  rw [gam, tang_eq, dt_eq, outer_single, ← diagonal_smul, diagonal_sub]
  congr 1; funext i; fin_cases i <;> simp +decide [d]
  norm_num

theorem up_eq : gamUp north = diagonal (fun i => if i=3 then 0 else e i) := by
  rw [gamUp, tang_eq, dt_eq, outer_single, ← diagonal_smul, diagonal_sub]
  congr 1; funext i; fin_cases i <;> simp +decide [e]
  norm_num

theorem pair_diag (v : I → ℝ) (h : M₄) :
    EE.pair (diagonal v) h = ∑ i, v i * h i i := by
  simp [EE.pair, diagonal_apply]

theorem tr_eq (h) : tr north h = ∑ i ∈ T, e i * h i i := by
  rw [tr, up_eq, pair_diag, plus_normal, ite_eq_left rfl, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (mem.mp hi)]

def P : M₄ →ₗ[ℝ] ℝ :=
  (1/3 : ℝ) • ((tr_linear north).mk' _)

def N : M₄ →ₗ[ℝ] ℝ where
  toFun h := e 3 * h 3 3
  map_add' := by intros; rw [Matrix.add_apply, mul_add]
  map_smul' := by intros; simp; ring

theorem three_p (h) : ∑ i ∈ T, e i * h i i = 3 * P h := by
  change _ = 3 * (1/3 * tr north h)
  rw [tr_eq]; ring

theorem pure {h} (hh : tf north h = 0) {a b} (ha : a ∈ T) (hb : b ∈ T) :
    e a * h a b = if a=b then P h else 0 := by
  rw [tf, sub_eq_zero, gam_eq, cut, tang_eq] at hh
  have z := congrArg (fun m : M₄ => m a b) hh
  simp only [mul_diagonal, diagonal_mul, ite_eq_right (mem.mp ha), ite_eq_right (mem.mp hb),
    one_mul, mul_one, Matrix.smul_apply, smul_eq_mul, diagonal_apply] at z
  rw [z]
  split
  · change _ = 1/3 * tr north h
    linear_combination tr north h / 3 * ed a
  · ring

theorem e_ne (i) : e i ≠ 0 := left_ne_zero_of_mul_eq_one (ed i)

/-! ## Principal part of the mean curvature and gauge rows -/

section
variable [Kerr.BLTheory]

abbrev G := jet (Kerr.bl 0) (pt north)
private theorem ginv : G.1⁻¹ = diagonal e := bl_inv

theorem diag_christ (p : I → M₄) (a i) :
    2 * d a * christL G a (0, p) i i = 2 * p i i a - p a i i := by
  change 2 * d a * EE.linChrist G.1⁻¹ G.2 0 p a i i = _
  rw [EE.linChrist, (EE.linInv_linear _).map_zero, (EE.christ_linear_left _).map_zero,
    add_zero, EE.christ, ginv]
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : (EE.half : ℝ) = 1/2 := by norm_num [EE.half]
  rw [this]
  linear_combination (2 * p i i a - p a i i) * ed a

theorem diag_trace (p : I → M₄) (a) (s : Finset I) :
    2 * d a * (∑ i ∈ s, e i * christL G a (0, p) i i) =
      2 * (∑ i ∈ s, e i * p i i a) - ∑ i ∈ s, e i * p a i i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by linear_combination e i * diag_christ p a i

theorem mean_row {p : I → M₄} (hz : high .m north ((0, p), 0) = 0) :
    2 * ∑ i ∈ T, e i * p i i 3 = 3 * P (p 3) := by
  rw [high_zero] at hz
  have h : tr north (bendL north G (0, p)) = 0 := congrArg Prod.fst hz
  rw [bendL, (projections north).tr_cut, rad_eq] at h
  simp [Pi.single_apply] at h
  rw [tr_eq] at h
  rw [← three_p, ← sub_eq_zero, ← diag_trace, h, mul_zero]

theorem gauge_row {p : I → M₄} (hz : high .m north ((0, p), 0) = 0) (a) :
    2 * ((∑ i ∈ T, e i * p i i a) + e 3 * p 3 3 a) = 3 * P (p a) + N (p a) := by
  rw [high_zero] at hz
  have h : gaugeL G (0, p) a = 0 := congrFun (congrArg Prod.snd hz) a
  have g : G.1 = diagonal d := bl
  rw [gaugeL, ginv, g, mulVec_diagonal, pair_diag] at h
  change _ = _ + e 3 * p a 3 3
  rw [← three_p, ← plus_normal, ← plus_normal, ← sub_eq_zero, ← diag_trace,
    mul_assoc, h, mul_zero]

theorem normal_row {p : I → M₄} (hz : high .m north ((0, p), 0) = 0) :
    N (p 3) = 0 := by
  have h := gauge_row hz 3
  change 2 * (_ + N (p 3)) = _ at h
  linear_combination h - mean_row hz

theorem mixed_row {p : I → M₄} (hz : high .m north ((0, p), 0) = 0)
    (hl : ∀ i ∈ T, tf north (p i) = 0) {a} (ha : a ∈ T) :
    2 * e 3 * p 3 3 a = P (p a) + N (p a) := by
  have r : ∑ i ∈ T, e i * p i i a = P (p a) := by
    rw [Finset.sum_eq_single_of_mem a ha, pure (hl a ha) ha ha, ite_eq_left rfl]
    intro i hi h
    rw [pure (hl i hi) hi ha, ite_eq_right h]
  linear_combination gauge_row hz a - 2*r

end

/-! ## The triangular argument -/

variable [Kerr.BLTheory]

private theorem normal_p {H : I → I → M₄}
    (s : ∀ i j, H i j = H j i) (lap : ∑ i, e i • H i i = 0)
    (symm : ∀ i j, (H i j).IsSymm)
    (hl : ∀ i, ∀ a ∈ T, tf north (H i a) = 0)
    (hz : ∀ i, high .m north ((0, H i), 0) = 0) :
    P (H 3 3) = 0 := by
  have z := congrArg (P+N) lap
  rw [plus_normal, map_add, map_sum, map_smul, LinearMap.add_apply, normal_row (hz 3),
    add_zero, map_zero] at z
  have rp :
      (∑ i ∈ T, (P+N) (e i • H i i)) = e 3 * (3 * P (H 3 3)) := by
    rw [← mean_row (hz 3), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, smul_eq_mul, LinearMap.add_apply,
      ← mixed_row (hz i) (hl i) hi, s i 3, (symm 3 i).apply i 3]
    ring
  rw [rp, smul_eq_mul] at z
  apply (mul_eq_zero.mp _).resolve_left (e_ne 3)
  linear_combination z / 4

def osc : Submodule ℝ M₄ := LinearMap.ker P ⊓ LinearMap.ker N

theorem triangle {H : I → I → M₄}
    (s : ∀ i j, H i j = H j i) (lap : ∑ i, e i • H i i = 0)
    (symm : ∀ i j, (H i j).IsSymm)
    (hl : ∀ i, ∀ a ∈ T, tf north (H i a) = 0)
    (hz : ∀ i, high .m north ((0, H i), 0) = 0) :
    H 3 3 ∈ osc ∧ ((∀ i j, H i j ∈ osc) → H 3 3 = 0) := by
  have n : N (H 3 3) = 0 := normal_row (hz 3)
  have p := normal_p s lap symm hl hz
  refine ⟨⟨p, n⟩, ?_⟩
  rintro (h : ∀ i j, P (H i j) = 0 ∧ N (H i j) = 0)
  have l : tf north (H 3 3) = 0 := by
    let L := (tf_linear north).mk' _
    have z := congrArg L lap
    rw [plus_normal, map_add, map_sum, map_smul, Finset.sum_eq_zero, zero_add, map_zero] at z
    · exact (smul_eq_zero.mp z).resolve_left (e_ne _)
    · intro i hi; rw [map_smul, show L (H i i) = 0 from hl i i hi, smul_zero]
  have row (b) : H 3 3 3 b = 0 := by
    by_cases hb : b = 3
    · subst b; exact (mul_eq_zero.mp n).resolve_left (e_ne _)
    · have r := mixed_row (hz 3) (hl 3) (mem.mpr hb)
      rw [(h _ _).1, (h _ _).2, add_zero] at r
      exact (mul_eq_zero.mp r).resolve_left (mul_ne_zero (by norm_num) (e_ne _))
  ext a b
  by_cases ha : a = 3
  · subst a; exact row b
  by_cases hb : b = 3
  · subst b; exact ((symm 3 3).apply _ _).trans (row a)
  have e := pure l (mem.mpr ha) (mem.mpr hb)
  rw [p, ite_self] at e
  exact (mul_eq_zero.mp e).resolve_left (e_ne a)

/-! ## Symbol test -/

omit [Kerr.BLTheory] in
private theorem spd : SPD (diagonal (fun i => |e i|)) := by
  refine ⟨isSymm_diagonal _, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h; exact hv (funext h)
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [mul_left_comm]
    exact mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
  · rw [mul_left_comm]
    exact mul_pos (abs_pos.mpr (e_ne _)) (mul_self_pos.mpr hi)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem stable [RegTheory] {k : Rank} {α : ℝ} (hα : Goodα α)
    {A : BulkSym 4 k.R X} {B : BoundarySym 4 k.R Y}
    (ha : ∀ H, A H = 0 → (∑ i, e i • H i i) = 0 ∧ H 0 0 = 0)
    (hb : ∀ p, B p = 0 →
        (∀ i, k.Symm (p i)) ∧
        (∀ i, i ≠ 3 → low k north (p i, 0) = 0) ∧ high k north ((0, p), 0) = 0) :
    StableSide α 3 A B := by
  have test : BulkTest (diagonal (fun i => |e i|)) A := by
    intro H _ h
    rw [← (ha H h).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), diagonal_apply_eq]
    · by_cases h0 : i = 0
      · rw [h0, (ha H h).2, smul_zero, smul_zero]
      · rw [abs_of_nonneg]; unfold e; split_ifs <;> norm_num
    · intro j _ h'; rw [diagonal_apply_ne _ h'.symm, zero_smul]
  refine BoundaryTest.stable ?_ test spd ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  cases k with
  | v => exact .dirichlet test spd fun p h => (hb p h).2.1
  | m =>
    refine ⟨osc, fun H s u z =>
      triangle s (ha _ u).1 (fun i => (hb _ (z i)).1) (fun i j hj => ?_)
        (fun i => (hb _ (z i)).2.2)⟩
    rw [← low_zero]
    exact (hb _ (z i)).2.1 j (mem.mp hj)

end Pole

/-! ## The actual equations in flattened coordinates -/

open Pole Ell.Reg

/-! We can work near an arbitrary time on the pole. -/

abbrev V4 := V 4

def z (τ : ℝ) : V4 := tx τ 0
def pole (τ : ℝ) : V4 := shiftT τ (pt north)

def disc (x : V4) := 9 - (x 1)^2 - (x 2)^2
def shear (x : V4) := Real.sqrt (disc x) • (Pi.single 3 (1 : ℝ) : V4)
def push (y : V4) := y + shear y
def drop (x : V4) := x - shear x
def angle (y : V4) := sph.toSph (sp (push y))

variable {x y : V4} {m : ℕ∞ω}

private theorem shear_else {i} (h : i ≠ 3) : shear x i = 0 := by simp [shear, h]

theorem disc_push (y) : disc (push y) = disc y := by
  unfold push disc
  rw [Pi.add_apply, Pi.add_apply, shear_else (by decide), shear_else (by decide), add_zero, add_zero]

theorem drop_push (y) : drop (push y) = y := by
  rw [drop, shear, disc_push]
  exact add_sub_cancel_right _ _

theorem push_drop (x) : push (drop x) = x := by
  have h : disc (drop x) = disc x := by
    unfold drop disc
    rw [Pi.sub_apply, Pi.sub_apply, shear_else (by decide), shear_else (by decide),
      sub_zero, sub_zero]
  rw [push, shear, h]
  exact sub_add_cancel _ _

theorem disc_z (τ) : disc (z τ) = 9 := by
  change 9 - (0:ℝ)^2 - (0:ℝ)^2 = _; norm_num

private theorem sqrt9 : Real.sqrt 9 = 3 := by
  rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]

theorem push_z (τ) : push (z τ) = pole τ := by
  rw [push, shear, disc_z, ← rad_eq, pole, shiftT, pt, sp_tx, tx_zero, zero_add,
    radV, z, sqrt9, ← tx_smul, ← tx_add]
  simp

theorem drop_pole (τ) : drop (pole τ) = z τ := by rw [← push_z, drop_push]

theorem disc_pole (τ) : disc (pole τ) = 9 := by rw [← push_z, disc_push, disc_z]

theorem disc_cd : ContDiff ℝ m disc :=
  (contDiff_const.sub ((contDiff_apply ..).pow 2)).sub ((contDiff_apply ..).pow 2)

theorem shear_cd (hx : disc x ≠ 0) : ContDiffAt ℝ m shear x :=
  (disc_cd.contDiffAt.sqrt hx).fun_smul contDiffAt_const

theorem push_cd (hy : disc y ≠ 0) : ContDiffAt ℝ m push y :=
  contDiffAt_id.add (shear_cd hy)
theorem drop_cd (hx : disc x ≠ 0) : ContDiffAt ℝ m drop x :=
  contDiffAt_id.sub (shear_cd hx)

theorem pd_drop (τ i) : pd i drop (pole τ) = Pi.single i 1 := by
  have hx : disc (pole τ) ≠ 0 := by rw [disc_pole]; norm_num
  have h : IsLocalMax (fun x => Real.sqrt (disc x)) (pole τ) := by
    refine Eventually.of_forall fun x => Real.sqrt_le_sqrt ?_
    rw [disc_pole, disc]; linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  change pd i (id - shear) _ = _
  rw [pd_sub differentiableAt_id ((shear_cd (m := 1) hx).differentiableAt one_ne_zero), pd_id]
  unfold shear
  rw [pd_smul_const ((disc_cd (m := 1)).contDiffAt.sqrt hx |>.differentiableAt one_ne_zero),
    pd, h.fderiv_eq_zero]
  simp

theorem srad_pole (τ) : srad (pole τ) = 3 := (srad_shiftT ..).trans (srad_pt ..)

theorem angle_z (τ) : angle (z τ) = north := by
  rw [angle, push_z, pole, sp_shiftT, pt, sp_tx, sph.toSph_smul (by norm_num : (0:ℝ) < 3),
    to_val]

def Tile (y : V4) : Prop :=
  0 < disc y ∧ 0 < y 3 + 2 * Real.sqrt (disc y) ∧
    2 < srad (push y) ∧ srad (push y) < 10

theorem z_patch (τ) : Tile (z τ) := by
  rw [Tile, disc_z, push_z, srad_pole, show z τ 3 = 0 from rfl, sqrt9]
  norm_num

theorem Tile.sq (h : Tile y) :
    srad (push y) ^ 2 = 9 + y 3 * (y 3 + 2 * Real.sqrt (disc y)) := by
  rw [srad, rad_sq, dotProduct, Fin.sum_univ_three]
  change push y 1 * push y 1 + push y 2 * push y 2 + push y 3 * push y 3 = _
  unfold push
  simp +decide only [Pi.add_apply, shear, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    ite_true, ite_false, mul_zero, mul_one, add_zero]
  linear_combination (norm := (unfold disc; ring)) Real.sq_sqrt h.1.le

theorem Tile.half (h : Tile y) {R} (hR : GoodR R) :
    push y ∈ screenDom R ↔ y ∈ Reg.half 3 := by
  change (3 ≤ srad _ ∧ _) ↔ 0 ≤ y 3
  rw [and_iff_left (hR.imp_right (h.2.2.2.le.trans ·)),
    ← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3) (srad_nonneg _), h.sq,
    show (3:ℝ)^2 = 9 by norm_num, le_add_iff_nonneg_right,
    mul_nonneg_iff_of_pos_right h.2.1]

theorem Tile.near (h : Tile y) : ∀ᶠ t in 𝓝 y, Tile t :=
  let c := (disc_cd (m := 1)).continuous.continuousAt (x := y)
  let t := (continuous_apply (3 : Fin 4)).continuousAt.add
    (continuousAt_const (y := (2:ℝ)) |>.mul c.sqrt)
  let r := continuous_srad.continuousAt.comp (push_cd (m := 1) h.1.ne').continuousAt
  (c.eventually (lt_mem_nhds h.1)).and ((t.eventually (lt_mem_nhds h.2.1)).and
    ((r.eventually (lt_mem_nhds h.2.2.1)).and (r.eventually (gt_mem_nhds h.2.2.2))))

theorem Tile.angle_cd (h : Tile y) :
    ContDiffAt ℝ m (fun t => (angle t).1) y := by
  have hn : sp (push y) ≠ 0 := by
    intro he
    have := h.2.2.1
    rw [srad, he, rad_zero] at this
    norm_num at this
  exact (incl_cd hn).comp (f := fun z => sp (push z)) y
    (contDiff_sp.contDiffAt.comp _ (push_cd h.1.ne'))

theorem Tile.plane_eq (h : Tile y) (hy : y ∈ plane 3) :
    shiftT (push y 0) (pt (angle y)) = push y := by
  have r : srad (push y) = 3 := by
    apply (sq_eq_sq₀ (srad_nonneg _) (by norm_num)).mp
    rw [h.sq, show y 3 = 0 from hy]; norm_num
  rw [shiftT, pt, angle, tx_zero, zero_add, sp_tx]
  have s : (3:ℝ) • (sph.toSph (sp (push y))).1 = sp (push y) := by
    rw [← r]; exact sph.rad_smul_incl_toSph _
  rw [s, tx_sp]

/-! ### Jet coordinate change -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def act (x : V4) (p : I → E) (i : I) :=
  ∑ a, (pd i drop x a) • p a

variable [FiniteDimensional ℝ E]

def rewind (x : V4) : State 4 E →L[ℝ] State 4 E :=
  clm (fun s => (s.1, act x s.2.1, fun i j =>
    ∑ a, (pd i (pd j drop) x a • s.2.1 a + pd j drop x a • act x (fun b => s.2.2 b a) i))) {
      map_add u v := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Pi.add_apply]
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
        · simp only [act, Pi.add_apply, smul_add, Finset.sum_add_distrib]
        · simp only [act, Pi.add_apply, smul_add, Finset.sum_add_distrib]; abel
      map_smul c u := by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
        all_goals
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, act, Finset.smul_sum, smul_add,
            smul_comm c]
    }

theorem rewind_cd (hx : disc x ≠ 0) :
    ContDiffAt ℝ m (rewind (E := E)) x := by
  have g i := (drop_cd (m := ω) hx).pd (m := ω) i le_top
  have h (p : I → E) i : ContDiffAt ℝ ω (fun t => act t p i) x :=
    ContDiffAt.sum fun _ _ => (contDiffAt_pi.mp (g i) _).fun_smul contDiffAt_const
  apply ContDiffAt.of_le _ (show m ≤ ω from le_top)
  exact cd_clm fun u => contDiffAt_const.prodMk ((contDiffAt_pi.mpr (h u.2.1)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ContDiffAt.sum fun a _ =>
        ((contDiffAt_pi.mp ((g j).pd i le_top) a).fun_smul contDiffAt_const).add
          ((contDiffAt_pi.mp (g j) a).fun_smul (h _ _))))

omit [FiniteDimensional ℝ E] in
theorem act_pole (τ) (p : I → E) i : act (pole τ) p i = p i := by
  simp [act, pd_drop, Pi.single_apply]

theorem rewind_top (τ) (H : Hess 4 E) :
    rewind (pole τ) (0, 0, H) = (0, 0, H) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => act_pole τ 0 i)
    (funext fun i => funext fun j => ?_))
  change ∑ a, (_ • (0:E) + pd j drop (pole τ) a • act (pole τ) (fun b => H b a) i) = _
  simp [act_pole, pd_drop, Pi.single_apply]

theorem state_drop (hx : disc x ≠ 0) {v : V4 → E} (hv : ContDiffAt ℝ 2 v (drop x)) :
    state (v ∘ drop) x = rewind x (state v (drop x)) := by
  have d := drop_cd (m := 2) hx
  have h j : pd j (v ∘ drop) =ᶠ[𝓝 x] fun y =>
      ∑ a, pd j drop y a • (pd a v ∘ drop) y := by
    filter_upwards [d.eventually (by decide), d.continuousAt.eventually
      (hv.eventually (by decide))] with y u w
    rw [pd_comp (w.differentiableAt two_ne_zero) (u.differentiableAt two_ne_zero),
      fderiv_apply_eq_sum_pd]
    rfl
  refine Prod.ext rfl (Prod.ext (funext fun i => (h i).self_of_nhds)
    (funext fun i => funext fun j => ?_))
  have hh := (d.pd (m := 1) j le_rfl).differentiableAt one_ne_zero
  have k a := differentiableAt_pi.mp hh a
  have l a := (hv.pd (m := 1) a le_rfl).differentiableAt one_ne_zero
  have d' := d.differentiableAt two_ne_zero
  have g a := (l a).comp x d'
  refine (h j).pd_eq.trans ?_
  rw [pd_fun_sum (fun a _ => (k a).fun_smul (g a))]
  change _ = ∑ a, (pd i (pd j drop) x a • pd a v (drop x) +
    pd j drop x a • act x (fun b => hess v (drop x) b a) i)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_fun_smul (k a) (g a), pd_apply hh, pd_comp (l a) d', fderiv_apply_eq_sum_pd]
  rfl

theorem Tile.rewind_state (h : Tile y) {u : V4 → E}
    (hu : ContDiffAt ℝ 2 u (push y)) :
    rewind (push y) (state (u ∘ push) y) = state u (push y) := by
  simpa only [Function.comp_def, push_drop, drop_push] using
    (state_drop (x := push y) (by rw [disc_push]; exact h.1.ne')
      (v := u ∘ push) (by rw [drop_push]; exact hu.comp y (push_cd h.1.ne'))).symm

/-! ### Bulk operator -/

def body (k : Rank) (y : V4) : Bulk 4 k.R (k.R × k.R) :=
  let pick : Bulk 4 k.R k.R := clm (fun v => v.2.2 0 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ((LC k (jetTwo (Kerr.bl 0) (push y))).prod pick).comp (rewind (push y))

variable {k : Rank} {R : ℝ} {u f : V4 → k.R}

omit [FiniteDimensional ℝ E] in
theorem pd_line {u : V4 → E} (hu : DifferentiableAt ℝ u x) (i : I) :
    HasDerivAt (fun t : ℝ => u (x + t • Pi.single i 1)) (pd i u x) 0 := by
  let v : V4 := Pi.single i 1
  have r : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h : HasFDerivAt u (fderiv ℝ u x) (x + (0:ℝ) • v) := by simpa using hu.hasFDerivAt
  exact h.comp_hasDerivAt _ r

theorem jet_time (hR : GoodR R) (hu : SWeak k R u) (hx : x ∈ screenDom R) (t) :
    jet u (shiftT t x) = jet u x := by
  have hs : shiftT t x ∈ screenDom R := by
    simpa only [screenDom, Set.mem_ofPred, srad_shiftT] using hx
  refine Prod.ext (hu.time _ hx _) (funext fun i => ?_)
  rw [shiftT_eq_add_smul] at hs ⊢
  have e : Set.EqOn (fun y => u (y+t • dt)) u (screenDom R) :=
    fun y hy => by dsimp only; rw [← shiftT_eq_add_smul, hu.time _ hy]
  have d := (hu.cd _ hs).differentiableAt two_ne_zero
  have g := uniqueDiffOn_screenDom hR x hx
  have d' : DifferentiableAt ℝ (fun y => u (y+t • dt)) x :=
    d.comp (f := fun y => y+t • dt) x (differentiableAt_id.add_const _)
  change fderiv ℝ u _ _ = fderiv ℝ u _ _
  rw [← fderiv_comp_add_right,
    ← fderivWithin_eq_fderiv g d',
    fderivWithin_congr e (e hx),
    fderivWithin_eq_fderiv g ((hu.cd _ hx).differentiableAt two_ne_zero)]

theorem body_eq (hR : GoodR R) (hu : SWeak k R u) (he : SEq k R u f)
    (h : Tile y) (hy : y ∈ half 3) :
    body k y (state (u ∘ push) y) = (f (push y), 0) := by
  have hx := (h.half hR).mpr hy
  have c := hu.cd _ hx
  rw [body, ContinuousLinearMap.comp_apply, h.rewind_state c]
  refine Prod.ext (he hx) ?_
  change pd 0 (pd 0 u) (push y) = 0
  apply (pd_line ((c.pd (m := 1) _ le_rfl).differentiableAt one_ne_zero) _).unique
  refine (hasDerivAt_const _ (pd 0 u (push y))).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro t; dsimp only
  rw [← dt_eq, ← shiftT_eq_add_smul]
  exact congrArg (fun p => p.2 0) (jet_time hR hu hx t)

theorem body_cd [Kerr.BLTheory] (k) (h : Tile y) :
    ContDiffAt ℝ m (body k) y := by
  have t := Kerr.metric_bl (a := 0) (by norm_num)
    (by rw [Kerr.rplus_zero]; exact h.2.2.1)
  have p := push_cd (m := m) h.1.ne'
  have r := (rewind_cd (E := k.R) (m := m) (x := push y)
    (by rw [disc_push]; exact h.1.ne')).comp y p
  let g := jetTwo (Kerr.bl 0) (push y)
  have a := (analytic_LC k (g := g) t.det_ne).of_le (show m ≤ ω from le_top)
  have b : ContDiffAt ℝ m (fun w => LC k (jetTwo (Kerr.bl 0) (push w))) y :=
    a.comp (g := LC k) (f := jetTwo (Kerr.bl 0) ∘ push) y ((cd_jetTwo t.contDiffAt le_top).comp y p)
  refine ContDiffAt.clm_comp (cd_clm fun v =>
    (b.clm_apply (contDiffAt_const (c := v))).prodMk contDiffAt_const) r

theorem body_principal [Kerr.BLTheory] (k τ H) :
    principal (body k (z τ)) H = (∑ i, e i • H i i, H 0 0) := by
  change body k (z τ) (0, 0, H) = _
  rw [body, ContinuousLinearMap.comp_apply, push_z, rewind_top]
  refine Prod.ext ?_ rfl
  change LC k (𝕜 := ℝ) _ _ = _
  rw [LC_top]
  have g : (Kerr.bl 0 (pole τ))⁻¹ = Matrix.diagonal e := by
    rw [pole, (Kerr.toric_bl _ _).time, bl_inv]
  change Reduced.tr (Kerr.bl 0 (pole τ))⁻¹ H = _
  rw [g, Reduced.tr]
  simp [Matrix.diagonal_apply]

/-! ### Boundary operator -/

def skew : (k : Rank) → (k.R →L[ℝ] k.R)
  | .v => 0
  | .m => clm (fun u => uᵀ - u) {
      map_add := by intros; rw [Matrix.transpose_add, add_sub_add_comm]
      map_smul := by intros; rw [Matrix.transpose_smul, smul_sub]
    }

theorem skew_zero (g : k.R) : skew k g = 0 ↔ k.Symm g := by
  cases k with
  | v => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | m => exact sub_eq_zero

def ink (k : Rank) (y : V4) : k.R →L[ℝ] k.R :=
  (low k (angle y)).comp (.inl ..)

theorem ink_cd (k : Rank) (h : Tile y) :
    ContDiffAt ℝ m (ink k) y :=
  ((low_on k).comp h.angle_cd).clm_comp contDiffAt_const

abbrev Tan := {i : I // i ≠ 3}
abbrev Cuff (k : Rank) := (Tan → k.R) × Rung × (I → k.R)

def back (x : V4) : J E →L[ℝ] J E :=
  clm (fun v => (v.1, act x v.2)) {
    map_add := by
      intros
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [act, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul c v := by
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [act, Prod.smul_snd, Pi.smul_apply, Finset.smul_sum, smul_comm c]
  }

theorem back_cd (hx : disc x ≠ 0) : ContDiffAt ℝ m (back (E := E)) x := by
  refine cd_clm fun v => contDiffAt_const.prodMk (contDiffAt_pi.mpr fun i => ?_)
  have g := (drop_cd (m := ω) hx).pd (m := m) i le_top
  exact ContDiffAt.sum fun _ _ => (contDiffAt_pi.mp g _).fun_smul contDiffAt_const

theorem back_pole (τ) (v : J E) : back (pole τ) v = v :=
  Prod.ext rfl (funext (act_pole τ v.2))

def seam (k : Rank) (y : V4) : Boundary 4 k.R (Cuff k) :=
  clm (fun v =>
    (fun i => pd i.1 (ink k) y v.1 + ink k y (v.2 i.1),
      high k (angle y) (back (push y) v, 0), fun i => skew k (v.2 i))) {
    map_add a b := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      refine Prod.ext (funext (fun _ => add_add_add_comm ..)) (Prod.ext ?_ rfl)
      dsimp only [Prod.snd_add, Prod.fst_add]
      rw [← map_add (high k _)]
      exact congrArg _ (Prod.ext rfl (add_zero _).symm)
    map_smul c v := by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, ← smul_add]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only [Prod.smul_fst, Prod.smul_snd]
      rw [← map_smul (high k _)]
      exact congrArg _ (Prod.ext rfl (smul_zero _).symm)
  }

theorem seam_cd [Kerr.BLTheory] (k : Rank) (h : Tile y) :
    ContDiffAt ℝ m (seam k) y := by
  have r := (back_cd (E := k.R) (m := m) (x := push y)
    (by rw [disc_push]; exact h.1.ne')).comp y (push_cd h.1.ne')
  refine cd_clm fun v => (contDiffAt_pi.mpr fun i : Tan => ?_).prodMk
    ((((high_on k).comp h.angle_cd).clm_apply
      ((r.clm_apply contDiffAt_const).prodMk contDiffAt_const)).prodMk contDiffAt_const)
  exact (((ink_cd (m := ω) k h).pd _ le_top).clm_apply contDiffAt_const).add
    ((ink_cd k h).clm_apply contDiffAt_const)

theorem stable [Kerr.BLTheory] [RegTheory] {α : ℝ} (ha : Goodα α) (k τ) :
    StableSide α 3 (principal (body k (z τ))) (boundaryPrincipal (seam k (z τ))) := by
  refine Pole.stable ha (fun H h => ?_) (fun p h => ?_)
  · rwa [body_principal, Prod.mk_eq_zero] at h
  · refine ⟨fun i => (skew_zero _).mp (congrArg (fun x => x.2.2 i) h),
      fun i hi => ?_, ?_⟩
    · have t : pd i (ink k) (z τ) 0 + ink k (z τ) (p i) = 0 :=
        congrArg (fun x => x.1 ⟨i, hi⟩) h
      rw [map_zero, zero_add, ink, angle_z] at t; exact t
    · have t : high k (angle (z τ)) (back (push (z τ)) (0, p), 0) = 0 :=
        congrArg (fun x => x.2.1) h
      rwa [angle_z, push_z, back_pole] at t

def cloth (d : Door k) (a : Aux) (y : V4) : k.R :=
  d.1 (angle y) - low k (angle y) (0, a)

def feed (d : Door k) (a : Aux) (y : V4) : Cuff k :=
  (fun i => pd i.1 (cloth d a) y,
    upper d (angle y) - high k (angle y) (0, a), 0)

theorem low_plane (hR : GoodR R) (hu : SWeak k R u) (a)
    (h : Tile y) (hy : y ∈ plane 3) :
    cloth (bc k u a) a y = ink k y (u (push y)) := by
  have t := hu.time _ (pt_mem hR (angle y)) (push y 0)
  rw [h.plane_eq hy] at t
  rw [cloth, bc_low, ← t, ← map_sub]
  rw [Prod.mk_sub_mk, sub_zero, sub_self]
  rfl

theorem cloth_cd (hR : GoodR R) (hu : SWeak k R u) (a) (h : Tile y) :
    ContDiffAt ℝ 2 (cloth (bc k u a) a) y := by
  have c := (hu.cd _ (pt_mem hR (angle y))).comp
    (f := fun t => pt (angle t)) y (pt_on.comp h.angle_cd)
  have l := (low_on k).comp (h.angle_cd (m := 2))
  unfold cloth
  simp only [bc_low]
  exact (l.clm_apply (c.prodMk contDiffAt_const)).sub (l.clm_apply contDiffAt_const)

theorem seam_eq [Kerr.BLTheory] (hR : GoodR R) (hu : SWeak k R u) (a)
    (h : Tile y) (hy : y ∈ plane 3) :
    seam k y (jet (u ∘ push) y) = feed (bc k u a) a y := by
  have hx := (h.half hR).mpr (show 0 ≤ y 3 from (show y 3 = 0 from hy).ge)
  have p := push_cd (m := 2) h.1.ne'
  have c := hu.cd _ hx
  have d := (c.comp y p).differentiableAt two_ne_zero
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => ?_))
  · have r := (ink_cd (m := 1) k h).differentiableAt one_ne_zero
    refine (pd_clm_apply (i := i.1) r d).symm.trans ?_
    apply (pd_line (r.clm_apply d) i.1).unique
    refine (pd_line ((cloth_cd hR hu a h).differentiableAt two_ne_zero) i.1).congr_of_eventuallyEq ?_
    have f : Tendsto (fun t : ℝ => y + t • Pi.single i.1 1) (𝓝 0) (𝓝 y) := by
      simpa using! ((continuousAt_const (y := y)).add
        ((continuousAt_id (x := (0:ℝ))).smul
          (continuousAt_const (y := (Pi.single i.1 1 : V4))))).tendsto
    filter_upwards [f.eventually h.near] with t ht
    refine (low_plane hR hu a ht ?_).symm
    change (y + _) 3 = 0
    simp [i.2.symm, show y 3 = 0 from hy]
  · have t := jet_time hR hu (pt_mem hR (angle y)) (push y 0)
    rw [h.plane_eq hy] at t
    have z : back (push y) (jet (u ∘ push) y) = jet u (push y) :=
      congrArg (fun v => (v.1, v.2.1)) (h.rewind_state c)
    change high k _ (_ , 0) = upper _ _ - _
    rw [bc_upper (df hR hu _), z, t, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  · have e : (fun w => skew k ((u ∘ push) w)) =ᶠ[𝓝 y] 0 :=
      (p.continuousAt.eventually (hu.symm _ hx)).mono fun _ hw => (skew_zero _).mpr hw
    change skew k (pd i (u ∘ push) y) = 0
    rw [← pd_clm_comp _ d, e.pd_eq, pd_zero]

end

/-! # Collar estimates -/

section

open _root_.Filter Ax Chart Engine
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Continuing through the round boundary

Use Seeley extension in radius. We take the field to be stationary
throughout; thus the bounds are automatically uniform in time. -/

section
open _root_.Set

variable {k : Rank} {u : V 4 → k.R} {n : ℕ∞ω}

def stitch (p : V 3 × ℝ) : V 4 :=
  tx 0 ((p.2 + 3) • dir p.1)

def enter (z : V 3) : V 3 × ℝ := (z, rad z - 3)

def patch (u : V 4 → k.R) : V 4 → k.R :=
  Seeley.extend (u ∘ stitch) ∘ enter ∘ sp

theorem patch_time (u : V 4 → k.R) (x) : StationaryAt (patch u) x := by
  intro t
  simp only [patch, Function.comp_apply, sp_shiftT]

theorem patch_eq (hu : ∀ x ∈ screenDom 0, StationaryAt u x) :
    EqOn (patch u) u (screenDom 0) := by
  intro x hx
  have hr : 0 ≤ (enter (sp x)).2 := sub_nonneg.mpr hx.1
  rw [patch, Function.comp_apply, Function.comp_apply, Seeley.extend_nonneg hr]
  simp only [Function.comp_apply, stitch, enter, sub_add_cancel, rad_smul_dir]
  simpa [shiftT] using hu x hx (-x 0)

theorem stitch_rad {z : V 3} {t : ℝ} (hz : z ≠ 0) (ht : 0 ≤ t) :
    srad (stitch (z, t)) = t+3 := by
  simp only [srad, stitch, sp_tx, rad_smul, rad_dir hz, mul_one]
  exact abs_of_nonneg (by positivity)

theorem stitch_mem {z : V 3} {t : ℝ} (hz : z ≠ 0) (ht : 0 ≤ t) :
    stitch (z, t) ∈ screenDom 0 :=
  ⟨by rw [stitch_rad hz ht]; linarith, .inl rfl⟩

theorem patch_zero {x} (hx : srad x < 2) : patch u x = 0 := by
  apply Seeley.extend_far
  change srad x - 3 < _
  linarith

theorem patch_symm (hu : ∀ x ∈ screenDom 0, k.Symm (u x)) (x) : k.Symm (patch u x) := by
  by_cases h : sp x = 0
  · rw [patch_zero (by simp [srad, h])]
    exact k.symm_zero
  simp only [patch, Function.comp_apply]
  rcases le_or_gt 0 (enter (sp x)).2 with hx|hx
  · rw [Seeley.extend_nonneg hx]
    exact hu _ (stitch_mem h hx)
  · rw [Seeley.extend_neg hx]
    exact Finset.sum_induction _ _ (fun _ _ => Rank.Symm.add) k.symm_zero fun i _ =>
      (hu _ (stitch_mem h (Seeley.sample_pos i hx).le)).smul _

theorem stitch_cd {z : V 3} (hz : z ≠ 0) (t) :
    ContDiffAt ℝ n stitch (z, t) :=
  contDiffAt_const.tx ((contDiffAt_snd.add contDiffAt_const).smul
    ((contDiffAt_dir hz).comp (f := Prod.fst) (z, t) contDiffAt_fst))

theorem enter_cd {z} (hz : z ≠ 0) : ContDiffAt ℝ n enter z :=
  contDiffAt_id.prodMk ((contDiffAt_rad hz).sub contDiffAt_const)

variable [Seeley.Theory]

theorem patch_cd (hn : n ≤ ∞) (hu : ContDiffOn ℝ n u (screenDom 0)) :
    ContDiff ℝ n (patch u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hz : sp x = 0
  · have h : srad x < 2 := by simp [srad, hz]
    exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq <|
      (continuous_srad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ => patch_zero
  refine ContDiffAt.comp x ?_ ((enter_cd hz).comp x contDiff_sp.contDiffAt)
  refine Seeley.contDiffAt_extend hn fun t ht => ?_
  exact (hu _ (stitch_mem hz (Seeley.nonneg_of_mem ht))).comp_of_preimage_mem_nhdsWithin _
    (stitch_cd hz t).contDiffWithinAt <| by
      filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.eventually_ne hz] with ⟨y, t⟩ hy h
      exact stitch_mem h hy.2

omit [Seeley.Theory] in
theorem patch_parity
    (hp : ∀ x ∈ screenDom 0, k.pull inversion (u (inversion *ᵥ x)) = u x)
    (x) : k.pull inversion (patch u (inversion *ᵥ x)) = patch u x := by
  by_cases hz : sp x = 0
  · have h : srad x < 2 := by simp [srad, hz]
    rw [patch_zero h, patch_zero (by rwa [inversion_srad]), Rank.pull_zero]
  simp only [patch, Function.comp_apply, inversion_sp, enter, rad_neg]
  let v (p : V 3 × ℝ) := u (stitch (-p.1, p.2))
  change k.pullL inversion (Seeley.extend v (sp x, _)) = _
  rw [← Seeley.extend_map]
  refine Seeley.extend_congr (fun t ht => ?_)
  have e : stitch (-sp x, t) = inversion *ᵥ stitch (sp x, t) := by
    rw [← tx_sp (inversion *ᵥ _), inversion_time, inversion_sp]
    simp [stitch, dir]
  change k.pull inversion (u (stitch (-sp x, t))) = _
  rw [e, hp _ (stitch_mem hz (Seeley.nonneg_of_mem ht))]
  rfl

theorem patch_regular (hn : n ≤ ∞) (hu : ContDiffOn ℝ n u (screenDom 0))
    (hs : ∀ x ∈ screenDom 0, k.Symm (u x))
    (hp : ∀ x ∈ screenDom 0, k.pull inversion (u (inversion *ᵥ x)) = u x) :
    SRegular k n 0 (patch u) where
  symm _ _ := .of_forall (patch_symm hs)
  near_cd _ _ := .of_forall fun _ => (patch_cd hn hu).contDiffAt
  time x _ := patch_time _ x
  parity x _ := patch_parity hp x

/-- Extension bound. We state it below the screen, for fields already
defined smoothly through the screen (but only controlled on or above it). -/
theorem patch_bound (m : ℕ) :
    ∃ D : ℝ, ∀ {k : Rank} (u : V 4 → k.R) (x : V 4) (C : ℝ),
      srad x ∈ Ico 2 3 → 0 ≤ C →
      (∀ y : V 4, y 0 = 0 → srad y ∈ Icc 3 4 →
        ContDiffAt ℝ m u y ∧ jnorm m u y ≤ C) →
      jnorm m (patch u) x ≤ D * C := by
  let K := {z : V 3 | rad z ≤ 3} ∩ {z | 2 ≤ rad z}
  have cK : IsCompact K :=
    (isCompact_rad_le 3).inter_right (isClosed_le continuous_const continuous_rad)
  have ne {z} (hz : z ∈ K) : z ≠ 0 := by
    rintro rfl
    have : 2 ≤ rad (0 : V 3) := hz.2
    norm_num at this
  obtain ⟨A, hA⟩ := cK.exists_bound_of_continuousOn (f := jnorm m enter) fun _ hz =>
    (enter_cd (ne hz)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨B, hB⟩ := (cK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := jnorm m stitch) fun p hp =>
      (stitch_cd (ne hp.1) p.2).continuousAt_jnorm.continuousWithinAt
  let F : ℝ := m.factorial
  refine ⟨max 1 ‖spCLM 3‖ ^m *
    (F * (Seeley.cost m * (F * max 1 B ^m)) * max 1 A ^m), ?_⟩
  intro k u x C hx hC h
  let z := sp x
  have hz : z ∈ K := ⟨hx.2.le, hx.1⟩
  let v := Seeley.extend (u ∘ stitch)
  let C' := F * C * max 1 B ^m
  have hf : 0 ≤ F := Nat.cast_nonneg _
  have inner (t) (ht : t ∈ Seeley.touch (enter z).2) :
      ContDiffAt ℝ m (u ∘ stitch) (z, t) ∧ jnorm m (u ∘ stitch) (z, t) ≤ C' := by
    have ht' := Seeley.nonneg_of_mem ht
    have ht1 : t ≤ 1 :=
      (Seeley.touch_bounds (show (enter z).2 < 0 from sub_neg.mpr hx.2) ht).2.1.trans (by norm_num)
    obtain ⟨hd, hj⟩ := h (stitch (z, t)) rfl <| by
      rw [stitch_rad (ne hz) ht']
      constructor <;> linarith
    have hb := (le_abs_self _).trans (hB (z, t) ⟨hz, ht', ht1⟩)
    refine ⟨hd.comp _ (stitch_cd (ne hz) t),
      (jnorm_comp hd (stitch_cd (ne hz) t)).trans ?_⟩
    unfold C' F
    gcongr
  have hv : ContDiffAt ℝ m v (enter z) :=
    Seeley.contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) fun t ht => (inner t ht).1.contDiffWithinAt
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hj : jnorm m v (enter z) ≤ Seeley.cost m * C' := by
    refine Seeley.jnorm_extend_le
      (fun t ht => (inner t ht).1.contDiffWithinAt) hC' fun t ht => ?_
    change jnormWithin _ _ _ (z, t) ≤ _
    rw [jnormWithin_eq_jnorm (x := (z, t)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0))
      ⟨mem_univ _, Seeley.nonneg_of_mem ht⟩ (inner t ht).1]
    exact (inner t ht).2
  refine (jnorm_comp_clm (y := x) (spCLM 3)
    (hv.comp z (enter_cd (ne hz)))).trans ?_
  calc
    _ ≤ max 1 ‖spCLM 3‖ ^m * (F * (Seeley.cost m * C') * max 1 A ^m) := by
      gcongr
      refine (jnorm_comp hv (enter_cd (ne hz))).trans ?_
      have ha := (le_abs_self _).trans (hA z hz)
      have := Seeley.cost_one_le m
      unfold F
      gcongr
    _ = _ := by unfold C'; ring

end

open Ultra Ell.Reg

/-! ## Sphere data -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Hy ℝ} {α : ℝ} {m : ℕ} {k : Rank}

/-- Hölder on any smooth plot (four parameters suffice). -/
def Lace (α : ℝ) (m : ℕ) (f : Hy (S2 → E)) (C : Hy ℝ) : Prop :=
  ∀ {x : V4} {n : V4 → S2}, ContDiffAt ℝ ∞ (fun y => (n y).1) x →
    HC α m (Halo x) (fun y => f (n y)) C

def Casing (α : ℝ) (m : ℕ) (d : Hy (Door k)) (C : Hy ℝ) : Prop :=
  Lace α (m+2) d.1 C ∧ Lace α (m+1) (upper d) C

theorem exponent (ha : Goodα α) : α ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ha.1.le, ha.2.trans (by norm_num)⟩

theorem lace_chart {f : Hy (S2 → E)} {s : Set (V 3)} (ha : Goodα α)
    (hs : ∀ n : S2, n.1 ∈ s)
    (hf : HC α m (fun x => Ev (x ∈ s)) (f ∘ sph.toSph) C) :
    Lace α m f C := by
  intro x n hn
  have h := hf.precomp_near (U := Halo x) (exponent ha)
    (hn.of_le (finite _))
    (fun y hy => (halo_std x y).mp hy)
    (fun _ _ => .of_forall (hs _))
  exact h.congr_f (.of_forall (funext fun y => congrArg _ (to_val (n y))))

theorem norm_hb {u : S2 → E} {B} (g : Smooth u) (h : NormLE m α B u) :
    HB α m (Set.range (fun n : S2 => n.1)) (u ∘ sph.toSph) B where
  cd := by rintro _ ⟨n, rfl⟩; exact (g n).of_le (finite _)
  bound := by
    rintro l hl _ ⟨n, rfl⟩
    exact (norm_pds_le ((g n).of_le (finite _))).trans (h _ hl n).1
  holder := by
    rintro l hl _ ⟨n, rfl⟩ _ ⟨p, rfl⟩
    rw [dist_eq_norm_sub, pds_eq_iteratedFDeriv ((g n).of_le (finite _)),
      pds_eq_iteratedFDeriv ((g p).of_le (finite _)), ← sub_apply]
    exact (norm_cmm_single_one_le _ _).trans ((h _ hl n).2 p)

theorem lace_norm {u : Hy (S2 → E)} (ha : Goodα α)
    (g : Ev (Smooth u)) (h : Ev (NormLE m α C u)) :
    Lace α m u C :=
  lace_chart (s := Set.range (fun n : S2 => n.1)) ha (fun n => ⟨n, rfl⟩)
    (.of_ev ((g.and h).mono (fun h => norm_hb h.1 h.2)))

theorem casing_bound {d : Hy (Door k)} (ha : Goodα α)
    (g : Ev (Polished d)) (h : Ev (Face.Bound k α C d)) :
    Casing α 0 d C :=
  ⟨lace_norm ha g.left h.left, fun hn =>
    (lace_norm ha g.right.left h.right.left hn).prodMk
      (lace_norm ha g.right.right h.right.right.left hn)⟩

theorem local_cd {r} {u : V r → E} {x}
    (ha : Goodα α) (g : ContDiffAt ℝ ∞ u x) (m : ℕ) : HAt α m x u :=
  hAt_of_cd (exponent ha) (g.of_le (finite _))

theorem lace_smooth {u : S2 → E} (ha : Goodα α) (g : Smooth u) (m : ℕ) :
    Lace α m u 1 :=
  fun hn => local_cd ha (On.comp g hn) m

theorem casing_smooth {d : Door k} (ha : Goodα α) (g : Polished d) (m : ℕ) :
    Casing α m d 1 :=
  ⟨lace_smooth ha g.1 _, fun hn =>
    (lace_smooth ha g.2.1 _ hn).prodMk (lace_smooth ha g.2.2 _ hn)⟩

variable {R : Hy ℝ} {u f : Hy (V4 → k.R)} {a : Hy Aux}

section
variable [Kerr.BLTheory]

/-- Subtract off auxiliary columns before rotating. -/
theorem casing_base (ha : Goodα α) (hR : Ev (GoodR R)) (hu : Ev (SWeak k R u))
    (ha' : ‖a‖ ≲ C) (hc : Casing α m (bc k u a) C) :
    Casing α m (bc k u 0) C := by
  constructor
  · intro x n hn
    have v := local_cd ha ((low_on k).comp hn) (m+2)
    have t := HC.const (α := α) (k := m+2) (U := Halo x) ha'
    apply ((hc.1 hn).sub ((v.clm_apply (HC.zero.prodMk t)).of_one_mul)).congr_f
    refine .of_forall (funext fun y => ?_)
    dsimp only
    rw [bc_low, bc_low, ← map_sub]
    rw [Prod.mk_sub_mk, sub_zero, sub_self]
  · intro x n hn
    have v := local_cd ha ((high_on k).comp hn) (m+1)
    have t := HC.const (α := α) (k := m+1) (U := Halo x) ha'
    apply ((hc.2 hn).sub ((v.clm_apply (HC.zero.prodMk t)).of_one_mul)).congr_f
    filter_upwards [hR, hu] with _ hr hf
    funext y
    rw [bc_upper (df hr hf _), bc_upper (df hr hf _), ← map_sub,
      Prod.mk_sub_mk, sub_zero, sub_self]

end

/-! ## Passing into the shear chart -/

variable {τ : ℝ} {y : Hy V4}

private theorem push_near (hR : Ev (GoodR R))
    (hy : halfHalo 3 (z τ) y) :
    collar R (pole τ) (push y) := by
  have n := (halo_std _ _).mp hy.1
  constructor
  · rw [← push_z, halo_std]
    exact n.map (push_cd (m := ∞) (z_patch τ).1.ne').continuousAt
  · filter_upwards [n.ev (z_patch τ).near, hR, hy.2] with _ h hr hy
    exact (h.half hr).mpr hy

private theorem drop_near (hR : Ev (GoodR R))
    (hy : collar R (pole τ) y) :
    halfHalo 3 (z τ) (drop y) := by
  have n : Near (𝓝 (z τ)) (drop y) := by
    rw [← drop_pole]
    exact ((halo_std _ _).mp hy.1).map
      (drop_cd (m := ∞) (by rw [disc_pole]; norm_num)).continuousAt
  refine ⟨(halo_std _ _).mpr n, ?_⟩
  filter_upwards [n.ev (z_patch τ).near, hR, hy.2] with _ h hr hy
  exact (h.half hr).mp (by rw [push_drop]; exact hy)

private theorem push_hc {u : Hy (V4 → E)} (ha : Goodα α) (hR : Ev (GoodR R))
    (hu : HC α m (collar R (pole τ)) u C) :
    HC α m (halfHalo 3 (z τ)) (u ∘ push) C :=
  hu.precomp_near (exponent ha) (push_cd (z_patch τ).1.ne')
    (fun _ hy => (halo_std _ _).mp hy.1) (fun _ => push_near hR)

private theorem pull_within {u : Hy (V4 → E)} (ha : Goodα α) (hR : Ev (GoodR R))
    (hv : HCWithin α m (halfHalo 3 (z τ)) (u ∘ push) C) :
    HCWithin α m (collar R (pole τ)) u C := by
  obtain ⟨v, hv, e⟩ := hv
  refine ⟨v ∘ drop, hv.precomp_near (a := pole τ) (exponent ha)
    (drop_cd (by rw [disc_pole]; norm_num))
    (fun _ hy => (halo_std _ _).mp hy.1) (fun _ => drop_near hR), ?_⟩
  intro x hx
  simpa only [Function.comp_apply, push_drop] using e _ (drop_near hR hx)

private theorem feed_hc {d : Hy (Door k)} (hc : Casing α m d C) :
    HC α (m+1) (Halo (z τ)) (feed d 0) C := by
  have hn := (z_patch τ).angle_cd (m := ∞)
  unfold feed cloth
  have h : ∀ y, low k (angle y) (0, 0) = 0 := fun _ => map_zero _
  have t : ∀ y, high k (angle y) (0, 0) = 0 := fun _ => map_zero _
  simp only [h, t, sub_zero]
  exact (HC.pi fun i : Tan => (hc.1 hn).pd i.1).prodMk ((hc.2 hn).prodMk HC.zero)

theorem pole_gain [RegTheory] [Kerr.BLTheory]
    (ha : Goodα α) (hR : Ev (GoodR R)) (hu : Ev (SWeak k R u)) (he : Ev (SEq k R u f))
    (hf : HC α m (collar R (pole τ)) f C)
    (hd : Casing α m (bc k u 0) C)
    (hb : ∃ M : Hy ℝ, HC α 2 (collar R (pole τ)) u M)
    (hv : ∀ x : Hy V4, collar R (pole τ) x → ‖u x‖ ≲ C) :
    HCWithin α (m+2) (collar R (pole τ)) u C := by
  obtain ⟨M, hb⟩ := hb
  apply pull_within ha hR
  have hp := z_patch τ
  refine schauderSide (L := body k) (N := seam k)
    ⟨ha.1, ha.2.trans_lt (by norm_num)⟩ (.of_forall (show z τ 3 = 0 from rfl))
    (stable ha k τ) (.refl _) (.refl _)
    ((local_cd ha (body_cd k hp) m).subset fun _ hy => hy.1)
    ((local_cd ha (seam_cd k hp) _).subset fun _ hy => hy.1)
    ((push_hc ha hR hf).prodMk HC.zero) ((feed_hc hd).subset fun _ hy => hy.1)
    ⟨M, push_hc ha hR hb⟩ (fun _ hy => hv _ (push_near hR hy)) ?_ ?_
  · intro y hy
    filter_upwards [hR, hu, he, ((halo_std _ _).mp hy.1).ev hp.near, hy.2] with _ r s e p h
    exact body_eq r s e p h
  · intro y hy
    filter_upwards [hR, hu, ((halo_std _ _).mp hy.1).ev hp.near, hy.2]
      with _ r s p h using seam_eq r s 0 p h

/-! ## Continuity of boundary data -/

open MeasureTheory

theorem integral_near {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {f : Hy (S → E)} {v : S → E}
    (hf : Ev (Integrable f μ)) (hv : Integrable v μ) (hc : Continuous v)
    (h : ∀ t, ∀ x : Hy S, Near (𝓝 t) x → Near (𝓝 (v t)) (f x)) :
    Near (𝓝 (∫ t, v t ∂μ)) (∫ t, f t ∂μ) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let r := μ.real Set.univ
  have hr : 0 < r+1 := by unfold r; positivity
  let δ := ε/(r+1)
  have hp : 0 < δ := div_pos he hr
  have hδ : δ * r < ε := by
    calc
      _ < δ * (r+1) := mul_lt_mul_of_pos_left (lt_add_one _) hp
      _ = _ := div_mul_cancel₀ _ hr.ne'
  have g : Ev (∀ t, ‖f t - v t‖ ≤ δ) := by
    refine ev_forall.mpr fun x => ?_
    obtain ⟨t, _, hn⟩ := isCompact_univ.ultrafilter_le_nhds (ultra.map @x) (by simp)
    have a : Near (𝓝 (v t)) (v x) := Near.map hn hc.continuousAt
    have b := (Tendsto.sub (h t x hn) a).norm
    exact b.eventually (ge_mem_nhds (by simpa using hp))
  filter_upwards [hf, g] with _ hf g
  rw [dist_eq_norm_sub, ← integral_sub hf hv]
  exact (norm_integral_le_of_norm_le_const (.of_forall g)).trans_lt hδ

private theorem apply_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Hy (E →L[ℝ] F)} {x : Hy E} {B} {v}
    (h : Near (𝓝 B) A) (hx : Near (𝓝 v) x) :
    Near (𝓝 (B v)) (A x) :=
  Near.map (Tendsto.prodMk_nhds h hx) (continuous_fst.clm_apply continuous_snd).continuousAt

theorem bc_near [Kerr.BLTheory] {v : V4 → k.R}
    (hR : Ev (GoodR R)) (hu : Ev (SWeak k R u)) (hv : SWeak k 0 v)
    (hn : ∀ x : V4, srad x = 3 → ∀ y : Hy V4, Halo x y → Ev (srad y = 3) →
      Halo (jetTwo v x) (jetTwo u y))
    {b : Aux} (ha : Halo b a) : NearDoor (bc k u a) (bc k v b) := by
  have zero : GoodR 0 := Or.inl rfl
  have an := (halo_std _ _).mp ha
  have head : ∀ t, ∀ x : Hy S2, Near (𝓝 t) x →
      Near (𝓝 (jet v (pt t))) (jet u (pt x)) := by
    intro t x hx
    have p := hx.map (pt_on (m := ∞)).continuous.continuousAt
    have z := (halo_std _ _).mp
      (hn _ (srad_pt t) _ ((halo_std _ _).mpr p) (.of_forall (srad_pt _)))
    exact z.map (continuous_fst.prodMk continuous_snd.fst).continuousAt
  constructor
  · rw [halo_std, bc_aux zero hv]
    have i := integral_near (f := beat k u)
      ((hR.and hu).mono (fun h => beat_int h.1 h.2)) (beat_int zero hv) (beat_cts zero hv)
      (fun t x hx => apply_near (hx.map
        (accent_on (m := ∞) k).continuous.continuousAt) (head t x hx))
    refine Tendsto.congr' ?_ (Tendsto.add (an.map (offset k).continuous.continuousAt) i)
    filter_upwards [hR, hu] with _ r h using (bc_aux r h).symm
  intro t x h
  have hx : Near (𝓝 t) x :=
    sph.isometry_incl.tendsto_nhds_iff.mpr ((halo_std _ _).mp h)
  have la := apply_near
    (hx.map (low_on (m := ∞) k).continuous.continuousAt)
    (Tendsto.prodMk_nhds ((head t x hx).map continuous_fst.continuousAt) an)
  have up : Near (𝓝 (upper (bc k v b) t)) (upper (bc k u a) x) := by
    rw [bc_upper (df zero hv _)]
    refine Tendsto.congr' ?_ (apply_near
      (hx.map (high_on (m := ∞) k).continuous.continuousAt)
      (Tendsto.prodMk_nhds (head t x hx) an))
    filter_upwards [hR, hu] with _ r h using (bc_upper (df r h _)).symm
  rw [halo_std, halo_std, halo_std, bc_low]
  refine ⟨Tendsto.congr' ?_ la, up.map continuous_fst.continuousAt,
    up.map continuous_snd.continuousAt⟩
  filter_upwards with _ using (bc_low _).symm

/-! ## Rotating -/

open Shoot

section
variable (g : G) {x : V4}

def drag (k : Rank) : k.R →L[ℝ] k.R := (k.pullL g.mat).toContinuousLinearMap

private theorem low_turn {u : V4 → k.R} (n : S2) :
    drag g k ((bc k u 0).1 (g.onS n)) = (bc k (rotate k g u) 0).1 n := by
  cases k
  · exact (rotate_pt g n .v _).symm
  · exact (kin_rotate g n).symm

private theorem high_turn [Kerr.BLTheory] {r : ℝ} {u : V4 → k.R}
    (hr : GoodR r) (h : SWeak k r u) (n : S2) :
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (drag g .v)) (upper (bc k u 0) (g.onS n)) =
      upper (bc k (rotate k g u) 0) n := by
  cases k
  · exact map_zero _
  · symm
    have df := df hr h (g.onS n)
    simp only [upper, bc, (post_linear _).map_zero, sub_zero]
    rw [bend_rotate g n df, B_pt_rotate g n df, g.tr_conj]
    rfl

theorem casing_turn [Kerr.BLTheory] (hR : Ev (GoodR R)) (hu : Ev (SWeak k R u))
    (h : Casing α m (bc k u 0) C) :
    Casing α m (bc k (rotate k g u) 0) C := by
  constructor <;> intro z n hn <;>
    have hc : ContDiffAt ℝ ∞ (fun y => (g.onS (n y)).1) z :=
      g.space.contDiff.contDiffAt.comp _ hn
  · exact ((h.1 hc).map (drag g k)).congr_f (.of_forall (funext fun _ => low_turn ..))
  · apply ((h.2 hc).map ((ContinuousLinearMap.id ℝ ℝ).prodMap (drag g .v))).congr_f
    filter_upwards [hR, hu] with _ r h using funext fun _ => high_turn g r h _

theorem turn_near (hy : collar R x y) : collar R (g.mat *ᵥ x) (g.mat *ᵥ y) := by
  refine ⟨(halo_std _ _).mpr (((halo_std _ _).mp hy.1).map
    g.mat.mulVecLin.toContinuousLinearMap.continuous.continuousAt), ?_⟩
  filter_upwards [hy.2] with _ h using g.maps_screen h

theorem turn_hc (ha : Goodα α) (h : HC α m (collar R (g.mat *ᵥ x)) u C) :
    HC α m (collar R x) (rotate k g u) C :=
  (h.precomp_near (exponent ha)
    g.mat.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt
    (fun _ hy => (halo_std _ _).mp hy.1) (fun _ => turn_near g)).map (drag g k)

theorem turn_back (ha : Goodα α)
    (h : HCWithin α m (collar R x) (rotate k g u) C) :
    HCWithin α m (collar R (g.mat *ᵥ x)) u C := by
  obtain ⟨v, hv, e⟩ := h
  refine ⟨_, turn_hc g⁻¹ ha (by rw [G.mat_inv, g.cancel]; exact hv), ?_⟩
  intro y hy
  have hz := turn_near g⁻¹ hy
  rw [G.mat_inv, g.cancel] at hz
  filter_upwards [e _ hz] with _ he
  rw [rotate, G.mat_inv, ← he, rotate, g.cancel', ← Rank.pull_mul, g.orth', Rank.pull_one]

theorem reaches (hx : srad x = 3) : ∃ g : G, ∃ τ, g.mat *ᵥ pole τ = x := by
  obtain ⟨g, e⟩ := G.transitive Pole.north (dirn x)
  refine ⟨g, x 0 * g.sign, ?_⟩
  have h : pt (dirn x) = shiftT (-(x 0)) x := by simpa only [hx, ray, pt] using ray_dirn x
  rw [pole, g.shift, mul_assoc, ← pow_two, g.sign_sq, mul_one, g.on_pt, e, h]
  simp [shiftT]

theorem turn_bound (h : ‖u (g.mat *ᵥ y)‖ ≲ C) : ‖rotate k g u y‖ ≲ C := by
  change ‖drag g k (u _)‖ ≲ C
  exact (Ultra.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((drag g k).le_opNorm _))).trans (h.const_mul _)

end

variable {x : V4}

theorem gain_wall [Kerr.BLTheory] [RegTheory] [ReductionTheory]
    (ha : Goodα α) (hR : Ev (GoodR R)) (hu : Ev (SWeak k R u)) (he : Ev (SEq k R u f))
    (hx : srad x = 3)
    (hf : HC α m (collar R x) f C)
    (hd : Casing α m (bc k u a) C) (ha' : ‖a‖ ≲ C)
    (hb : ∃ M : Hy ℝ, HC α 2 (collar R x) u M)
    (hv : ∀ y : Hy V4, collar R x y → ‖u y‖ ≲ C) :
    HCWithin α (m+2) (collar R x) u C := by
  obtain ⟨g, τ, rfl⟩ := reaches hx
  obtain ⟨M, hb⟩ := hb
  apply turn_back g ha
  refine pole_gain ha hR (hu.mono fun h => regular_rotate g h)
    ((hu.and he).mono fun h => SEq_rotate g h.1 h.2)
    (turn_hc g ha hf)
    (casing_turn g hR hu (casing_base ha hR hu ha' hd))
    ⟨M, turn_hc g ha hb⟩ (fun _ hy => turn_bound g (hv _ (turn_near g hy)))

theorem gain [Kerr.BLTheory] [RegTheory] [ReductionTheory] [InteriorTheory]
    (ha : Goodα α) (hu : Ev (SWeak k 0 u)) (he : Ev (SEq k 0 u f)) (hx : x ∈ screenDom 0)
    (hf : HC α m (collar 0 x) f C)
    (hd : Casing α m (bc k u a) C) (ha' : ‖a‖ ≲ C)
    (hb : ∃ M : Hy ℝ, HC α 2 (collar 0 x) u M)
    (hv : ∀ y : Hy V4, collar 0 x y → ‖u y‖ ≲ C) :
    HCWithin α (m+2) (collar 0 x) u C := by
  rcases hx.1.eq_or_lt with e|e
  · exact gain_wall ha (.of_forall (.inl rfl)) hu he e.symm hf hd ha' hb hv
  · obtain ⟨M, hb⟩ := hb
    have n (y : Hy V4) (hy : Halo x y) : collar 0 x y :=
      ⟨hy, (Exhaust.band (.inl (.of_forall rfl)) hy.lim e)⟩
    exact ((Apriori.bl_boost ha (screenDom_sub hx)
      (hf.subset n) ⟨M, hb.subset n⟩ (fun _ hy => hv _ (n _ hy))
      (fun _ hy => (hu.and (n _ hy).2).mono fun h => h.1.time _ h.2)
      (fun _ hy => (he.and (n _ hy).2).mono fun h => h.1 h.2)).subset
        (fun _ hy => hy.1)).toWithin

/-! ## Returning to a smooth through-boundary representative -/

theorem gain_rep (hR : Ev (GoodR R)) (hu : Ev (SOK k R u))
    (h : HCWithin α m (collar R x) u C) :
    HC α m (collar R x) u C :=
  let ⟨_, hv, e⟩ := h
  hv.congrOn (hR.mono uniqueDiffOn_screenDom)
    (fun _ hy => (hu.and hy.2).mono fun p => (p.1.cd _ p.2).of_le (finite _))
    (fun y hy => (e y hy).mono Eq.symm)

theorem gain_cd {u : V4 → E} (hx : x ∈ screenDom 0)
    (h : HCWithin α m (collar 0 x) u C) :
    ContDiffWithinAt ℝ m u (screenDom 0) x := by
  obtain ⟨v, hv, e⟩ := h
  obtain ⟨r, hr, h⟩ := halo_saturate_on (screenDom 0) (fun y => u y = v y) e
  apply ev_const.mp
  filter_upwards [h, hv.cd x ⟨.refl _, .of_forall hx⟩] with _ h hv
  exact hv.contDiffWithinAt.congr_of_eventuallyEq
    (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr)) fun _ hy => h _ hy.symm)
    (h _ ⟨Metric.mem_ball_self hr, hx⟩)

theorem closed_screen (r : ℝ) : IsClosed (screenDom r) := by
  cases eq_or_ne r 0 with
  | inl h => simpa only [screenDom, h, true_or, and_true] using
      isClosed_le (continuous_const (y := (3:ℝ))) continuous_srad
  | inr h =>
    simp only [screenDom, h, false_or]
    exact (isClosed_le continuous_const continuous_srad).inter
      (isClosed_le continuous_srad continuous_const)

theorem local_cost (ha : Goodα α) (hu : Ev (SOK k R u)) (m : ℕ) (x) :
    ∃ M : Hy ℝ, HC α m (collar R x) u M :=
  exists_hc_on (exponent ha) (.of_forall (closed_screen _))
    (fun _ hy => (hu.and hy.2).mono fun h => (h.1.cd _ h.2).of_le (finite _))

theorem jets_eq {r : ℝ} {u v : V4 → k.R} (hr : GoodR r)
    (hu : SWeak k r u) (hv : SWeak k r v) (e : Set.EqOn u v (screenDom r)) :
    Set.EqOn (jetTwo u) (jetTwo v) (screenDom r) :=
  fun _ hx => jetTwo_eqOn (hu.cd _ hx) (hv.cd _ hx) (uniqueDiffOn_screenDom hr) hx e

theorem seq_congr {r : ℝ} {u v f : V4 → k.R} (h : SEq k r u f)
    (e : Set.EqOn (jetTwo u) (jetTwo v) (screenDom r)) :
    SEq k r v f := by
  intro x hx
  rw [← h hx, schwarzOp, schwarzOp, L_eq, L_eq, e hx]

theorem boundaryTheory [Kerr.BLTheory] [RegTheory] [ReductionTheory]
    [InteriorTheory] [Seeley.Theory] : BoundaryTheory where
  extend hd hu hs ht hp := ⟨_, patch_regular hd hu hs hp, patch_eq ht⟩
  bc_near hr hu hv hn _ _ ha := Frame.bc_near hr hu hv hn ha
  boost ha hr hu he hd ha' hx hv hf :=
    gain_rep hr hu (gain_wall ha hr (hu.mono fun h => h.weak) he hx hf
      (casing_bound ha ((hr.and hu).mono fun h => polished h.1 h.2) hd)
      ha' (local_cost ha hu _ _) hv)
  upgrade {k α p C u f a} ha hp hu hb hf he hd := by
    have hc : ContDiffOn ℝ ∞ u (screenDom 0) := by
      refine contDiffOn_infty.mpr fun m x hx => ?_
      have low := Apriori.collar_compact ha hp (.inl (.of_forall rfl)) (.of_forall hu) (.of_forall hb) hx
      exact (gain_cd hx (gain (f := f) ha (.of_forall hu) (.of_forall fun h => he h) hx
        ((local_cd ha (hf.cd _ hx) m).subset fun _ hy => hy.1)
        (casing_smooth ha hd _) (.const ‖a‖) ⟨_, low⟩
        (low.bound [] (Nat.zero_le _)))).of_le (by exact_mod_cast Nat.le_add_right m 2)
    have hv : SOK k 0 (patch u) := patch_regular le_rfl hc
      (fun _ hx => (hu.symm _ hx).self_of_nhds) hu.parity
    have e := patch_eq hu.time
    have eq := jets_eq (.inl rfl) hu hv.weak e.symm
    exact ⟨_, hv, e, Zone.BdX.congr hb eq, seq_congr he eq, bc_eq (.inl rfl) hv.weak hu e⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Face.Frame.boundaryTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Frame
