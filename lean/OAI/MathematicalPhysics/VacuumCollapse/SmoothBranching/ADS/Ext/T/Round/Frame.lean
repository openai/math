module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# pp frames

A measurement criterion in the null pair frame of `Atlas`, at
points of a belt. If the full metric looks like the first-order Kerr
model, and the tiny `uu` component matches in greater refinement a
prescribed Newton potential (up to a constant), we get a pp metric
approximation. This uses an appropriate boost (whose time line may
pick up a small velocity in longitude to deal with that constant).

This file works in computational coordinates of a glider belt; a
prior screw near identity is compatible with the criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Frame

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Glide Stage
open scoped Matrix

variable [Request] [Design] [Block]

abbrev slope : K := K.real (2 / (3 * √3))
abbrev c3 : K := K.real (√3)

def shell : KMat 2 2 := Matrix.diagonal (vec2 c3 (1 / 3))
def swap : KMat 2 2 := Matrix.of (vec2 (vec2 0 1) (vec2 1 0))
def iso : KMat 4 4 := diag2 swap 1
/-- Change of components (unboosted belt frame to Atlas null pair). -/
def transfer : KMat 4 4 := diag2 (Atlas.frame⁻¹ * shell) 1
def tickMetric : KMat 4 4 := transferᵀ * iso * transfer

private lemma sqrt_pos : c3 ≠ 0 :=
  ((map_ne_zero K.real).mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')

omit [Request] [Design] [Block] in
private lemma four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma diag_one : (diag2 1 1 : KMat 4 4) = 1 := by
  apply Matrix.ext; apply four <;> apply four <;> rfl

lemma diag_eta : (diag2 (keta 2) 1 : KMat 4 4) = keta 4 := by
  apply Matrix.ext; apply four <;> apply four <;> rfl

private lemma diag_relation (R : K → K → Prop) {A B C D : KMat 2 2} (z : R 0 0)
    (h : ∀ i j, R (A i j) (C i j)) (k : ∀ i j, R (B i j) (D i j)) :
    ∀ i j, R (diag2 A B i j) (diag2 C D i j) :=
  four (four (h 0 0) (h 0 1) z z) (four (h 1 0) (h 1 1) z z)
    (four z z (k 0 0) (k 0 1)) (four z z (k 1 0) (k 1 1))

lemma diag_price {p : ℝ} {A B : KMat 2 2} (h : Price p A) (k : Price p B) :
    Price p (diag2 A B) :=
  price_matrix_iff.mpr (diag_relation (C := A) (D := B) (fun x _ => Price p x)
    .zero (price_matrix_iff.mp h) (price_matrix_iff.mp k))

private lemma diag_near {p : ℝ} {A C : KMat 2 2} (h : Price p (A - C)) :
    Price p (diag2 A 1 - diag2 C 1) :=
  price_matrix_iff.mpr (diag_relation (fun x y => Price p (x - y)) (by simp)
    (price_matrix_iff.mp h) (by simp))

private lemma shell_price : Price 0 shell := by
  rw [price_matrix_iff]
  intro i j; fin_cases i <;> fin_cases j
  · exact Price.real _
  · exact Price.zero
  · exact Price.zero
  · change Price 0 (1 / 3 : K)
    zprice []

lemma iso_price : Price 0 iso := by
  refine diag_price ?_ (by zprice [])
  rw [price_matrix_iff]
  intro i j; fin_cases i <;> fin_cases j
  · exact Price.zero
  · exact Price.one
  · exact Price.one
  · exact Price.zero

lemma transfer_price : Price 0 transfer :=
  diag_price (by zprice [Atlas.frame_inv_limited.price, shell_price]) (by zprice [])

lemma tickMetric_price : Price 0 tickMetric := by
  unfold tickMetric
  zprice [transfer_price, iso_price]

private lemma tickMetric_eq :
    tickMetric = diag2 (shellᵀ * Atlas.fiberPolar Atlas.rad 0 * shell) 1 := by
  rw [tickMetric, transfer, iso, diag2_transpose, diag2_mul, diag2_mul,
    Matrix.transpose_one, one_mul, one_mul]
  apply congrArg (fun x => diag2 x 1)
  have h : swap = Atlas.fiber 0 := by
    ext i j
    rw [Atlas.fiber_zero]
    fin_cases i <;> fin_cases j <;> rfl
  have p : Atlas.frame * (Atlas.frame⁻¹ * shell) = shell := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ Atlas.frame_det_unit, one_mul]
  rw [h, Atlas.fiber, Atlas.mer_zero, vec2_zero, vec2_one]
  generalize Atlas.frame⁻¹ * shell = g at *
  rw [show gᵀ * (Atlas.frameᵀ * Atlas.fiberPolar Atlas.rad 0 * Atlas.frame) * g =
      (Atlas.frame * g)ᵀ * Atlas.fiberPolar Atlas.rad 0 * (Atlas.frame * g)
      by simp only [Matrix.transpose_mul, mul_assoc], p]

open Atlas in
private lemma close2 :
    Price sVal (shellᵀ * fiberPolar Atlas.rad 0 * shell - keta 2) := by
  have hr : ExactPrice 0 Atlas.rad := rad_sh.exactPrice (by norm_num)
  have hz : Price sVal (Atlas.rad - 3) := by
    rw [Atlas.rad, add_sub_cancel_left]
    zprice []
  have hp : Price sVal spin := by unfold spin; zprice []
  have sq3 : c3 ^ 2 = 3 := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  rw [fiberPolar_equator, shell, Matrix.diagonal_transpose, price_matrix_iff]
  intro i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j
  · change Price sVal (c3 * (-1 + 2 / Atlas.rad) * c3 - -1)
    rw [mul_right_comm, ← sq, sq3]
    convert (show Price sVal ((Atlas.rad - 3) * (-(2 / Atlas.rad))) by zprice [hz, hr]) using 1
    karith [div_mul_cancel₀ 2 rad_pos.ne']
  · change Price sVal (c3 * (-(2 / Atlas.rad) * spin) * (1 / 3) - 0)
    zprice [hr, hp]
  · change Price sVal ((1 / 3) * (-(2 / Atlas.rad) * spin) * c3 - 0)
    zprice [hr, hp]
  · change Price sVal ((1 / 3) * (Atlas.rad ^ 2 + spin ^ 2 + 2 / Atlas.rad * spin ^ 2) * (1 / 3) - 1)
    convert (show Price sVal (((Atlas.rad - 3) * (Atlas.rad + 3) + (1 + 2 / Atlas.rad) * spin ^ 2) / 9)
      by zprice [hr, hp, hz]) using 1
    karith

lemma close : Price sVal (tickMetric - keta 4) := by
  rw [tickMetric_eq]
  rw [← diag_eta]
  exact diag_near close2

/-! ## Two columns of a pp transformation -/

def columns (a q : K) : KMat 2 2 :=
  Matrix.of (vec2 (vec2 a⁻¹ a) (vec2 (q * a⁻¹) a))

def stepPP (a q : K) : KMat 4 4 :=
  diag2 (columns a q) 1

private def pureU (v : K) : KMat 4 4 := Matrix.single 0 0 v

def template (v : K) : KMat 4 4 :=
  diag2 (Matrix.of (vec2 (vec2 v 1) (vec2 1 0))) 1

section
variable {a q : K} {r : ℝ}

private lemma step_diff (ha : ExactPrice hVal a) (hq : Price (2 * hVal) q) :
    Price 0 (stepPP a q - pureU a⁻¹) := by
  have z : Price 0 (0 - 0 : K) := by zprice []
  have o : Price 0 (1 - 0 : K) := by zprice []
  have p : Price 0 (a - 0) := by zprice [ha]
  have u : Price 0 (q * a⁻¹ - 0) := by zprice [hq, ha]
  have v : Price 0 (a⁻¹ - a⁻¹) := by zprice []
  rw [price_matrix_iff]
  exact four (four v p z z) (four u p z z) (four z z o z) (four z z z o)

private lemma pure_diffusion (u : K) (E : KMat 4 4) :
    (pureU u)ᵀ * E * pureU u = pureU (E 0 0 * u ^ 2) := by
  unfold pureU
  rw [Matrix.transpose_single, Matrix.single_mul_mul_single]
  apply congrArg _
  karith

private lemma pure_remainder (ha : ExactPrice hVal a) (hq : Price (2 * hVal) q)
    {E : KMat 4 4} (he : Price DVal E) :
    Price εVal ((stepPP a q)ᵀ * E * stepPP a q - pureU (E 0 0 * (a⁻¹) ^ 2)) := by
  let P := pureU a⁻¹
  let C := stepPP a q
  have hd : Price 0 (C - P) := step_diff ha hq
  have hp : Price (-hVal) P := by
    rw [price_matrix_iff]
    intro i j
    unfold P pureU
    rw [Matrix.single, Matrix.of_apply]
    split
    · zprice [ha]
    · exact Price.zero
  have hc : Price (-hVal) C := by zprice [hp, hd]
  rw [← pure_diffusion]
  change Price εVal (Cᵀ * E * C - Pᵀ * E * P)
  rw [← sub_add_sub_cancel _ (Pᵀ * E * C), ← mul_sub,
    ← sub_mul, ← sub_mul, ← Matrix.transpose_sub]
  zprice [hc, hp, hd, he]

private lemma iso_step_eq (ha : a ≠ 0) :
    (stepPP a q)ᵀ * iso * stepPP a q =
      diag2 (Matrix.of (vec2
        (vec2 (2 * q * (a⁻¹) ^ 2) (1 + q))
        (vec2 (1 + q) (2 * a ^ 2)))) 1 := by
  rw [stepPP, iso, diag2_transpose, diag2_mul, diag2_mul, Matrix.transpose_one,
    one_mul, one_mul]
  apply congrArg (fun x => diag2 x 1)
  have hq := show q * a⁻¹ * a = q by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  ext i j
  simp only [columns, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, vec2_zero, vec2_one,
      mul_one, mul_zero, zero_add, add_zero] <;>
    karith [hq, inv_mul_cancel₀ ha]

lemma measure {A : KMat 4 4} {v : K} (ha : ExactPrice hVal a) (hq : Price (2 * hVal) q)
    (he : Price DVal (A - iso)) (hr : r ≤ εVal)
    (hu : Price (2 * hVal + r) (A 0 0 + 2 * q - v * a ^ 2)) :
    Price r ((stepPP a q)ᵀ * A * stepPP a q - template v) := by
  let C := stepPP a q
  let u := A 0 0 * (a⁻¹) ^ 2
  have e : Price εVal (Cᵀ * A * C - (Cᵀ * iso * C + pureU u)) := by
    have h := pure_remainder ha hq he
    rw [mul_sub, sub_mul, Matrix.sub_apply, show iso 0 0 = 0 from rfl,
      sub_zero, sub_sub] at h
    exact h
  change Price r (Cᵀ * A * C - template v)
  rw [← sub_add_sub_cancel _ (Cᵀ * iso * C + pureU u)]
  refine (e.mono hr).add ?_
  have p : Price r (2 * q * (a⁻¹) ^ 2 + u - v) := by
    have g : Price r ((A 0 0 + 2 * q - v * a ^ 2) * (a⁻¹) ^ 2) := by zprice [hu, ha]
    convert g using 1
    rw [sub_mul, mul_assoc v, ← mul_pow, mul_inv_cancel₀ ha.low.ne_zero]
    unfold u
    karith
  have p1 : Price r (1 + q + 0 - 1) := by simpa using (show Price r q by zprice [hq, hr])
  have p2 : Price r (2 * a ^ 2 + 0 - 0) := by zprice [ha, hr]
  have p3 : Price r (0 + 0 - 0 : K) := by zprice []
  have p4 : Price r (1 + 0 - 1 : K) := by rw [add_zero]; zprice []
  unfold C
  rw [iso_step_eq ha.low.ne_zero, price_matrix_iff]
  exact four (four p p1 p3 p3) (four p1 p2 p3 p3) (four p3 p3 p4 p3) (four p3 p3 p3 p4)

end

/-! ## Boost parameters -/

section
variable [Ridge] [Loop]

def scale (l : Lane) := hZ * K.real (Loop.G l)

open Atlas in
/-- Boost producing the pp columns. -/
def boost (l : Lane) (q : K) : Boost K :=
  let t := (Belt.base l).len * tick
  let a := scale l
  ⟨t * (1 - q) / a, t * (omega 0 - omega 1 * q) / a, t * (omega 0 - omega 1) * a⟩

variable [Loop.Layout] (l : Lane)

private theorem length_pos : 0 < (Belt.base l).len :=
  mul_pos (mon_pos DVal) ((Shadows.real _).pos (Loop.Layout.L_pos l))

lemma scale_exact : ExactPrice hVal (scale l) := by
  simpa [scale] using
    (ExactPrice.mon hVal).mul ((Shadows.real _).exactPrice (Loop.Layout.G_pos l).ne')

open Atlas in
lemma boost_transfer (q : K) :
    transfer * (boost l q).basis (Belt.base l) = stepPP (scale l) q := by
  have e : shell * (boost l q).fiber (Belt.base l) =
      Atlas.frame * columns (scale l) q := by
    have hp (x : K) : c3 * (x / c3) = x := mul_div_cancel₀ _ sqrt_pos
    have hg (x : K) :
        ((Belt.base l).len * x) / (Belt.base l).len = x :=
      mul_div_cancel_left₀ _ (length_pos l).ne'
    ext i j
    rw [shell, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Boost.fiber, boost, Atlas.frame,
        columns, Matrix.of_apply, vec2_zero, vec2_one]
    · rw [hp, mul_assoc (Belt.base l).len, mul_div_assoc, hg]
      karith
    · karith
    · rw [mul_div_assoc 3, mul_assoc (Belt.base l).len, mul_div_assoc, hg]
      karith
    · rw [mul_div_assoc 3, mul_assoc, mul_assoc, hg]
      karith
  rw [transfer, Boost.basis, stepPP, diag2_mul, one_mul, mul_assoc, e,
    ← mul_assoc, Matrix.nonsing_inv_mul _ Atlas.frame_det_unit, one_mul]

omit [Ridge] [Loop] [Loop.Layout] in
private lemma both {x y : K} {r : ℝ} (hy : 0 < y) (hr : 0 < r) (h : Shadows (x / y) r) :
    0 < x ∧ BothLimited x y :=
  ⟨(div_pos_iff_of_pos_right hy).mp (h.pos hr), h.limited,
    by simpa using (h.inv hr.ne').limited⟩

open Atlas in
lemma boost_sized {q : K} (hq : Price (2 * hVal) q) :
    (boost l q).Sized (Belt.base l) := by
  let len := (Belt.base l).len
  have hl : 0 < len := length_pos l
  have hG := Loop.Layout.G_pos l
  have up {x : K} {r : ℝ} (hr : 0 < r) (hx : Shadows x r) :
      0 < len * tick * x / scale l ∧ BothLimited (len * tick * x / scale l) (len / hZ) := by
    refine both (div_pos hl (mon_pos _)) (div_pos
      (mul_pos (show 0 < √(3 / 2) by positivity) hr) hG) ?_
    rw [scale, div_div_div_comm, mul_assoc, mul_div_cancel_left₀ _ hl.ne',
      mul_div_cancel_left₀ _ (mon_pos hVal).ne']
    exact (tick_sh.mul hx).div (.real _) hG.ne'
  have dn {x : K} {r : ℝ} (hr : 0 < r) (hx : Shadows x r) :
      0 < len * tick * x * scale l ∧ BothLimited (len * tick * x * scale l) (len * hZ) := by
    refine both (mul_pos hl (mon_pos _)) (mul_pos
      (mul_pos (show 0 < √(3 / 2) by positivity) hr) hG) ?_
    rw [scale, ← div_mul_div_comm, mul_assoc, mul_div_cancel_left₀ _ hl.ne',
      mul_div_cancel_left₀ _ (mon_pos hVal).ne']
    exact (tick_sh.mul hx).mul (.real _)
  have q0 := (hq.high (by price [])).shadows
  have ht := up (by norm_num) (Shadows.one.sub q0)
  have hz := up (by simp)
    (omega_zero_sh.sub (omega_one_sh.mul q0))
  have hv := dn (by karith [show 0 < √3 by positivity]) (omega_zero_sh.sub omega_one_sh)
  exact ⟨ht.1, hz.1, hv.1, ht.2, hz.2, hv.2⟩

/-! ## Criterion -/

variable (θ : KV 2)

def lead (z : KV 2) :=
  -2 * shadowZ (KV 2 × KV 2) K (Function.uncurry (Loop.potential l)) (θ, z)

omit [Loop.Layout] in
private lemma coarse {z : KV 2} (hz : z ∈ (Belt.base l).box)
    {A : KMat 4 4} (e : Price (2 * hVal) (A - (1 + slope * (Belt.base l).x z 0) • iso)) :
    Price DVal (A - iso) := by
  have h := hz.choose_spec.2.price
  have x : Price DVal ((Belt.base l).x z 0) := by
    change Price DVal (DZ * _ + DZ * _ * z 0)
    zprice [h]
  rw [add_smul, one_smul, ← sub_sub] at e
  zprice [e, x, iso_price]

end

/-! ## Reading the tensor on the meridian -/

section
open Ell Ell.Mer
variable [Ridge] [Loop]
local notation "belt" => Belt.base

private lemma polar (l : Lane) (z : KV 2) :
    (belt l).polar 0 0 z = Atlas.polar (atX ((belt l).x z)) := by
  rw [Belt.polar, Atlas.polar, atX, top2_stack2, bot2_stack2, Matrix.mulVec_zero]
  congr 1
  exact ext2 rfl rfl

lemma point_eq (l : Lane) (z : KV 2) :
    (belt l).send 0 0 z = point ((belt l).x z) := congrArg AxK.polar (polar l z)

lemma frame_eq (l : Lane) (z : KV 2) :
    (belt l).frame 0 0 z = Mer.jac ((belt l).x z) * transfer := by
  rw [Belt.frame, polar, Mer.jac, Atlas.chartJac, mul_assoc, transfer, Atlas.polarJac, atX,
    bot2_stack2, diag2_mul, ← mul_assoc Atlas.frame,
    Matrix.mul_nonsing_inv _ Atlas.frame_det_unit, one_mul, mul_one]
  rfl

lemma met_eq (l : Lane) (g : MetricK) (z : KV 2) :
    (belt l).met g z = transferᵀ * pullG g ((belt l).x z) * transfer := by
  rw [Belt.met, Belt.pull, pullG, point_eq, frame_eq, Matrix.transpose_mul]
  simp only [mul_assoc]

end

section Screw

open Ell Ell.Mer
variable (d : Screw K)

private def ctime : KMat 2 2 :=
  Matrix.of (vec2 (vec2 d.a 0) (vec2 d.b 1))

private def tweak : KMat 4 4 :=
  diag2 (Atlas.frame⁻¹ * ctime d * Atlas.frame) 1

private lemma map0 (X : KV 4) (hx : X 0 = 0) : d.map X = X := by
  rw [Screw.map, hx, mul_zero, mul_zero]
  change AxK.rot 0 _ = X
  apply ext4 <;> simp [AxK.rot, hx]

private lemma jet0 [Screw.Theory] (p : KV 4) (hp : p 0 = 0) :
    d.jet (AxK.polar p) * AxK.polarJac p =
    AxK.polarJac p * diag2 (ctime d) 1 := by
  have e : d.polarMap p = p := by
    rw [Screw.polarMap, hp, mul_zero, mul_zero, add_zero]
    exact ext4 hp.symm rfl rfl rfl
  have j : diag2 (ctime d) 1 = d.polarJet := by
    apply Matrix.ext; apply four <;> apply four <;> rfl
  rw [Screw.Theory.zoom.jet_polar, e, j]

private lemma screw_eq [Screw.Theory] (g : MetricK) (x) :
    pullG (d.pull g) x = (tweak d)ᵀ * pullG g x * tweak d := by
  have ht : Atlas.polar (atX x) 0 = 0 := by
    rw [Atlas.polar, atX, top2_stack2, Matrix.mulVec_zero]
    rfl
  have e : d.jet (point x) * Mer.jac x = Mer.jac x * tweak d := by
    rw [Mer.jac, Atlas.chartJac, point, Atlas.chart, ← mul_assoc, jet0 d _ ht,
      mul_assoc, mul_assoc, tweak, Atlas.polarJac, diag2_mul, diag2_mul, one_mul, mul_one,
      ← mul_assoc Atlas.frame, ← mul_assoc Atlas.frame,
      Matrix.mul_nonsing_inv _ Atlas.frame_det_unit, one_mul]
  rw [pullG, Screw.pull, map0 d (point x) ht,
    ← mul_assoc _ _ (d.jet _), mul_assoc _ (d.jet _), e,
    ← mul_assoc _ _ (g _), ← Matrix.transpose_mul, e,
    Matrix.transpose_mul, pullG]
  simp only [mul_assoc]

private lemma tweak_close (hd : Screw.Close (2 * hVal) d 1) :
    Price (2 * hVal) (tweak d - 1) := by
  have f : Price (2 * hVal) (ctime d - 1) := by
    rw [price_matrix_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hd.1
    · change Price _ (0 - 0 : K); zprice []
    · exact hd.2
    · change Price _ (1 - 1 : K); zprice []
  have h : Price (2 * hVal) (Atlas.frame⁻¹ * (ctime d - 1) * Atlas.frame) := by
    zprice [f, Atlas.frame_inv_limited.price, Atlas.frame_limited.price]
  rw [mul_sub, mul_one, sub_mul, Matrix.nonsing_inv_mul _ Atlas.frame_det_unit] at h
  rw [tweak, ← diag_one]
  exact diag_near h

private lemma tweak_cost (hd : Screw.Close (2 * hVal) d 1) {p}
    {M : KMat 4 4} (h : Price p M) :
    Price (2 * hVal + p) ((tweak d)ᵀ * M * tweak d - M) := by
  have a := tweak_close d hd
  have b : Price 0 (tweak d) := by zprice [a]
  have c : Price (2 * hVal + p) (((tweak d - 1)ᵀ * M * tweak d) + M * (tweak d - 1)) := by
    exact Price.add (by zprice [a, b, h]) (by zprice [a, h])
  rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, sub_mul, mul_sub,
    mul_one, sub_add_sub_cancel] at c
  exact c

end Screw

/-! ## Meridian gauge -/

open Ell Ell.Mer
variable [Ridge] [Loop] (l : Lane) (θ : KV 2) (g : MetricK)
local notation "belt" => Belt.base

omit [Ridge] [Loop] in
/-- Preferred sample point. -/
def probe : KV 2 := vec2 0 1

def slab (z : KV 2) := pullG g ((belt l).x z)

def offset :=
  (lead l θ probe * (scale l) ^ 2 - slab l g probe 0 0) / 2

def choose := boost l (offset l θ g)

/-- Constant in this measured asymptote need not depend holomorphically
on parameters. Instead we can read it off the metric itself (`offset`).
-/
def Measured (r : ℝ) : Prop :=
  ∃ q : K, Price (2 * hVal) q ∧
    ∀ z ∈ (belt l).box,
      Price (2 * hVal) (slab l g z - (1 + slope * (belt l).x z 0) • iso) ∧
      Price (2 * hVal + r) (slab l g z 0 0 + 2 * q - lead l θ z * (scale l) ^ 2)

variable {l θ g} {r : ℝ}

lemma Measured.pull [Screw.Theory] (h : Measured l θ g r) (hr : r ≤ DVal)
    (d : Screw K) (hd : Screw.Close (2 * hVal) d 1) :
    Measured l θ (d.pull g) r := by
  obtain ⟨q, hq, h⟩ := h
  let M := (tweak d)ᵀ * iso * tweak d - iso
  have m : Price (2 * hVal) M := by simpa using tweak_cost d hd iso_price
  refine ⟨q - M 0 0 / 2, by zprice [hq, m], ?_⟩
  intro z hz
  obtain ⟨ha, hb⟩ := h z hz
  have k := tweak_cost d hd (coarse l hz ha)
  have f : Price (2 * hVal + DVal)
      (slab l (d.pull g) z - slab l g z - M) := by
    rw [mul_sub, sub_mul, sub_sub_sub_comm] at k
    rw [slab, screw_eq]
    exact k
  constructor
  · rw [← sub_add_sub_cancel _ (slab l g z)]
    zprice [f, m, ha]
  · have e := (price_matrix_iff.mp f 0 0).mono (add_le_add le_rfl hr)
    rw [Matrix.sub_apply, Matrix.sub_apply] at e
    convert e.add hb using 1
    karith

lemma Measured.close {z} (h : Measured l θ g r) (hz : z ∈ (belt l).box) :
    Price sVal ((belt l).met g z - keta 4) := by
  obtain ⟨_, _, e⟩ := h
  have p := coarse l hz (e z hz).1
  rw [met_eq, ← sub_add_sub_cancel _ tickMetric]
  refine Price.add ?_ Frame.close
  rw [tickMetric, ← sub_mul, ← mul_sub]
  unfold slab at p
  zprice [p, transfer_price]

lemma Measured.affine (h : Measured l θ g r) :
    ∃ c : KMat 4 4, ∀ z ∈ (belt l).box,
      Price (2 * hVal)
        ((belt l).met g z - c - ((belt l).len * slope * z 0) • keta 4) := by
  let a := Belt.base l
  refine ⟨(1 + slope * a.origin 0) • tickMetric, ?_⟩
  intro z hz
  obtain ⟨_, _, e⟩ := h
  let b := a.len * slope * z 0
  have f : Price DVal b := by
    change Price DVal (DZ * _ * slope * z 0)
    zprice [hz.choose_spec.2.price]
  rw [met_eq]
  change Price _ (_ - b • keta 4)
  rw [← sub_add_sub_cancel _ (b • tickMetric), ← smul_sub, sub_sub, ← add_smul]
  refine Price.add ?_ (by zprice [f, Frame.close])
  have hb : 1 + slope * a.origin 0 + b = 1 + slope * (a.x z) 0 := by
    change _ = 1 + slope * (_ + a.len * z 0)
    unfold b
    karith
  rw [hb, tickMetric, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub]
  change Price _ (_ * (slab l g z - (1 + slope * (belt l).x z 0) • iso) * _)
  zprice [(e z hz).1, transfer_price]

variable [Loop.Layout]

lemma probe_box (l : Lane) : probe ∈ (belt l).box := by
  let p : Fin 2 → ℝ := ![0, 1]
  have hp : ‖p‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) ?_
    · intro i; fin_cases i <;> norm_num [p]
    · simpa [p] using norm_le_pi_norm p (1 : Fin 2)
  refine ⟨p, ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hp]; norm_num
  · rw [hp]; norm_num
  · exact Loop.Layout.xmin_bounds.2.trans (by norm_num [p])
  · exact (by norm_num [p] : p 0 < 0.9).trans Loop.Layout.xmax_bounds.1
  · apply Shadows.pi
    intro i; fin_cases i
    · exact Shadows.zero
    · exact Shadows.one

lemma Measured.ore (h : Measured l θ g r) (hr : r ≤ εVal) (hr0 : 0 ≤ r) :
    Ore l g (choose l θ g) θ r := by
  obtain ⟨c, hc⟩ := h.affine
  obtain ⟨q, hq, m⟩ := id h
  have e : Price (2 * hVal + r) (2 * Frame.offset l θ g - 2 * q) := by
    rw [Frame.offset]
    convert (m _ (probe_box l)).2.neg using 1
    karith
  have p : Price (2 * hVal) (Frame.offset l θ g) := by zprice [e, hq, hr0]
  refine ⟨boost_sized l p, ?_, fun {z} hz => (h.close hz).mono (by price [hr]),
    c, fun z hz => (hc z hz).mono (by price [hr])⟩
  intro z hz
  obtain ⟨ha, hb⟩ := m z hz
  have u := measure (v := lead l θ z) (scale_exact l) p (coarse l hz ha) hr (by
    convert e.add hb using 1; karith)
  rw [← boost_transfer, Matrix.transpose_mul] at u
  rw [Boost.pp, met_eq]
  simp only [mul_assoc] at u ⊢
  exact u

end

open Ultra ZoomCalc Glide Stage Ell Ell.Mer
open scoped Matrix

variable [Request] [Design] [Block] [Ridge] [Loop]
local notation "belt" => Belt.base

/-! ## Newton potential in physical coordinates -/

def mark (l : Lane) (θ : KV 2) := if l = .main then θ else 0

def bar (M : Center → Hand → K) (x : KV 2) : K :=
  ∑ j, (-K.log ((x - loc j) ⬝ᵥ (x - loc j))) * M j 0

def shift (M : Center → Hand → K) : K :=
  ∑ j, 2 * K.log DZ * M j 0

omit [Loop] in
private lemma ld {x : KV 2} {a b : Hy ℝ}
    (hx : Reads (x 0 / DZ) a) (hy : Reads (x 1 / DZ) b)
    (j : Center) (hj : x - loc j ≠ 0) :
    Reads ((K.log ((x - loc j) ⬝ᵥ (x - loc j)) - 2 * K.log DZ) / 2)
      (Real.log (√((a - Ridge.offset j) ^ 2 + b ^ 2))) := by
  let q := x - loc j
  let t := q ⬝ᵥ q
  have ht : t ≠ 0 := mt dotProduct_self_eq_zero.mp hj
  have hu : Reads (q 0 / DZ) (a - Ridge.offset j) := by
    change Reads ((x 0 - DZ * _) / DZ) _
    rw [sub_div, mul_div_cancel_left₀ _ (mon_pos _).ne']
    exact hx.sub (.real _)
  have hv : Reads (q 1 / DZ) b := by
    change Reads ((x 1 - 0) / DZ) b
    rw [sub_zero]; exact hy
  have h : Reads (t / DZ ^ 2) ((a - Ridge.offset j) ^ 2 + b ^ 2) := by
    rw [show t = (q 0) ^ 2 + (q 1) ^ 2 by simp only [t, dotProduct, Fin.sum_univ_two, sq]]
    rw [add_div, ← div_pow, ← div_pow]
    exact (hu.pow 2).add (hv.pow 2)
  have hn := pow_ne_zero 2 (mon_pos DVal).ne'
  have l := h.log (div_ne_zero ht hn)
  rw [K.log_div ht hn, K.log_pow, Nat.cast_ofNat] at l
  exact (l.div (.ofNat 2) (by norm_num)).congr (.of_forall (Real.log_sqrt (by positivity)).symm)

private lemma rd [Ridge.Valid] [TransferTheory]
    (l : Lane) {θ z : KV 2} (hθ : Shadows θ 0)
    (hd : ∀ j, (belt l).x z - loc j ≠ 0)
    {a b : Hy (Fin 2 → ℝ)} (ha : Reads θ a) (hb : Reads z b) :
    let x := (belt l).x z
    let M := goal (mark l θ)
    Reads (-K.real (tilt 0) * (x 0 / DZ) - (bar M x + shift M) / 2)
      (Loop.ambient (if l = .main then a else 0) (Loop.loc l b)) := by
  intro x M
  have hm : Reads M (Ridge.power (if l = .main then a else 0)) := by
    have cd := Ridge.Valid.regular.contDiffAt (n := (↑(⊤:ℕ∞)))
    by_cases hl : l = .main
    · simpa only [M, goal, mark, ite_eq_left hl] using
        (hθ.reads_shadowZ (B := Center → Hand → K) cd ha)
    · simpa only [M, goal, mark, ite_eq_right hl] using
        (Shadows.zero.reads_shadowZ (A:=KV 2) (B := Center → Hand → K) cd .zero)
  have hx : Reads (x 0 / DZ) (Loop.loc l b 0) := by
    change Reads ((DZ * _ + DZ * _ * z 0) / _) _
    rw [mul_assoc, ← mul_add, mul_div_cancel_left₀ _ (mon_pos _).ne']
    exact (Reads.real _).add ((Reads.real _).mul (hb.apply 0))
  have hy : Reads (x 1 / DZ) (Loop.loc l b 1) := by
    change Reads ((0 + DZ * _ * z 1) / _) _
    rw [zero_add, mul_assoc, mul_div_cancel_left₀ _ (mon_pos _).ne']
    exact (Reads.real _).mul (hb.apply 1)
  rw [bar, shift, ← Finset.sum_add_distrib, sub_eq_add_neg, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine ((Reads.real _).neg.mul hx).add (Reads.sum fun j _ => ?_)
  convert (hm.apply j 0).mul (ld hx hy j (hd j)) using 1
  karith

omit [Ridge] [Loop] in
private lemma sizes_eq : hZ ^ 2 / DZ = sZ := by
  apply (div_eq_iff (mon_pos _).ne').mpr
  rw [sq, ← mon_add, ← mon_add]
  congr 1
  unfold DVal sVal
  karith

lemma model_eq [Ridge.Valid] [Loop.Layout] [TransferTheory]
    (l : Lane) {θ z : KV 2} (hθ : Shadows θ 0)
    (hd : ∀ j, (belt l).x z - loc j ≠ 0) :
    let x := (belt l).x z
    let M := goal (mark l θ)
    lead l θ z * (scale l) ^ 2 =
      2 * sZ * K.real (tilt 0) * x 0 + hZ ^ 2 * (bar M x + shift M) := by
  intro x M
  have g : K.real (Loop.G l) ^ 2 ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero _).mpr (Loop.Layout.G_pos _).ne')
  have h := Reads.rep (θ, z)
  have u : shadowZ (KV 2 × KV 2) K (Function.uncurry (Loop.potential l)) (θ, z) =
      (-K.real (tilt 0) * (x 0 / DZ) - (bar M x + shift M) / 2) / K.real (Loop.G l) ^ 2 :=
    ((rd l hθ hd h.fst h.snd).div ((Reads.real _).pow 2) g).ofZ_eq
  rw [lead, u, scale, mul_pow, mul_comm (hZ ^ 2), mul_assoc, ← mul_assoc (_ / _),
    div_mul_cancel₀ _ g, ← sizes_eq]
  karith

/-! ## Reading the reference metric -/

section
omit [Ridge] [Loop]
open Atlas
variable [Geometry] {x : KV 2}

lemma ref_uu (hx : Price DVal x) :
    Price (2 * DVal) (Soft.ref x 0 0 - 2 * sZ * K.real (tilt 0) * x 0) := by
  simp only [Soft.ref, Atlas.metric, atX, bot2_stack2]
  exact Geometry.fiber_tilt hx 0

lemma ref_iso (hx : Price DVal x) :
    Price (2 * hVal) (Soft.ref x - (1 + slope * x 0) • iso) := by
  have s : slope = K.real (2 * √3 / 9) := by
    apply congrArg _
    refine (div_eq_iff (by positivity)).mpr ?_
    karith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let a := 1 + slope * x 0
  have h (i) : Price (2 * hVal) (fiber x i i - a * 0) := by
    have e : Price (2 * hVal) (2 * sZ * K.real (tilt i) * x 0) := by zprice [hx]
    zprice [e, Geometry.fiber_tilt hx i]
  have m : Price (2 * hVal) (fiber x 0 1 - a * 1) := by
    rw [mul_one, show a = _ from congrArg (fun t => 1 + t * x 0) s]
    exact Geometry.fiber_pair hx
  have n : Price (2 * hVal) (fiber x 1 0 - a * 1) := by
    nth_rw 1 [← fiber_symmetric]
    exact m
  have c : Price (2 * hVal) (Atlas.factor x - a * 1) := by
    rw [mul_one, show a = _ from congrArg (fun t => 1 + t * x 0) s]
    exact Geometry.factor_affine hx
  have z : Price (2 * hVal) (0 - a * 0) := by zprice []
  simp only [Soft.ref, Atlas.metric, atX, bot2_stack2]
  rw [price_matrix_iff]
  exact four (four (h 0) m z z) (four n (h 1) z z) (four z z c z) (four z z z c)

end

/-! ## Measurement -/

variable {M : Center → Hand → K} {r : ℝ}

omit [Loop] [Ridge] in
lemma shift_price (hm : Price r M) : Price r (shift M) := by
  apply Price.sum
  intro j _
  zprice [hm, Price.log DZ]

omit [Loop] in
lemma bar_price (hm : Price r M) (x : KV 2) : Price r (bar M x) := by
  apply Price.sum
  intro j _
  zprice [hm, Price.log ((x - loc j) ⬝ᵥ (x - loc j))]

omit [Loop] in
lemma bar_price_sub {N} (hm : Price r (M - N)) (x : KV 2) :
    Price r (bar M x - bar N x) := by
  have h := bar_price hm x
  simp only [bar, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h
  exact h

lemma x_price {l z} (hz : z ∈ (belt l).box) : Price DVal ((belt l).x z) := by
  have o : Price DVal (belt l).origin := by
    rw [price_pi_iff]
    intro i; fin_cases i
    · change Price _ (DZ * _)
      zprice []
    · exact Price.zero
  change Price DVal ((belt l).origin + (DZ * _) • z)
  zprice [o, hz.choose_spec.2.price]

variable [Atlas.Geometry] [Ridge.Valid] [Loop.Layout] [TransferTheory]

lemma measured {θ : KV 2} {l : Lane} {g : KFieldM}
    (hθ : Shadows θ 0) (hr : r ≤ εVal)
    (hd : ∀ z ∈ (belt l).box, ∀ j, (belt l).x z - loc j ≠ 0)
    (hm : Price r (M - goal (mark l θ)))
    (C : K) (hc : Price 0 C)
    (hlog : ∀ z ∈ (belt l).box,
      let x := (belt l).x z
      Price (2 * hVal) (pullG g x - Soft.ref x) ∧
      Price εVal ((hZ ^ 2)⁻¹ * (pullG g x 0 0 - Soft.ref x 0 0) - C - bar M x)) :
    Measured l θ g r := by
  let N := goal (mark l θ)
  have hn : Price 0 N := by
    have h : Shadows (mark l θ) 0 := by unfold mark; split; exact hθ; exact .zero
    exact (goal_sh h).price
  refine ⟨hZ ^ 2 * (shift N - C) / 2, by zprice [shift_price hn, hc], ?_⟩
  intro z hz
  let x := (belt l).x z
  obtain ⟨hs, hl⟩ := hlog z hz
  constructor
  · unfold slab
    rw [← sub_add_sub_cancel _ (Soft.ref x)]
    exact hs.add (ref_iso (x_price hz))
  · rw [model_eq l hθ (hd z hz)]
    let w := (hZ ^ 2)⁻¹ * (pullG g x 0 0 - Soft.ref x 0 0)
    have err : Price r (w - C - bar N x) := by
      rw [← sub_add_sub_cancel _ (bar M x)]
      exact (hl.mono hr).add (bar_price_sub hm _)
    have e : Price (2 * hVal + r) (hZ ^ 2 * (w - C - bar N x)) := by zprice [err]
    have f := ref_uu (x_price hz)
    convert e.add (f.mono (by price [hr])) using 1
    rw [mul_sub (hZ ^ 2) (w - C), mul_sub (hZ ^ 2) w]
    unfold w
    rw [← mul_assoc _ ((hZ ^ 2)⁻¹), mul_inv_cancel₀ (pow_ne_zero _ (mon_pos _).ne')]
    unfold x N slab
    karith

omit [Atlas.Geometry] in
lemma fiber_hol {g : KV 2 → KFieldM}
    (hs : Hol (fun θ => slab .main (g θ) probe 0 0) knobs)
    (hd : ∀ j, (belt .main).x probe - loc j ≠ 0) :
    Hol (fun θ => (choose .main θ (g θ)).fiber (belt .main)) knobs := by
  have sub : knobs ⊆ disc 0 0 := disc_anti (by price [])
  have hg : Hol goal knobs := goal_hol.mono sub
  let x := (belt .main).x probe
  have hb : Hol (fun θ => bar (goal θ) x) knobs :=
    Hol.sum fun j _ => (Hol.const _).mul ((hg.apply j).apply 0)
  have hu : Hol (fun θ => shift (goal θ)) knobs :=
    Hol.sum fun j _ => (Hol.const _).mul ((hg.apply j).apply 0)
  have hl : Hol (fun θ => lead .main θ probe * scale .main ^ 2) knobs :=
    ((Hol.const (2 * sZ * K.real (tilt 0) * x 0)).add
      ((Hol.const (hZ ^ 2)).mul (hb.add hu))).congr (fun θ hθ => by
        have h : Shadows θ 0 := Shadows.zero.on_disc (sub hθ)
        change _ = lead .main θ probe * scale .main ^ 2
        rw [model_eq _ h hd, mark, ite_eq_left rfl])
  have ho : Hol (fun θ => Frame.offset .main θ (g θ)) knobs := by
    simp only [Frame.offset, div_eq_mul_inv]
    exact (hl.sub hs).mul (Hol.const _)
  unfold choose boost Boost.fiber
  change Hol (B := Fin 2 → Fin 2 → K) _ _
  apply hol_pi_iff.mpr
  intro i; apply hol_pi_iff.mpr
  intro j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      vec2_zero, vec2_one, div_eq_mul_inv]
  · exact ((((Hol.const _).mul ((Hol.const _).sub ho)).mul (.const _)).mul
      (.const _)).mul (.const _)
  · exact Hol.const _
  · exact ((Hol.const _).mul (((Hol.const _).mul
      ((Hol.const _).sub ((Hol.const _).mul ho))).mul (.const _))).mul (.const _)
  · exact Hol.const _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Frame
