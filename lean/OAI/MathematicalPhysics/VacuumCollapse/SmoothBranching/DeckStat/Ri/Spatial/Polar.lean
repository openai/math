module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasTransfer
import Mathlib.LinearAlgebra.Trace

/-!
# Raw symbols on the disks

The exact principal matrix change of variables from propagation chart
to disk, including:

* match of polarization covariances and production of the longitudinal
  time-gauge contribution for the disk profiles;
* exact brightness transformation and addition over the echo rows.

For the polarization calculation we use the null residue R and DeWitt
form D (`EAlg`). In any Lorentz coframe take U the matrix of TT
polarizations extended to spacetime — this is a redundant, smoothly
available frame, not two individual polarization vectors. U is trace-free
and Lorenz; its D Gram matrix equals the TT projection times half the
volume factor. Gauge-correct U to B by adding symmetrized null-covector
terms (`polished`); the needed longitudinal amplitude for the disk
profile is just this correction in internal variables (`bend`).
These terms at a null covector don't affect the Gram matrix. Now RD is
idempotent, with trace two. And RD U = B. So R is exactly B B-transpose
(with the normalization by half volume): compare idempotents with same
image inclusion and same trace. Thus by the amplitude formula in Wave,
amplitude Gram equals B B-transpose divided by affine and volume factors.
Build B using *the disk coframe* transported to ambient coordinates,
and the *disk-positive* choice of null covector (potentially a sign
change); this makes the profile formula immediate.

Thus when we pull the polarization jets onto the disk (`display`),
we get exactly disk profiles. Here we omit the order-one weight
on the metric value slot and include an orientation sign σ on the
time derivative of the profile (`spread`). Indeed the
frequency is still positive in ambient coordinates, so on the disk
it is σ times the one in the profile.

Then we can write down transient prices (`broadside`) of disk waves,
parametrized just by their contribution to the spectral density.
We verify that these match the covariance transport (`captions`).
Key identities:

* `tangent`, `Meet.shift`: given a disk frequency p (on disk-positive
  branch), take the associated ambient frequency k by `Gas.cross`;
  there is a corresponding chart spatial frequency ξ; to get the
  frequency on the graph in the chart we then apply F (the slope shift).
  Apply Dᵀ (D the spatial chart change Jacobian) and we get σ p;
  this follows by differentiating the graph equation for the disk
  and pairing with the covector.
* Thus the frequency Jacobians (see `area`) are related by `cocycle`.
  For the crossing Jacobian we know `Gas.Transfer.weight`, relating the
  volume and affine weights in the two systems.
* Thus `post` and `Meet.charged`: paying for the two Jacobians
  (of Dᵀ and of F), multiplying the squared lamp and spectral factors,
  and dividing by volume and affine (from polarization decomposition),
  is the same as charging according to our price formula for this
  contribution (`stripe`).

Prices now sum transparently (`sum_stripes`); we still need to show
sharp bounds on total prices and put back the weights and both branches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
namespace Polar

open _root_.Matrix EAlg Render Render.Gravity Bichar
open Stat Stat.D Stat.D.Wave
open CEFE CEFE.Wave
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "X" => V 3
local notation "J" => Fin 3 × Fin 3

lemma idempotent_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (h : A * A = A) (ht : A.trace = 0) : A = 0 := by
  classical
  have e : IsIdempotentElem A.toLin' := (toLin'_mul A A).symm.trans (congrArg _ h)
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero e (A.trace_toLin'_eq.trans ht)

lemma factors {I K : Type*} [Fintype I] [Fintype K]
    {D R : Matrix I I ℝ} {B : Matrix I K ℝ} {P : Matrix K K ℝ} {t : ℝ}
    (ds : D.IsSymm) (rs : R.IsSymm) (fix : R * D * R = R) (trace : (R * D).trace = 2)
    (hit : R * D * B = B) (gram : Bᵀ * D * B = t • P)
    (bp : B * P = B) (pt : P.trace = 2) (ne : t ≠ 0) :
    R = t⁻¹ • (B * Bᵀ) := by
  let Y := t⁻¹ • (B * Bᵀ)
  have left : R * D * Y = Y := by
    rw [show Y = t⁻¹ • (B * Bᵀ) from rfl, Matrix.mul_smul, ← Matrix.mul_assoc, hit]
  have ys : Yᵀ = Y := by
    rw [show Y = t⁻¹ • (B * Bᵀ) from rfl, transpose_smul, transpose_mul, transpose_transpose]
  have right : Y * D * R = Y := by
    have e := congrArg transpose left
    rwa [transpose_mul, ys, transpose_mul, ds.eq, rs.eq, ← Matrix.mul_assoc] at e
  have id : Y * D * Y = Y := by
    have yb : Y * D * B = B := by
      unfold Y
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc B, Matrix.mul_assoc B,
        gram, Matrix.mul_smul, bp, inv_smul_smul₀ ne]
    rw [show Y = t⁻¹ • (B * Bᵀ) from rfl, Matrix.mul_smul, ← Matrix.mul_assoc, yb]

  have residue : (R-Y) * D * (R-Y) = R-Y := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, id, left, right,
      fix, sub_self, sub_zero]
  have zero : (R-Y) * D = 0 := by
    apply idempotent_zero
    · rw [← Matrix.mul_assoc, residue]
    · rw [Matrix.sub_mul, trace_sub, trace]
      unfold Y
      rw [Matrix.smul_mul, trace_smul, Matrix.mul_assoc, trace_mul_comm,
        gram, trace_smul, inv_smul_smul₀ ne, pt, sub_self]
  rw [zero, Matrix.zero_mul] at residue
  exact sub_eq_zero.mp residue.symm

section Transverse

open Plane

lemma ext_eta_mul (v : Pol) : eta 4 * extend v = extend v := by
  ext i j
  change (eta 4 *ᵥ (extend v).col j) i = (extend v).col j i
  rw [eta_mulVec_apply]
  split
  · subst i; simp [extend_zero]
  · rfl

lemma ext_mul_eta (v : Pol) : extend v * eta 4 = extend v := by
  ext i j
  change (extend v i ᵥ* eta 4) j = extend v i j
  rw [← mulVec_transpose, (isSymm_eta _).eq, eta_mulVec_apply]
  split
  · subst j; simp [extend_zero]
  · rfl

lemma ext_eta (v : Pol) : pull (extend v) (eta 4) = extend v := by
  rw [pull, (isSymm_eta _).eq, ext_eta_mul, ext_mul_eta]

variable {g : G} {n : X} {v w : Pol} {e : M}

lemma ext_sym (h : IsTT n v) : (extend v).IsSymm := by
  ext i j
  rw [transpose_apply]
  cases i using Fin.cases
  · simp [extend_zero]
  cases j using Fin.cases
  · simp [extend_zero]
  rw [extend_spatial, extend_spatial, h.symm]

lemma ext_null (h : IsTT n v) : extend v *ᵥ join 1 n = 0 := by
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  cases i using Fin.cases
  · simp [extend_zero]
  rename_i i
  have t := congrFun h.transverse i
  rw [contract3, sum3_eq, Finset.sum_apply] at t
  have q (j : Fin 3) : join 1 n j.succ = n j := by fin_cases j <;> rfl
  simpa [extend_zero, extend_spatial, q, h.symm i, mul_comm (n _)] using t

lemma ext_tr (h : IsTT n v) : (extend v).trace = 0 := by
  rw [trace, Fin.sum_univ_succ]
  simpa [extend_zero, extend_spatial, tracePol, sum3_eq] using h.trace

lemma ext_dot (h : IsTT n w) (v) : (extend v * extend w).trace = dotPol v w := by
  rw [trace, Fin.sum_univ_succ, dotPol_eq, Fintype.sum_prod_type]
  simp only [diag_apply, mul_apply]
  simp_rw [show ∀ i, (∑ j, extend v i j * extend w j i) =
      ∑ j : Fin 3, extend v i j.succ * extend w j.succ i by
    intro i; rw [Fin.sum_univ_succ]; simp [extend_zero]]
  simp [extend_zero, extend_spatial]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [h.symm]

def bare (e : M) (v : Pol) : G := ten (pull (extend v) e)

lemma mat_bare (h : IsTT n v) (e) :
    mat (bare e v) = pull (extend v) e :=
  mat_ten_of_isSymm ((ext_sym h).pull _)

variable (det : (mat g).det ≠ 0) (frame : pull (eta 4) e = mat g)
include det frame

lemma frame_eq : e * (mat g)⁻¹ * eᵀ = eta 4 := by
  rw [← frame, push_inv_pull, inv_eta]
  exact (pull_det_ne_iff.mp (frame.symm ▸ det)).2

lemma tr_bare (h : IsTT n v) : tr g (bare e v) = 0 := by
  rw [tr_trace, mat_bare h, pull, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, frame_eq det frame, ext_eta_mul, ext_tr h]

lemma lorenz_bare (h : IsTT n v) {ζ : V 4} {t : ℝ}
    (eζ : ζ = eᵀ *ᵥ (t • join 1 n)) :
    lorenz g ζ *ᵥ bare e v = 0 := by
  rw [lorenz_formula det, tr_bare det frame h, zero_div, zero_smul, sub_zero,
    mat_bare h, pull_mulVec, eζ, mulVec_mulVec _ e, mulVec_mulVec _ (e * _),
    frame_eq det frame, mulVec_mulVec _ (extend v), ext_mul_eta,
    mulVec_smul, ext_null h, smul_zero, mulVec_zero]

omit det frame in
lemma dual_dot (A : M) (u : G) : dualTen A ⬝ᵥ u = (A * mat u).trace := by
  rw [dualTen_dot, trace]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) ((isSymm_mat u).apply i j).symm

lemma dewitt_bare (hv : IsTT n v) (hw : IsTT n w) :
    bare e v ⬝ᵥ (dewitt g *ᵥ bare e w) = dvol g / 2 * dotPol v w := by
  rw [dot_mv, (dewitt_sym det).eq, dewitt_dot det, tr_bare det frame hv,
    zero_mul, zero_div, mul_zero, sub_zero, raise_mulVec, smul_dotProduct, smul_eq_mul,
    dual_dot, mat_bare hv, mat_bare hw, pull, pull]
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  let k := e * (mat g)⁻¹ * eᵀ
  have i : (k * extend v * k * extend w).trace = dotPol v w := by
    rw [show k = eta 4 from frame_eq det frame, ext_eta_mul, ext_mul_eta, ext_dot hw]
  rw [← i, mul_div_right_comm]
  simp only [k, Matrix.mul_assoc]

end Transverse

section Projections

def sheet (n : X) : Matrix J J ℝ :=
  of fun i j => tt n (polUnit j) i.1 i.2

def base (e : M) (n : X) : Matrix (Fin 10) J ℝ :=
  of fun i j => bare e (tt n (polUnit j)) i

variable {n : X} [LiftAPI] (un : dot n n = 1)
include un

lemma sheet_eq (i j : J) :
    sheet n i j = dotPol (tt n (polUnit i)) (tt n (polUnit j)) := by
  rw [LiftAPI.dotPol_tt, LiftAPI.tt_idem un, dotPol_unit]; rfl

lemma sheet_trace : (sheet n).trace = 2 :=
  (Finset.sum_congr rfl fun i _ => sheet_eq un i i).trans (LiftAPI.trace_tt un)

omit un [LiftAPI] in
lemma extend_linear : IsLinearMap ℝ Plane.extend := by
  constructor
  · intro x y
    ext i j
    cases i using Fin.cases
    · simp [Plane.extend_zero]
    cases j using Fin.cases
    · simp [Plane.extend_zero]
    simp [Plane.extend_spatial]
  · intro r x
    ext i j
    cases i using Fin.cases
    · simp [Plane.extend_zero]
    cases j using Fin.cases
    · simp [Plane.extend_zero]
    simp [Plane.extend_spatial]

omit un [LiftAPI] in
lemma bare_lin (e : M) : IsLinearMap ℝ (bare e) := by
  unfold bare
  constructor
  · intro x y; rw [extend_linear.map_add, add_pull, map_add]
  · intro r x; rw [extend_linear.map_smul, smul_pull, map_smul]

lemma base_sheet (e : M) : base e n * sheet n = base e n := by
  let B := ((bare_lin e).mk' _).comp ((LiftAPI.linear_tt n).mk' _)
  ext i j
  rw [mul_apply]
  have q : ∑ k, sheet n k j • polUnit k = tt n (polUnit j) := by
    funext a b
    simp [Finset.sum_apply, polUnit, sheet]
  have r := congrArg B q
  rw [map_sum] at r
  simp only [map_smul] at r
  change ∑ k, sheet n k j • B (polUnit k) =
    bare e (tt n (tt n (polUnit j))) at r
  rw [LiftAPI.tt_idem un] at r
  have t := congrFun r i
  rw [Finset.sum_apply] at t
  exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans t

end Projections

def polished (b : Render.Block) (ζ : V 4) (e : M) (n : X) :=
  TT.proj ζ (gaugeSymbol b ζ) * base e n

lemma polish_dot {g : G} {ζ : V 4} (c) (u v : G) (h : lorenz g ζ *ᵥ v = 0) :
    (TT.proj ζ c *ᵥ u) ⬝ᵥ (dewitt g *ᵥ v) = u ⬝ᵥ (dewitt g *ᵥ v) := by
  rw [TT.proj, TT.gaugeFix, sub_mulVec, sub_dotProduct, one_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, mv_dot (symGauge ζ), mulVec_mulVec v,
    transpose_symGauge_dewitt, smul_mulVec, ← mulVec_mulVec,
    h, mulVec_zero, smul_zero, dotProduct_zero, sub_zero]

lemma polished_factor [LiftAPI] [PolarBase] {g : G} {ζ : V 4} {e : M} {t : ℝ}
    {b : Render.Block} {n : X}
    (h : Wave.Root g b ζ) (frame : pull (eta 4) e = mat g)
    (eζ : ζ = eᵀ *ᵥ (t • join 1 n)) (un : dot n n = 1) :
    res g b ζ = (dvol g / 2)⁻¹ • (polished b ζ e n * (polished b ζ e n)ᵀ) := by
  let U := base e n
  let D := dewitt g
  let R := res g b ζ
  let B := polished b ζ e n
  have tt (i : J) := LiftAPI.isTT_tt un (polUnit i)
  have lo (i) : lorenz g ζ *ᵥ U.col i = 0 :=
    lorenz_bare h.regular frame (tt i) eζ
  have de : Dᵀ = D := (dewitt_sym h.regular).eq
  have re : Rᵀ = R := h.transpose_res ζ
  have fix : R * D * R = R := h.res_project
  have rd : R * D * U = B := by
    refine ext_of_mulVec_single fun i => ?_
    simp only [B, polished, ← mulVec_mulVec, R, res_eq]
    simp only [mulVec_single_one]
    exact TT.residue_dewitt h.regular h.null _ _ (lo i)
  have id : R * D * B = B := by
    rw [← rd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fix]
  change R = _ • (B * Bᵀ)
  refine factors de re fix ?_ id ?_ ?_ (sheet_trace un)
    (div_pos (dvol_pos h.regular) two_pos).ne'
  · rw [show R = _ from res_eq g b ζ]
    exact TT.residue_trace h.regular (PolarBase.transverse h.pos h.ne) h.null _
  · have i : Bᵀ * D * R = Bᵀ := by
      rw [Matrix.mul_assoc, ← re, ← de, ← transpose_mul, ← transpose_mul, id]
    have y : Bᵀ * D * B = Bᵀ * D * U := by
      calc
        _ = Bᵀ * D * (R * D * U) := by rw [rd]
        _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i]
    rw [y, Matrix.mul_assoc]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, sheet_eq un]
    change (TT.proj ζ (gaugeSymbol b ζ) *ᵥ U.col i) ⬝ᵥ (D *ᵥ U.col j) = _
    exact (polish_dot _ _ _ (lo j)).trans (dewitt_bare h.regular frame (tt i) (tt j))
  · rw [← rd, Matrix.mul_assoc, show U * _ = U from base_sheet un e]

section Gauge

variable (b : Render.Block) (e : M) (ζ : V 4)

def adjust (v : Pol) : V 4 :=
  let c := gaugeSymbol b ζ;
  -((c * symGauge ζ)⁻¹ *ᵥ c *ᵥ bare e v)

public def bend : Rf.F.LongValue :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eta 4 *ᵥ e⁻¹ᵀ *ᵥ adjust b e ζ v
    map_add' := by
      intro v w
      simp only [adjust, (bare_lin _).map_add, mulVec_add, neg_add]
    map_smul' := by
      intro r v
      simp only [adjust, (bare_lin _).map_smul, mulVec_smul, RingHom.id_apply, ← smul_neg]
  }

lemma bend_apply (v) : bend b e ζ v = eta 4 *ᵥ e⁻¹ᵀ *ᵥ adjust b e ζ v := rfl

public theorem bend_scale {r : ℝ} (hr : r ≠ 0) :
    bend b e (r • ζ) = r⁻¹ • bend b e ζ := by
  have i (v) : adjust b e (r • ζ) v = r⁻¹ • adjust b e ζ v := by
    have c : gaugeSymbol b (r • ζ) = r • gaugeSymbol b ζ := by
      simp only [gaugeSymbol, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    simp only [adjust, c, symGauge_smul, Matrix.smul_mul, Matrix.mul_smul, mat_inv_real_smul,
      smul_mulVec, smul_neg]
    rw [mulVec_smul, inv_smul_smul₀ hr]
  exact ContinuousLinearMap.ext fun v => by simp only [bend_apply, i, mulVec_smul,
    _root_.smul_apply]

public theorem bend_flip (v : Pol) :
    bend b (eta 4 * e) (-ζ) v = -(eta 4 *ᵥ bend b e ζ v) := by
  have i : adjust b (eta 4 * e) ζ v = adjust b e ζ v := by
    simp only [adjust, bare, pull_mul, ext_eta]
  rw [← neg_one_smul ℝ ζ, bend_scale _ _ _ (neg_ne_zero.mpr one_ne_zero),
    inv_neg_one, _root_.smul_apply, neg_one_smul, bend_apply, bend_apply, i,
    Matrix.mul_inv_rev, inv_eta, transpose_mul, (isSymm_eta _).eq, ← mulVec_mulVec]

variable {b e ζ}

public theorem bend_cd [PolarBase] (pb : b.Pos) (de : e.det ≠ 0) (ne : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => bend z.1 z.2.1 z.2.2) (b, e, ζ) := by
  refine Plane.cd_clm fun v => ?_
  simp only [bend_apply, adjust]
  have c : ContDiffAt ℝ ∞ (fun z => gaugeSymbol z.1 z.2.2) (b,e,ζ) :=
    (PolarBase.cd_gauge.of_le le_top).comp_contDiffAt _
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have h : ContDiffAt ℝ ∞ (fun z => bare z.2.1 v) (b,e,ζ) :=
    ten.contDiff.comp_contDiffAt _ (contDiffAt_const.pull contDiffAt_snd.fst)
  exact contDiffAt_const.matrix_mulVec
    ((contDiffAt_snd.fst.matrix_inv de).matrix_transpose.matrix_mulVec
      (((c.matrix_mul (symGauge_cd contDiffAt_snd.snd)).matrix_inv
        (PolarBase.transverse pb ne)).matrix_mulVec (c.matrix_mulVec h)).neg)

end Gauge

section Profile

lemma freq_eq (m : M) (t) (n) : freq m t n = mᵀ *ᵥ (t • join 1 n) := by
  funext i
  rw [freq, pull₁, CEFE.push, sum4_eq]; rfl

lemma mat_gauge (ζ y : V 4) :
    mat (symGauge ζ *ᵥ y) = vecMulVec ζ y + vecMulVec y ζ := by
  ext i j
  rw [mat_apply, symGauge_ix, mul_comm (ζ j) (y i)]; rfl

variable [LiftAPI] [Plane.API] {H A e : M} {p : X} {ζ : V 4}
variable (sl : Sliced H) (hp : p ≠ 0)
  (co : e * A = sliceCoframe H) (pullζ : Aᵀ *ᵥ ζ = wav H p)

local notation "n" => Plane.normal (sliceMetric H) p
include sl hp co pullζ

lemma column (b : Render.Block) (j : J) :
    pull (mat ((polished b ζ e n).col j)) A =
      Plane.mode H p (polUnit j) (bend b e ζ (tt n (polUnit j))) := by
  let v := tt n (polUnit j)
  let y := adjust b e ζ v
  have h : IsTT n v := LiftAPI.isTT_tt (Plane.normal_unit sl.sliceMetric_posDef hp) _
  have c : (polished b ζ e n).col j = bare e v + symGauge ζ *ᵥ y := by
    change TT.proj ζ (gaugeSymbol b ζ) *ᵥ bare e v = _
    simp only [TT.proj, TT.gaugeFix, sub_mulVec, one_mulVec, ← mulVec_mulVec,
      ← sub_eq_add_neg, y, adjust, mulVec_neg]
  have det := sl.det_sliceCoframe_pos.ne'
  rw [← co, det_mul, mul_ne_zero_iff] at det
  have f : (sliceCoframe H)ᵀ *ᵥ eta 4 *ᵥ bend b e ζ v = Aᵀ *ᵥ y := by
    rw [bend_apply, mulVec_mulVec _ (eta 4), eta_mul_eta, one_mulVec, mulVec_mulVec,
      ← transpose_mul, ← co, ← Matrix.mul_assoc, inv_mul_mat det.1, one_mul]
  rw [c, map_add, mat_bare h, mat_gauge, add_pull, add_pull, ← pull_mul,
    co, pull_vecMulVec, pull_vecMulVec, pullζ, Plane.mode_eq sl hp]
  dsimp only
  rw [← f]
  rfl

lemma amp_factor [PolarBase] {g : G} {k : X} {σ R : ℝ} {b : Render.Block}
    (pair : GoodPair g b) (hk : k ≠ 0) (hs : σ ≠ 0) (hR : 0 < R)
    (metric : pull (mat g) A = H) (ambient : ζ = σ • wav (mat g) k) :
    let U := amplitude g b (R • k)
    let B := polished b ζ e n
    U * Uᵀ = (R * dvol g * -aff (mat g) k)⁻¹ • (B * Bᵀ) := by
  have det := sl.det_sliceCoframe_pos.ne'
  rw [← co, det_mul, mul_ne_zero_iff] at det
  have f : pull (eta 4) e = mat g := by
    rw [← pull_pull_inv (pull (eta 4) e) det.2, ← pull_mul _ e, co,
      sl.sliceCoframe_pull, ← metric, pull_pull_inv _ det.2]
  have t : ζ = eᵀ *ᵥ (Plane.size (sliceMetric H) p • join 1 n) := by
    apply mv_inj (show Aᵀ.det ≠ 0 from by rw [det_transpose]; exact det.2)
    rw [pullζ, Plane.wav_eq_freq sl p, freq_eq, mulVec_mulVec, ← transpose_mul, co]
  have r : Wave.Root g b ζ := by
    rw [ambient]
    refine ⟨pair, smul_ne_zero hs (pair.root hk).ne, ?_⟩
    rw [quadChar_smul, (pair.root hk).null, mul_zero]
  have rζ : res g b (wav (mat g) k) = res g b ζ := by rw [ambient, res_smul g b hs]
  dsimp only
  rw [amplitude_smul pair.sliced hk hR, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, inv_pow, Real.sq_sqrt hR.le,
    pair.amp_sq hk, rζ, polished_factor r f t (Plane.normal_unit sl.sliceMetric_posDef hp),
    smul_smul, smul_smul, ← mul_inv, ← mul_inv]
  congr 2
  ring

end Profile

section Response

open Complex (I)

/-- Forget the zeroth slot weight; multiply the time derivative by σ. -/
@[expose] public def spread (H : M) (p : X) (σ : ℝ) (l : Rf.F.LongValue) :
    Matrix RawIx J ℂ :=
  let W (j : J) := Plane.mode H p (polUnit j) (l (Plane.TT (sliceMetric H) p (polUnit j)))
  of fun
    | .inl (true,u,v), j => W j u v
    | .inl (false,u,v), j => I * (σ * wav H p 0 : ℝ) * W j u v
    | .inr _, _ => 0

def answer (A : M) (t : ℝ) : G →ₗ[ℝ] RawIx → ℂ where
  toFun v :=
    let w := frame A (mat v)
    fun
    | .inl (true,i,j) => w i j
    | .inl (false,i,j) => I * t * w i j
    | .inr _ => 0
  map_add' v w := by
    funext j
    rw [Pi.add_apply, map_add, map_add]
    rcases j with (⟨(_|_),i,j⟩|j)
    · exact ((congrArg (_ * ·) (Complex.ofReal_add _ _)).trans (mul_add ..))
    · exact Complex.ofReal_add _ _
    · exact (add_zero _).symm
  map_smul' r v := by
    funext j
    rw [RingHom.id_apply, Pi.smul_apply, map_smul, map_smul, Complex.real_smul]
    rcases j with (⟨(_|_),i,j⟩|j)
    · exact ((congrArg (_ * ·) (Complex.ofReal_mul _ _)).trans (mul_left_comm ..))
    · exact Complex.ofReal_mul _ _
    · exact (mul_zero _).symm

lemma grab_plane (A : M) (s : ℝ) (ξ : V 4) (v : G) :
    grab A s *ᵥ (fun j : JetIx => I^j.1.order * Jets.plane ξ v j) =
      answer A (s * ξ 0) v := by
  let w : Jets ℂ := fun j => I^j.1.order * Jets.plane ξ v j
  have a (j) : w.part .val j = v j := by
    change I^0 * ((Jets.plane ξ v).part .val j : ℂ) = _
    rw [pow_zero, one_mul, Jets.part_plane, DiffSlot.monom, one_smul]
  have b (j) : w.part (.grad 0) j = I * ((ξ 0 • v) j : ℂ) := by
    change I^1 * ((Jets.plane ξ v).part (.grad 0) j : ℂ) = _
    rw [pow_one, Jets.part_plane]; rfl
  let x : Jets ℝ := fun j => (w j).re
  let y : Jets ℝ := fun j => (w j).im
  have ax : x.part .val = v := funext fun j =>
    (congrArg _ (a j)).trans (Complex.ofReal_re _)
  have ay : y.part .val = 0 := funext fun j =>
    (congrArg _ (a j)).trans (Complex.ofReal_im _)
  have bx : x.part (.grad 0) = 0 := by
    funext j
    change (w.part _ j).re = 0
    rw [b, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  have bY : y.part (.grad 0) = ξ 0 • v := by
    funext j
    change (w.part _ j).im = _
    rw [b, Complex.I_mul_im, Complex.ofReal_re]
  have split : w = injectVec ℂ x + I • injectVec ℂ y := by
    funext j
    change w j = (w j).re + I * (w j).im
    rw [mul_comm, Complex.re_add_im]
  change grab A s *ᵥ w = _
  rw [split, mulVec_add, mulVec_smul, grab_real, grab_real, collect_apply, collect_apply,
    ax, ay, bx, bY, map_smul, map_smul, smul_smul]
  simp only [map_zero, smul_zero]
  funext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases j with (⟨(_|_),i,j⟩|j)
  · simp only [rawSlots_left, Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply,
      Complex.ofReal_zero, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [Complex.ofReal_mul, ← mul_assoc]
    rfl
  · simp only [rawSlots_left, ↓reduceIte, Matrix.zero_apply, Complex.ofReal_zero, mul_zero,
      add_zero]
    rfl
  · rw [rawSlots_right, rawSlots_right, mul_zero, add_zero]
    rfl

lemma sameGram {I K L Z : Type*} [Fintype I] [Fintype K] [Fintype L]
    (U : Matrix I K ℝ) (B : Matrix I L ℝ) (r : ℝ)
    (T : (I → ℝ) →ₗ[ℝ] Z → ℂ)
    (V : Matrix Z K ℂ) (W : Matrix Z L ℂ)
    (h : U * Uᵀ = r • (B * Bᵀ)) (v : ∀ j, V.col j = T (U.col j))
    (w : ∀ j, W.col j = T (B.col j)) :
    V * Vᴴ = r • (W * Wᴴ) := by
  classical
  let F : Matrix Z I ℂ := of fun i k => T (Pi.single k 1) i
  have apply (x : I → ℝ) : F *ᵥ (fun k => x k) = T x := by
    rw [← EAlg.reassemble T T.map_add T.map_smul x]
    funext i
    rw [Finset.sum_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, Complex.real_smul, mul_comm]
    rfl
  let f := Complex.ofRealHom
  have v' : V = F * U.map f :=
    Matrix.ext fun i j => congrFun ((v j).trans (apply _).symm) i
  have w' : W = F * B.map f :=
    Matrix.ext fun i j => congrFun ((w j).trans (apply _).symm) i
  have u' : (U.map f)ᴴ = Uᵀ.map f := Matrix.ext fun _ _ => Complex.conj_ofReal _
  have b' : (B.map f)ᴴ = Bᵀ.map f := Matrix.ext fun _ _ => Complex.conj_ofReal _
  have sm (x : ℝ) : f (r • x) = r • f x := Complex.ofReal_mul ..
  rw [v', w', conjTranspose_mul, conjTranspose_mul, u', b',
    ← Matrix.mul_assoc, Matrix.mul_assoc F, ← Matrix.map_mul, h,
    Matrix.map_smul _ _ sm, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

public theorem display [LiftAPI] [Plane.API] [PolarBase] {g : G} {H A e : M}
    {b : Render.Block} {p k : X} {ζ ξ : V 4} {σ s R : ℝ}
    (sl : Sliced H) (hp : p ≠ 0) (co : e * A = sliceCoframe H)
    (pullζ : Aᵀ *ᵥ ζ = wav H p)
    (pair : GoodPair g b) (hk : k ≠ 0) (hs : σ ≠ 0) (hR : 0 < R)
    (metric : pull (mat g) A = H) (ambient : ζ = σ • wav (mat g) k)
    (rate : s * ξ 0 = σ * wav H p 0) :
    let U := amplitude g b (R • k)
    let V : Matrix JetIx SymIx ℂ :=
      oscillate (of fun i j => Jets.plane ξ (U.col j) i)
    let W := spread H p σ (bend b e ζ)
    grab A s * (V * Vᴴ) * (grab A s)ᴴ =
      (R * dvol g * -aff (mat g) k)⁻¹ • (W * Wᴴ) := by
  intro U V W
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul]
  apply sameGram _ _ _ (answer A (σ * wav H p 0)) _ _
    (amp_factor sl hp co pullζ pair hk hs hR metric ambient)
  · intro j
    rw [← rate]
    exact grab_plane A s ξ (U.col j)
  · intro j
    have c := (column sl hp co pullζ b j).symm
    funext i
    rcases i with (⟨(_|_),i,k⟩|i)
    · exact congrArg (fun z => I * (σ * wav H p 0 : ℝ) * (z i k : ℂ)) c
    · exact congrArg (fun z => (z i k : ℂ)) c
    · rfl

end Response

end Polar

open _root_.Matrix EAlg Render Bichar Render.Gas Polar _root_.Filter
open Stat Stat.D Stat.D.Mass
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "M" => Mat 4 4
local notation "X" => V 3

@[expose] public section

def toll (H : M) (p : X) : ℝ :=
  (2*Real.pi)^3 / (√(-H.det) * -aff H p)

def leanBy (b : Render.Block) (A H : M) (p : X) :=
  bend b (sliceCoframe H * A⁻¹) (A⁻¹ᵀ *ᵥ wav H p)

def patch (H : M) (σ : ℝ) (p : X) (l : Rf.F.LongValue) (ink : ℝ) :=
  let W := spread H p σ l
  (toll H p * ink) • (W * Wᴴ)

def wall (d : Core) (P : Plan) (ℓ : ℝ) (i : Side) (x : X) :=
  P.cutMetric ℓ i (Cyl.met d.g) (tx 0 x)

def stripe (c : Chart) (d : Core) (j : ℤ) (u : V 4) (k : X) :=
  localGlint c (spectrum c d.g d.launch) j (c.coords j u) k

def broadside (d : Core) (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ) (s : V 4 → X → ℝ) :
    Sym RawIx :=
  fun z =>
    let x := ctrPoint z.1
    let u := site P ℓ i x
    let H := wall d P ℓ i x
    let A := pane P ℓ i x
    let p := i.sign • n⁻¹ • z.2
    patch H i.sign p (leanBy (d.block u) A H p)
      (seat x ^ 2 * phaseDensity s u (cross H A i.sign p))

end

section Jacobian

def stepM (A : Mat 3 3) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap A.mulVecLin

lemma step_jac (A : Mat 3 3) (v : X) : jacmat (stepM A) v = A :=
  ext_mulVec fun w => by rw [jacmat_mulVec, ContinuousLinearMap.fderiv]; rfl

lemma cocycle (D : Mat 3 3) {F C : X → X} {p : X} {B σ : ℝ}
    (hb : 0 < B) (hs : σ * σ = 1)
    (df : DifferentiableAt ℝ F (B • C p)) (dc : DifferentiableAt ℝ C p)
    (eqn : ∀ p, Dᵀ *ᵥ F (B • C p) = σ • p) :
    |D.det| * (|(jacmat F (B • C p)).det| * (B^3 * |(jacmat C p).det|)) = 1 := by
  let b := stepM (B • (1 : Mat 3 3))
  have sm (r : ℝ) (v : X) : stepM (r • (1 : Mat 3 3)) v = r • v := by
    change (_ • (1 : Mat 3 3)) *ᵥ v = _
    rw [smul_mulVec, one_mulVec]
  have db : DifferentiableAt ℝ b (C p) := b.differentiableAt
  have df' : DifferentiableAt ℝ F ((b ∘ C) p) := by
    simpa only [b, Function.comp_apply, sm] using df
  have eq : (stepM Dᵀ) ∘ (F ∘ (b ∘ C)) = stepM (σ • 1) := by
    funext p
    simp only [b, Function.comp_apply, sm]
    exact eqn p
  have eq' := congrArg (fun f => |(jacmat f p).det|) eq
  rw [jacmat_comp (stepM Dᵀ).differentiableAt (df'.comp _ (db.comp _ dc)),
    jacmat_comp df' (db.comp _ dc), jacmat_comp db dc] at eq'
  have ab : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs, sq, hs, Real.sqrt_one]
  simpa only [b, step_jac, Function.comp_apply, sm, det_mul, det_transpose,
    det_smul, det_one, mul_one, abs_mul, abs_pow, Fintype.card_fin,
    ab, abs_of_pos hb, one_pow] using eq'

lemma area {G A H : M} {σ B : ℝ} {F : X → X} {D : Mat 3 3} {p : X}
    (tr : Gas.Transfer G A σ H 1) (hb : 0 < B) (hp : p ≠ 0)
    (df : DifferentiableAt ℝ F (B • cross H A σ p))
    (eqn : ∀ p, Dᵀ *ᵥ F (B • cross H A σ p) = σ • p) :
    |D.det| * (|(jacmat F (B • cross H A σ p)).det| *
      (B^3 * (√(-G.det) * -aff G (cross H A σ p)))) =
      √(-H.det) * -aff H p := by
  have e : (fderiv ℝ (cross H A σ) p).det = (jacmat (cross H A σ) p).det := by
    rw [← matCL_jacmat]
    exact LinearMap.det_toLin' _
  have w := tr.weight hp
  rw [one_mul, e] at w
  have t := cocycle D hb tr.sign df
    (contDiffAt_cross tr.chart hp A σ).differentiableAt_one eqn
  rw [mul_neg, mul_neg, mul_neg, mul_neg, ← w]
  simp only [← mul_assoc] at t ⊢
  rw [t, one_mul, mul_neg]

end Jacobian

lemma frame_det {H : M} (h : Sliced H) : -H.det = (sliceCoframe H).det^2 := by
  have det : (eta 4).det = -1 := by
    rw [eta, det_diagonal, Fin.prod_univ_succ]; simp
  conv_lhs => rw [← h.sliceCoframe_pull]
  rw [pull, det_mul, det_mul, det_transpose, det, mul_neg_one, neg_mul, neg_neg, sq]

public lemma vol_pos {H : M} (h : Sliced H) : 0 < -H.det :=
  (frame_det h).symm ▸ pow_pos h.det_sliceCoframe_pos _

public lemma price_eq {H : M} (h : Sliced H) (p : X) (a : ℝ) :
    Rf.F.price (sliceCoframe H) p a = toll H p * a := by
  rw [Rf.F.price, Rf.F.metric, h.sliceCoframe_pull, toll,
    frame_det h, Real.sqrt_sq h.det_sliceCoframe_pos.le, mul_div_right_comm]

section Shift

lemma compose_path {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} {x : V} {f : ℝ → V} {v : V}
    (h : DifferentiableAt ℝ g x) (k : HasDerivAt f v 0) (e : f 0 = x) :
    HasDerivAt (g ∘ f) (fderiv ℝ g x v) 0 := by
  subst x; exact h.hasFDerivAt.comp_hasDerivAt 0 k

lemma tangent {P : Plan} {ℓ : ℝ} {i : Side} {c : Chart} {j : ℤ} {φ : X → X} {h : X → ℝ}
    (hc : c.Works) (hp : (P.pat ℓ).Good) (hf : Fits P ℓ i c j φ h)
    (dφ : Differentiable ℝ φ) {x : X}
    (hx : field P ℓ i c j x ∈ c.zone (1/10)) (v : X) :
    let y := field P ℓ i c j x
    let w := jacmat φ x *ᵥ v
    let α := Temporal.slope h (φ x) ⬝ᵥ w
    pane P ℓ i x *ᵥ tx 0 v =
      c.R j (y 0) • tx α (c.B • (w + (c.tau (y 0) * α) • sp y)) := by
  intro y w α
  let f := fun s : ℝ => x + s • v
  have df : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have f0 : f 0 = x := by simp [f]
  have a := compose_path ((Plan.cd_cut hp i).differentiable (by decide) (tx 0 x))
    ((hasDerivAt_const 0 0).tx df) (by rw [f0])
  have b : HasDerivAt (φ ∘ f) w 0 := by
    unfold w
    rw [jacmat_mulVec]
    exact compose_path (dφ x) df f0
  have e : fderiv ℝ h (φ x) w = α := by
    rw [fderiv_apply_eq_sum_pd]; exact dotProduct_comm w _
  have k := compose_path (hf.1 (φ x)) b (congrArg φ f0)
  rw [e] at k
  have stage : HasDerivAt (Temporal.point c h ∘ (φ ∘ f)) (tx (α / c.D) w) 0 :=
    (k.div_const _).tx b
  have ef : Tendsto f (𝓝 0) (𝓝 x) := f0 ▸ df.continuousAt
  replace stage : HasDerivAt (field P ℓ i c j ∘ f) _ 0 :=
    stage.congr_of_eventuallyEq ((hf.2 x hx).comp_tendsto ef)
  have run := compose_path ((c.contDiff_phys (n := 1) j).differentiable one_ne_zero y)
    stage (congrArg (field P ℓ i c j) f0)
  rw [Chart.fderiv_phys, sp_tx, tx_zero, mul_div_cancel₀ α hc.dPos.ne'] at run
  rw [pane, jacmat_mulVec]
  exact a.unique (run.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (hc.phys_coords j (site P ℓ i (f t))).symm))

lemma shift_algebra (G : M) (k w n v : X) (B R t : ℝ) (hB : B ≠ 0) (hR : 0 < R) :
    let z := (B*R) • k
    let a := ham G (B⁻¹ • z) - t * (v ⬝ᵥ z)
    let r := n ⬝ᵥ w
    (z - a • n) ⬝ᵥ w = wav G k ⬝ᵥ (R • tx r (B • (w + (t*r) • v))) := by
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_tx, sp_wav,
    dotProduct_add, wav_time]
  rw [mul_smul, inv_smul_smul₀ hB, ← neg_neg (ham ..), ← wav_time, wav_smul G k hR.le,
    Pi.smul_apply, wav_time, smul_eq_mul, dotProduct_comm v k]
  ring

lemma shift_diff {c : Chart} {d : Core} {j : ℤ} {y : V 4} {n z : X}
    (hc : c.Works) (hs : Sliced (mat (d.g (c.phys j y)))) (hz : z ≠ 0) :
    DifferentiableAt ℝ (Temporal.shift c d j y n) z := by
  have dh := (cd_ham (n := 1) hs
    (smul_ne_zero (inv_ne_zero hc.bPos.ne') hz)).differentiableAt one_ne_zero
  have ham' : DifferentiableAt ℝ
      (fun p => ham (mat (d.g (c.phys j y))) (c.B⁻¹ • p)) z := by
    exact DifferentiableAt.comp z dh
      ((differentiableAt_const _).prodMk ((differentiableAt_const c.B⁻¹).smul differentiableAt_id))
      (f := fun p => (mat (d.g (c.phys j y)), c.B⁻¹ • p))
      (g := fun u => ham u.1 u.2)
  exact differentiableAt_id.sub ((ham'.sub
    (((differentiableAt_const _).dotProduct differentiableAt_id).const_mul _)).smul_const _)

end Shift

section Rate

-- f = shift Jacobian, D = space Jacobian. Area unifies these with
-- physical null-cone density into the same density on the disk.

lemma invoice (π l s Q : ℝ) {B R r D f H g : ℝ} (hp : π ≠ 0)
    (hr : r ≠ 0) (hH : H ≠ 0) (area : D * (f * ((B*R)^3 * g)) = H) :
    -- r = rho, radius = R r
    D⁻¹ * ((l*s)^2 * (f⁻¹ * (Q * (R*g)⁻¹))) =
      π / H * (s^2 * ((R*r)^2 * (l^2 / π * r / (r/B)^3 * Q))) := by
  subst H
  simp only [mul_ne_zero_iff, pow_ne_zero_iff (by decide : 3 ≠ 0)] at hH
  obtain ⟨_, _, ⟨_, _⟩, _⟩ := hH
  field_simp

lemma stamp (L l s D : ℝ) (hL : L ≠ 0) (A : Lens) (q : Matrix JetIx JetIx ℂ) :
    let m := (L⁻¹*l) • s • A
    L^2 • (D⁻¹ • (m * q * mᴴ)) =
      D⁻¹ • (l*s)^2 • (A * q * Aᴴ) := by
  dsimp only
  rw [smul_smul (L⁻¹*l), mul_assoc, conjTranspose_smul, star_trivial, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul (L⁻¹ * _), ← sq, mul_pow, inv_pow,
    smul_comm (L^2), mul_smul, smul_inv_smul₀ (pow_ne_zero _ hL)]

lemma post {D l s π H f Q g R r B : ℝ} (hp : π ≠ 0)
    (hr : r ≠ 0) (hH : H ≠ 0) (area : D * (f * ((B*R)^3 * g)) = H)
    {P : Lens} {q V : Matrix JetIx JetIx ℂ} {W : Matrix RawIx RawIx ℂ}
    (hi : f • q = Q • V)
    (hv : P * V * Pᴴ = (R*g)⁻¹ • W) :
    D⁻¹ • (l*s)^2 • (P * q * Pᴴ) =
      (π / H * (s^2 * ((R*r)^2 * (l^2 / π * r / (r/B)^3 * Q)))) • W := by
  have nf (e : f = 0) := hH (by rw [← area, e, zero_mul, mul_zero])
  rw [← invoice π l s Q hp hr hH area,
    ← inv_smul_smul₀ nf q, hi, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, hv]
  simp only [mul_smul]

end Rate

section Meet

variable {P : Plan} {ℓ : ℝ} {i : Side} {c : Chart} {d : Core} {j : ℤ}
  {φ : X → X} {h : X → ℝ} {x : X}

structure Meet (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (d : Core) (j : ℤ)
    (φ : X → X) (h : X → ℝ) (x : X) : Prop where
  large : 0 < P.B
  clean : P.Clean 0 ℓ (Cyl.met d.g)
  pos : (d.block (site P ℓ i x)).Pos
  ok : c.Works
  fits : Fits P ℓ i c j φ h
  diff : Differentiable ℝ φ
  zone : field P ℓ i c j x ∈ c.zone (1/10)

local notation "σ" => i.sign
local notation "u" => site P ℓ i x
local notation "A" => pane P ℓ i x
local notation "H" => wall d P ℓ i x
local notation "G" => mat (d.g u)
local notation "k" => cross H A σ
local notation "y" => field P ℓ i c j x
local notation "R" => c.R j (y 0)
local notation "ξ" => (fun p => (c.B * R) • k p)
local notation "F" => Temporal.shift c d j y (Temporal.slope h (φ x))
local notation "D" => jacmat φ x
local notation "L" => leanBy (d.block u) A H

lemma sign_NE (i : Side) : i.sign ≠ 0 := by cases i <;> simp [Side.sign]

namespace Meet

variable (m : Meet P ℓ i c d j φ h x)
include m

lemma tr : Gas.Transfer G A σ H 1 :=
  (m.clean.transfer i x).self_of_nhds

lemma phys : c.phys j y = u := m.ok.phys_coords ..

lemma spot : y = Temporal.point c h (φ x) := (m.fits.2 x m.zone).eq_of_nhds

lemma rad_u : rad u = R * c.rho y := by
  have hh := c.rad_phys j y
  rw [m.phys] at hh
  exact hh

lemma radius : rad u ≠ 0 := (rad_pos_iff.mpr (Plan.cut_ne m.clean.good i x)).ne'

lemma rho_ne : c.rho y ≠ 0 := (mul_ne_zero_iff.mp ((m.rad_u.symm.trans_ne m.radius))).2

lemma wav_time (p : X) : wav G (k p) 0 = wav H p 0 := by
  have e := dot_mv (wav G (k p)) A (tx 1 0)
  rw [m.tr.back_wav_cross, pane_mulVec _ _ _ m.large,
    sp_tx, tx_zero, mul_one, smul_zero, map_zero, zero_add, dot_tx, dot_tx] at e
  simp only [dotProduct_zero, add_zero, mul_one, Pi.smul_apply, smul_eq_mul] at e
  exact mul_right_cancel₀ (sign_NE i) (e.trans (mul_comm ..))

lemma shift (p : X) : Dᵀ *ᵥ F (ξ p) = σ • p := by
  apply EAlg.ext_dot
  intro v
  rw [← dot_mv, Temporal.shift, Chart.root, m.phys,
    shift_algebra _ _ _ _ _ _ _ _ m.ok.bPos.ne' (c.R_pos ..),
    ← tangent m.ok m.clean.good m.fits m.diff m.zone, dot_mv,
    m.tr.back_wav_cross, dot_tx_zero, sp_smul, sp_wav]

variable {p : X} (hp : p ≠ 0)
include hp

lemma input_ne : ξ p ≠ 0 :=
  smul_ne_zero (mul_pos m.ok.bPos (c.R_pos ..)).ne' (m.tr.cross_ne hp)

lemma df : DifferentiableAt ℝ F (ξ p) :=
  shift_diff m.ok (by rw [m.phys]; exact m.tr.ambient) (m.input_ne hp)

variable [CEFE.Wave.LiftAPI] [Plane.API] [Wave.PolarBase]

lemma scene :
    let V := Wave.oscillate (Wave.polarJet c d j d.g y (ξ p))
    let W := spread H p σ (L p)
    pick P ℓ i x * (V * Vᴴ) * (pick P ℓ i x)ᴴ =
      (R * (√(-(G).det) * -aff G (k p)))⁻¹ • (W * Wᴴ) := by
  have metric : pull G A = H := m.tr.eqn.trans (one_smul ..)
  have co : (sliceCoframe H * A⁻¹) * A = sliceCoframe H := by
    rw [Matrix.mul_assoc, inv_mul_mat m.tr.det, mul_one]
  have pullζ : Aᵀ *ᵥ A⁻¹ᵀ *ᵥ wav H p = wav H p := by
    rw [mulVec_mulVec, ← transpose_mul, inv_mul_mat m.tr.det, transpose_one, one_mulVec]
  have ambient : A⁻¹ᵀ *ᵥ wav H p = σ • wav G (k p) := by
    rw [m.tr.wav_cross, smul_smul, m.tr.sign, one_smul]
  have rate : ratio P ℓ i x * ((c.rho y • wav G (R • k p)) 0) = σ * wav H p 0 := by
    rw [ratio, wav_smul G _ (c.R_pos ..).le,
      smul_smul, mul_comm (c.rho y), ← m.rad_u, Pi.smul_apply, smul_eq_mul,
      mul_assoc, inv_mul_cancel_left₀ m.radius, m.wav_time]
  have hPair : Wave.GoodPair (d.g u) (d.block u) := ⟨m.tr.ambient, m.pos⟩
  have vol : dvol (d.g u) = √(-(G).det) := by
    rw [dvol, abs_of_neg (neg_pos.mp (vol_pos m.tr.ambient))]
  dsimp only [Wave.polarJet]
  rw [m.phys, mul_smul, inv_smul_smul₀ m.ok.bPos.ne', ← vol, ← mul_assoc]
  exact display m.tr.chart hp co pullζ hPair (m.tr.cross_ne hp) (sign_NE i) (c.R_pos ..)
    metric ambient rate

lemma charged {q : Temporal.JetSym} (hi : Temporal.Identifies c d j h q) :
    let fee := phaseDensity (stripe c d j) u (k p)
    |(D).det|⁻¹ • (lamp c y * seat x)^2 •
      (pick P ℓ i x * q (φ x, F (ξ p)) * (pick P ℓ i x)ᴴ) =
    patch H σ p (L p) (seat x ^ 2 * fee) := by
  have a := hi (φ x) (ξ p) (m.input_ne hp) (m.spot ▸ m.zone)
  dsimp only at a
  rw [← m.spot] at a
  have v : sp y = φ x := by rw [m.spot, Temporal.point, sp_tx]
  have arg : (rayScale c y)⁻¹ • (rad u • k p) = ξ p := by
    rw [m.rad_u, smul_smul, rayScale, inv_div, div_eq_mul_inv,
      mul_assoc, mul_comm R, inv_mul_cancel_left₀ m.rho_ne]
  dsimp only [patch, phaseDensity, stripe, toll, localGlint]
  rw [show c.coords j u = y from rfl, arg, v, m.rad_u]
  have ne : √(-(H).det) * -aff H p ≠ 0 :=
    (mul_pos (Real.sqrt_pos_of_pos (vol_pos m.tr.chart))
      (neg_pos.mpr (aff_neg m.tr.chart hp))).ne'
  exact post (π := (2*Real.pi)^3) (by positivity) m.rho_ne ne
    (area m.tr (mul_pos m.ok.bPos (c.R_pos ..)) hp (m.df hp) m.shift)
    a (m.scene hp)

end Meet

lemma patch_zero_ink (g s p l) : patch g s p l 0 = 0 := by
  simp only [patch, mul_zero, zero_smul]

public lemma patch_zero (g s l z) : patch g s 0 l z = 0 := by
  simp [patch, toll, aff]

lemma dark_fee (e : lamp c y * seat x = 0) (p : X) :
    patch H σ p (L p) (seat x ^ 2 * phaseDensity (stripe c d j) u (k p)) = 0 := by
  rcases mul_eq_zero.mp e with hl|hs
  · have h0 : lamp c (c.coords j u) = 0 := hl
    simp [phaseDensity, stripe, localGlint, lampWeight, h0, patch_zero_ink]
  · simp [hs, patch_zero_ink]

variable [CEFE.Wave.LiftAPI] [Plane.API] [Wave.PolarBase]
  (large : 0 < P.B) (clean : P.Clean 0 ℓ (Cyl.met d.g))
  (pos : ∀ z, z ≠ 0 → (d.block z).Pos) (ok : c.Works)
include large clean pos ok

lemma center {q : Temporal.JetSym} (fits : Fits P ℓ i c j φ h)
    (diff : Differentiable ℝ φ) (det : IsUnit (D).det)
    (hi : Temporal.Identifies c d j h q) (q0 : ∀ z, q (z,0) = 0)
    (n : ℝ) (z : X) :
    let p := σ • n⁻¹ • z
    (scale j)^2 • pushRaw φ (mark P ℓ i c j) (actual n q) (x, z) =
      patch H σ p (L p) (seat x ^ 2 * phaseDensity (stripe c d j) u (k p)) := by
  intro p
  dsimp only [pushRaw, mark, flare, actual]
  rw [stamp _ _ _ _ (scale_pos _).ne']
  by_cases hy : y ∈ c.zone (1/10)
  swap
  · have e : lamp c y * seat x = 0 := by rw [lamp_off _ ok hy, zero_mul]
    rw [dark_fee e p, e, sq, zero_mul, zero_smul, smul_zero]
  have m : Meet P ℓ i c d j φ h x :=
    ⟨large, clean, pos _ (Plan.cut_ne clean.good i x), ok, fits, diff, hy⟩
  have v : σ • p = n⁻¹ • z := by rw [show p = σ • n⁻¹ • z from rfl, smul_smul, i.sign_sq, one_smul]
  rw [← mulVec_smul, ← v]
  by_cases hp : p = 0
  · rw [hp, patch_zero, smul_zero, mulVec_zero, q0, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero, smul_zero]
  rw [← m.shift p, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ det, transpose_one,
    one_mulVec]
  exact m.charged hp hi

public lemma captions (i : Side) (n : ℝ) (j : ℤ) :
    Caption P ℓ i c d n j (broadside d P ℓ i n (stripe c d j)) where
  dark ha := by
    funext z
    let x := ctrPoint z.1
    have e : lamp c (field P ℓ i c j x) * seat x = 0 := by
      by_cases hs : seat x = 0
      · rw [hs, mul_zero]
      rw [lamp_off _ ok (fun hy => ha ⟨x, seat_rad hs, hy⟩), zero_mul]
    exact dark_fee (d := d) e _
  agrees φ h q fits diff det hi q0 :=
    funext fun z => center large clean pos ok fits diff (det (ctrPoint z.1)) hi q0 _ z.2

end Meet

public lemma sum_stripes (d : Core) (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ) {c : Chart}
    (ok : c.Works)
    (rows : ∀ x, seat x ≠ 0 → c.rowsAt (site P ℓ i x) ⊆ c.window 0) :
    ∑ j ∈ c.window 0, broadside d P ℓ i n (stripe c d j) =
      broadside d P ℓ i n (sun c d) := by
  funext z
  simp only [Finset.sum_apply, broadside, patch, phaseDensity, ← Finset.sum_smul,
    ← Finset.mul_sum]
  by_cases hx : seat (ctrPoint z.1) = 0
  · rw [hx, sq, zero_mul, zero_mul, zero_mul]
  let u := site P ℓ i (ctrPoint z.1)
  have eq (ξ : X) : ∑ j ∈ c.window 0, stripe c d j u ξ = sun c d u ξ := by
    refine (Finset.sum_subset (rows _ hx) ?_).symm
    intro j _ hj
    have hl : lamp c (c.coords j u) = 0 :=
      lamp_off _ ok fun h => hj (ok.mem_rowsAt.mpr (ok.zone_mono (by norm_num) h))
    simp [stripe, localGlint, lampWeight, hl]
  simp only [show site P ℓ i (ctrPoint z.1) = u from rfl, eq]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial
