module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Heart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CovDef

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice

/-!
# Frame estimates: covariant form and wave principal matrix (implementation)

* Frame columns in aligned coordinates: time = (1,V) with V
  the dilator; spatial = d for z, √d for angles. Their duals also
  use V (the spatial slips). `cov`/`con` incorporate the overall
  normalization for the covariant and contravariant form.
* Both are modeled to leading order by retaining only t-z
  and angular blocks of the respective forms in aligned coordinates.
  See explicit identities `cov_error`, `con_error`.
  Crucially the large scalings are compensated: use the discrepancy
  of V from axialV, controlled by the chord analysis.
* `Shell.cov` evaluates the scaled covariant metric;
  `Shell.con` evaluates the scaled contravariant form using ell (wave
  normalization). In `Match.cov_error`, `Match.ell_advance`, we compare
  to leading blocks computed from the regular metric at the axis, not
  just the actual metric at the event.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section

open Cyl Gauge Meter Wave Filter Topology

namespace Frames
open scoped Entries

/-! ## Weighted basis in aligned coordinates -/

/-- Angular index. -/
abbrev Y (i : Fin 2) := i.succ.succ

@[expose] def e (i : Fin 4) : X 4 := Pi.single i 1

@[expose] def rt (d : ℝ) : ℝ := d ^ (0.5 : ℝ)

/-- Spatial frame length scale. -/
@[expose] def width (d : ℝ) : X 3 := X.cons d (fun _ => rt d)

/-- Columns of frame matrix. -/
@[expose] def col (d : ℝ) (V : X 3) : Fin 4 → X 4 :=
  Fin.cons (X.cons 1 V) (fun i => width d i • e i.succ)

@[expose] def frame (d : ℝ) (V : X 3) : Mat 4 := Mat.tp (col d V)

/-- Inverse matrix, dually scaled rows. -/
@[expose] def dual (d : ℝ) (V : X 3) : Mat 4 :=
  Fin.cons (e 0) (fun i => (width d i)⁻¹ • slip V i)

variable {d : ℝ}

theorem rt_pos (hd : 0 < d) : 0 < rt d := Real.rpow_pos_of_pos hd _

theorem rt_sq (hd : 0 < d) : rt d * rt d = d := by
  rw [rt, ← Real.rpow_add hd]
  norm_num

theorem det_frame (hd : 0 < d) (V : X 3) :
    (frame d V).det = d ^ 2 := by
  entries (defs := [frame, col, e, width]) [rt_sq hd]

private theorem dual_frame (hd : 0 < d) (V : X 3) :
    (dual d V).mm (frame d V) = Mat.one 4 := by
  simp only [dual, slip, axis_pi]
  entries (defs := [frame, col, e, width]) [hd.ne', (rt_pos hd).ne']

theorem inv_frame (hd : 0 < d) (V : X 3) : (frame d V).inv = dual d V :=
  Mat.inv_eq_left_inv (dual_frame hd V)

/-- Covariant matrix in scaled frame. -/
@[expose] def cov (d : ℝ) (V : X 3) (m : Mat 4) : Mat 4 :=
  d⁻¹ • m.pull (frame d V)

/-- Contravariant version. -/
@[expose] def con (d : ℝ) (V : X 3) (m : Mat 4) : Mat 4 :=
  d • m.pull (dual d V).tp

theorem det_cov (hd : 0 < d) (V : X 3) (m : Mat 4) :
    (cov d V m).det = m.det := by
  rw [cov, Mat.det_smul, Mat.det_pull, det_frame hd]
  field_simp

theorem inv_cov (hd : 0 < d) (V : X 3) (m : Mat 4) :
    (cov d V m).inv = con d V m.inv := by
  rw [cov, Mat.inv_smul, inv_inv, Mat.inv_pull, inv_frame hd, con]

private theorem recover (hd : 0 < d) (V : X 3) (m : Mat 4) (i j : Fin 4) :
    m i j = d⁻¹ * (con d V m).bil (frame d V i) (frame d V j) := by
  have v (a : Fin 4) : (dual d V).tp.mv (frame d V a) = axis (X 4) a := by
    rw [← inv_frame hd]
    have hf : (frame d V).det ≠ 0 := by rw [det_frame hd]; positivity
    ext b
    simpa only [Mat.mv, Mat.tp, mul_comm, axis_pi, Pi.single_apply,
      show a = b ↔ b = a from eq_comm] using Mat.mm_inv_sum hf a b
  rw [con, Mat.smul_bil, Mat.pull_bil, v, v, Mat.bil_axis_axis, smul_eq_mul,
    inv_mul_cancel_left₀ hd.ne']

theorem cov_zz (hd : 0 < d) (V : X 3) (m : Mat 4) :
    cov d V m 1 1 = d * m 1 1 := by
  entries (defs := [cov, frame, col, e, width]) [hd.ne']

theorem cov_zy (hd : 0 < d) (V : X 3) (m : Mat 4) :
    ∀ i, cov d V m 1 (Y i) = rt d * m 1 (Y i) := by
  entries (defs := [cov, frame, col, e, width]) [hd.ne']

theorem wing_cov (hd : 0 < d) (V : X 3) (m : Mat 4) :
    wing (cov d V m) = wing m := by
  have h : d⁻¹ * (rt d * rt d) = 1 := by rw [rt_sq hd, inv_mul_cancel₀ hd.ne']
  entries (defs := [wing, cov, frame, col, e, width]) [h]

/-! ## The change-of-coordinate factors -/

private theorem inv_cols {J : Mat 4} {s : X 4} {V : X 3} (hd : 0 < d)
    (h : frame d V = fun i j => s j * J i j) :
    J.inv = fun i j => s i * dual d V i j := by
  apply Mat.inv_eq_right_inv
  have eq := Mat.mm_inv (show (frame d V).det ≠ 0 by rw [det_frame hd]; positivity)
  rw [inv_frame hd, h] at eq
  entries [eq]

private theorem scale_pull (A m : Mat 4) (s : X 4) (i j : Fin 4) :
    m.pull (fun i j => s j * A i j) i j = s i * s j * m.pull A i j := by
  entries

variable (b : Rates)

theorem s_pos (hd : 0 < d) : ∀ i, 0 < sVec b d i := by
  exact Fin.cases zero_lt_one (Fin.cases zero_lt_one fun i =>
    by simpa [sVec, tVec] using Real.rpow_pos_of_pos hd (1 / 2 - αs b i))

theorem width_eq (hd : 0 < d) (i : Fin 3) :
    width d i = sVec b d i.succ * d ^ wt b i := by
  induction i using Fin.cases with
  | zero => rw [wt_zero, Real.rpow_one]; exact (one_mul _).symm
  | succ i =>
    simp [width, sVec, tVec, ← Real.rpow_add hd, rt]
    norm_num

/-- Spatial part of chart time derivative. -/
@[expose] def tangent (τ : ℝ) (x : X 4) :=
  b.κ • (wt b * (X.tail (com focus b τ x) - focus))

theorem tangent_eq (hb : b.κ ≠ 0) (τ : ℝ) (x : X 4) :
    tangent b τ x = Source.dilator b (X.tail (com focus b τ x)) := by
  rw [tangent, dilator_eq hb]

variable (τ : ℝ) (x : X 4)

theorem frame_com :
    frame (depth b τ (x 0)) (tangent b τ x) =
      fun i j => sVec b (depth b τ (x 0)) j * jac (com focus b τ) x i j := by
  ext i j
  change col _ _ j i = _ * pd j (com focus b τ) x i
  induction j using Fin.cases with
  | zero => rw [pd_com_time]; simp [col, sVec, tangent]
  | succ j =>
    rw [pd_com_succ]
    simp [col, width_eq b (depth_pos ..), e, Pi.single_apply]

theorem jac_uncom :
    jac (uncom focus b τ) (com focus b τ x) =
      fun i j => sVec b (depth b τ (x 0)) i * dual (depth b τ (x 0)) (tangent b τ x) i j := by
  rw [← jac_inv_com]
  exact inv_cols (depth_pos ..) (frame_com ..)

theorem scaledCov_eq (g : GField) :
    scaledCov b τ g x = cov (depth b τ (x 0)) (tangent b τ x) (g (com focus b τ x)) := by
  rw [cov, frame_com]
  ext i j
  simp only [scaledCov, pullMetric, Pi.smul_apply, scale_pull, smul_eq_mul]
  ring

theorem con_com (m : Mat 4) (i j : Fin 4) :
    let d := depth b τ (x 0)
    let s := sVec b d
    con d (tangent b τ x) m i j =
      d * m.pull (jac (uncom focus b τ) (com focus b τ x)).tp i j / (s i * s j) := by
  intro d s
  have hs k : s k ≠ 0 := (s_pos b (depth_pos ..) k).ne'
  rw [jac_uncom]
  let Q := (dual d (tangent b τ x)).tp
  change d * m.pull Q i j = d * m.pull (fun a b => s b * Q a b) i j / _
  rw [scale_pull]
  field_simp [hs]

/-! ## Covariant and contravariant error formulae -/

private def table (tt tz zz : ℝ) (ty zy : X 2) (yy : Mat 2) : Mat 4 :=
  Fin.cons (X.cons tt (X.cons tz ty))
    (Fin.cons (X.cons tz (X.cons zz zy))
      (fun i => X.cons (ty i) (X.cons (zy i) (yy i))))

private theorem eq_table {m : Mat 4} (hm : m.Symm) {tt tz zz : ℝ} {ty zy : X 2} {yy : Mat 2}
    (a : m 0 0 = tt) (b : m 0 1 = tz) (c : m 1 1 = zz)
    (p : ∀ i, m 0 (Y i) = ty i) (q : ∀ i, m 1 (Y i) = zy i)
    (r : ∀ i j, m (Y i) (Y j) = yy i j) :
    m = table tt tz zz ty zy yy := by
  entries (defs := [table]) [hm, a, b, c, p, q, r]

theorem model_symm {m : Mat 4} (h : m.Symm) : (covModel m).Symm := by
  entries (defs := [covModel]) [h]

private theorem symm_sub {m : Mat 4} (h : m.Symm) (A : Mat 4) (w : ℝ) :
    (w • m.pull A - covModel m).Symm := by
  intro i j
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [h.pull A i j, model_symm h i j]

variable (V : X 3) {m : Mat 4}

private def charge (m : Mat 4) := (m.inv 0 0)⁻¹ / axialE m

/-- Covariant error. In `tt`, nullity leaves quadratic slip plus vertical slip.
In `ty`, the axial dual has no angular component, leaving just a slip term. -/
private def covError (d : ℝ) (V : X 3) (m : Mat 4) : Mat 4 :=
  let r := axialV m - V
  let R := X.cons 0 r
  table
    (d⁻¹ * (m.bil R R - 2 * charge m * r 0))
    (m.bil (X.cons 0 V) (e 1))
    (d * m 1 1)
    (fun i => -(d⁻¹ * rt d * m.bil R (e (Y i))))
    (fun i => rt d * m 1 (Y i)) 0

private theorem cov_error (hd : 0 < d) (hm : Temporal m) :
    cov d V m - covModel m = covError d V m := by
  have h : m.mv (X.cons 1 (axialV m)) = charge m • slip (axialV m) 0 := mv_axialV hm
  have hs := hm.isMetric.symm
  simp only [slip, axis_pi] at h
  apply eq_table (show (cov d V m - covModel m).Symm from symm_sub hs _ _)
  · entries (defs := [cov, frame, col, covModel]) [hs, h]
  · entries (defs := [cov, frame, col, width, e, covModel]) [hd.ne']
  · entries (defs := [covModel]) [cov_zz hd V m]
  · entries (defs := [cov, frame, col, width, e, covModel]) [hs, h]
  · entries (defs := [covModel]) [cov_zy hd V m]
  · entries (defs := [covModel, wing]) [wing_cov hd V m]

/-- Contravariant error. In `zz` and `zy`, `ell_slip` gives crucial
factors of slip (vertical slip for `zz`). -/
private def conError (d : ℝ) (V : X 3) (m : Mat 4) : Mat 4 :=
  let r := axialV m - V
  let p := (wpOf m).ell
  let top := fun i : Fin 3 => p 0 i.succ - V i
  table d (-V 0)
    (d⁻¹ * (top 0 + axialE m) * r 0)
    (fun i => d * (rt d)⁻¹ * top i.succ)
    (fun i => (rt d)⁻¹ * (top i.succ * r 0 + axialE m * r i.succ))
    (fun i j => -(V i.succ * top j.succ + p (Y i) 0 * V j.succ))

theorem con_tt (p : WP) : con d V p.ell 0 0 = d := by
  entries (defs := [con, dual, e]) [show p.ell 0 0 = 1 from rfl]

private theorem con_error (hd : 0 < d) (hm : Temporal m) :
    con d V (wpOf m).ell - covModel (wpOf m).ell = conError d V m := by
  have hs := hm.wpOf_good.ell_symm
  have et : (wpOf m).ell 0 0 = 1 := rfl
  have h := ell_slip hm V
  have normalizer : d * (rt d)⁻¹ * (rt d)⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, rt_sq hd, mul_inv_cancel₀ hd.ne']
  apply eq_table (symm_sub hs _ _)
  all_goals simp only [dual, slip, axis_pi] at h ⊢
  · entries (defs := [e, covModel]) [et]
  · entries (defs := [e, covModel, width]) [et, hd.ne']
  · entries (defs := [covModel, width]) [h 0, hd.ne']
  · entries (defs := [e, covModel, width]) [et]
  · entries (defs := [covModel, width]) [h, hd.ne']
  · entries (defs := [covModel, width]) [et, normalizer]

@[expose] def modelL : Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := covModel
      map_add' := by intros; entries (defs := [covModel])
      map_smul' := by intros; simp only [RingHom.id_apply]; entries (defs := [covModel]) }

theorem model_sub (f g : Mat 4) : covModel (f-g) = covModel f - covModel g :=
  map_sub modelL f g

theorem model_reg (m : Mat 4) : CAt ⊤ covModel m :=
  modelL.contDiff.contDiffAt

theorem model_det (m : Mat 4) :
    (covModel m).det = -m 0 1 * m 1 0 * (wing m).det := by
  entries (defs := [covModel, wing])

theorem wing_model (m : Mat 4) : wing (covModel m) = wing m := by
  entries (defs := [covModel, wing])

end Frames

open Frames

theorem Shell.Axial.det {m : Mat 4} (hm : Shell.Axial m) : (covModel m).det ≠ 0 := by
  rw [model_det, hm.temporal.isMetric.symm 1 0]
  have nt := (tz_neg hm.temporal hm.zero).ne
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr nt) nt) (wing_posDef hm.temporal).det

theorem Meter.Duo.model {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] {M : Meter E ι} {s r : ℋ ℝ} {f : ℋ (Bool → E → Mat 4)}
    (hf : M.Duo s f r) : M.Duo s (fun i z => covModel (f i z)) r :=
  hf.clm modelL

/-! ## Estimates in the weighted basis

Both explicit tables have shell gain in every block (and at least square-root
gain for time-angular). Indeed the slip r is depth-sized, with extra shell
gain in component 0, and V itself has the shell gain. Use `est` and `dominance`
for the resulting `Duo` estimates and rate arithmetic.

Apply the identities and add the retained blocks back in: obtain the
`Check` estimates on both matrices. For `Match`, freeze retained blocks too.
-/

namespace Shell
open scoped Dominance

variable {n : ℕ} (T : Shell n)

abbrev Inputs (n : ℕ) := X n × X 4

@[expose] def dep : ℋ (Inputs n → ℝ) :=
  fun z => depth T.b T.τc (z.2 0)

@[expose] def cov (g : ℋ (Two n)) : ℋ (Bool → Inputs n → Mat 4) :=
  fun i z => Frames.cov (T.dep z) (T.vel z) (T.point g i z)

@[expose] def con (g : ℋ (Two n)) : ℋ (Bool → Inputs n → Mat 4) :=
  fun i z => Frames.con (T.dep z) (T.vel z) (wpOf (T.point g i z)).ell

abbrev fm := T.field.meter

private structure Error (s : ℋ ℝ) (f : ℋ (Bool → Inputs n → Mat 4)) : Prop where
  gain : T.fm.Duo s f T.gain
  ty (j : Fin 2) : T.fm.Duo s (fun i z => f i z 0 (Y j)) (rt T.d)

theorem dep_pos [Cur] (z : Inputs n) : 0 < T.dep z := depth_pos ..

variable {T} {g : ℋ (Two n)} {s : ℋ ℝ}

private theorem Error.congr {f g : ℋ (Bool → Inputs n → Mat 4)} (hf : Error T s f)
    (eq : ∀ i, Ev (g i =ᶠ[𝓝 T.fm.x] f i)) : Error T s g := by
  refine ⟨hf.gain.congr eq, fun j => (hf.ty j).congr ?_⟩
  intro i; evt [eq i] with h
  filter_upwards [h] with z hz
  exact congrArg (fun u => u 0 (Y j)) hz

private theorem error_table (hT : T.Ok)
    {tt tz zz : ℋ (Bool → Inputs n → ℝ)} {ty zy : ℋ (Bool → Inputs n → X 2)}
    {yy : ℋ (Bool → Inputs n → Mat 2)}
    (a : T.fm.Duo s tt T.gain)
    (b : T.fm.Duo s tz T.gain)
    (c : T.fm.Duo s zz T.gain)
    (p : T.fm.Duo s ty (rt T.d))
    (q : T.fm.Duo s zy T.gain)
    (r : T.fm.Duo s yy T.gain) :
    Error T s (fun i z => table (tt i z) (tz i z) (zz i z) (ty i z) (zy i z) (yy i z)) := by
  have v := p.mono (u := T.gain) (by change T.G.Dom _ _; unfold rt; dominance! only [hT.sizes])
  refine ⟨?_, fun j => by simp only [table, Y, Fin.cons_zero, X.cons_succ]; exact p.apply j⟩
  exact (a.finCons (b.finCons v)).finCons
    ((b.finCons (c.finCons q)).finCons (Duo.pi fun j =>
      (v.apply j).finCons ((q.apply j).finCons (r.apply j))))

namespace Ok
variable (hT : T.Ok)
include hT

theorem pow (a : ℝ) :
    T.fm.Duo s (fun _ z => T.dep z ^ a) (T.d ^ a) :=
  Duo.refl (hT.sym_depth a)

theorem pow_inv (a : ℝ) :
    T.fm.Duo s (fun _ z => (T.dep z ^ a)⁻¹) (T.d ^ a)⁻¹ := by
  simpa only [dep, d, Real.rpow_neg (depth_pos ..).le] using hT.pow (s := s) (-a)

theorem dep : T.fm.Duo s (fun _ => T.dep) T.d := by
  simpa using hT.pow (s := s) 1

theorem dep_inv : T.fm.Duo s (fun _ z => (T.dep z)⁻¹) T.d⁻¹ := by
  simpa using hT.pow_inv (s := s) 1

theorem root_power : T.fm.Duo s (fun _ z => rt (T.dep z)) (rt T.d) :=
  hT.pow _

theorem root_inv : T.fm.Duo s (fun _ z => (rt (T.dep z))⁻¹) (rt T.d)⁻¹ :=
  hT.pow_inv _

private theorem vel_coord (i : Fin 3) :
    T.fm.Duo s (fun _ z => T.vel z i) (T.d ^ wt T.b i) := by
  apply Duo.refl
  simpa only [one_mul] using! (Sym.fixed (X.cons T.b.κ T.b.b i)).mul (T.axial_opens.spatial hT i)

theorem vel_gain : T.fm.Duo s (fun _ => T.vel) T.gain := by
  refine Duo.pi fun i => (vel_coord hT i).mono ?_
  change T.G.Dom _ _
  dominance! only [hT.sizes, hT.base_wt i]

private theorem width_est (i : Fin 3) :
    T.fm.Duo s (fun _ z => width (T.dep z) i) (T.d ^ wt T.b i) := by
  induction i using Fin.cases with
  | zero =>
    rw [wt_zero]
    simpa using! hT.dep (s := s)
  | succ i =>
    rw [wt_succ]
    simp only [width, X.cons_succ]
    refine hT.root_power.mono ?_
    change T.G.Dom _ _
    unfold rt
    dominance! only [hT.sizes, (hT.rates.weights i).2]

private theorem frame_row (i : Fin 3) :
    T.fm.Duo s (fun _ z => frame (T.dep z) (T.vel z) i.succ) (T.d ^ wt T.b i) := by
  refine Duo.pi fun j => ?_
  induction j using Fin.cases with
  | zero => simpa [frame, Mat.tp, col] using vel_coord (s := s) hT i
  | succ j =>
    simp only [frame, Mat.tp, col, e, Fin.cons_succ, Pi.smul_apply, Pi.single_apply,
      Fin.succ_inj, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · subst j; exact width_est hT i
    · exact Duo.zero

end Ok

theorem ell_reg {m : Mat 4} (hm : Temporal m) : CAt ⊤ (fun m => (wpOf m).ell) m :=
  (WP.cAt_ell _).chain hm.cAt_wpOf

namespace Check
open scoped Est
variable (hg : T.Check 0 g s) (hT : T.Ok)
include hg

private theorem charge_field :
    T.fm.Duo s (fun i z => charge (T.point g i z)) 1 := by
  apply hg.post
  intro m hm
  unfold charge
  est [Mat.smoothAt_inv hm.isMetric.det, axialE_reg hm]
  · exact hm.inv_zero_neg.ne
  · exact (axialE_pos hm).ne'

theorem ell : T.fm.Duo s (fun i z => (wpOf (T.point g i z)).ell) 1 :=
  hg.post (fun _ => ell_reg)

include hT

private theorem tables :
    Error T s (fun i z => covError (T.dep z) (T.vel z) (T.point g i z)) ∧
    Error T s (fun i z => conError (T.dep z) (T.vel z) (T.point g i z)) := by
  dsimp only [covError, conError]
  have v := hT.vel_gain (s := s)
  have d := hT.dep (s := s)
  have di := hT.dep_inv (s := s)
  have r := hT.root_power (s := s)
  have ri := hT.root_inv (s := s)
  constructor <;> apply error_table hT
  all_goals est_core [hg.point, hg.slip hT, hg.slip_zero hT, hg.charge_field,
    hg.ell, (fun j : Fin 2 => (hg.slip hT).apply j.succ), hg.post (fun _ => axialE_reg)]
  all_goals change T.G.Dom _ _; (try unfold rt); dominance! only [hT.sizes]

private theorem cov_err :
    Error T s (fun i z => T.cov g i z - covModel (T.point g i z)) := by
  apply (hg.tables hT).1.congr
  intro i
  evt [hg.temporal i] with h
  filter_upwards [h] with z hz
  exact cov_error _ (T.dep_pos _) hz

private theorem con_err :
    Error T s (fun i z => T.con g i z - covModel (wpOf (T.point g i z)).ell) := by
  apply (hg.tables hT).2.congr
  intro i
  evt [hg.temporal i] with h
  filter_upwards [h] with z hz
  exact con_error _ (T.dep_pos _) hz

theorem cov : T.fm.Duo s (T.cov g) 1 := by
  simpa using ((hg.cov_err hT).gain.mono hT.gain).add hg.point.model

theorem con : T.fm.Duo s (T.con g) 1 := by
  simpa using ((hg.con_err hT).gain.mono hT.gain).add hg.ell.model

theorem con_error :
    T.fm.Duo s (fun i z => T.con g i z - covModel (wpOf (T.point g i z)).ell) T.gain :=
  (hg.con_err hT).gain

theorem cov_slot {a b : Fin 4} (hz : ∀ m, covModel m a b = 0) :
    T.fm.Duo s (fun i z => T.cov g i z a b) T.gain := by
  simpa only [Pi.sub_apply, hz, sub_zero] using ((hg.cov_err hT).gain.apply a).apply b

theorem cov_ty (j : Fin 2) :
    T.fm.Duo s (fun i z => T.cov g i z 0 (Y j)) (rt T.d) := by
  simpa [covModel, Y] using (hg.cov_err hT).ty j

theorem con_ty (j : Fin 2) :
    T.fm.Duo s (fun i z => T.con g i z 0 (Y j)) (rt T.d) := by
  simpa [covModel, Y] using (hg.con_err hT).ty j

omit hg in
theorem con_tt :
    T.fm.Duo s (fun i z => T.con g i z 0 0) T.d := by
  simp only [Shell.con, Frames.con_tt]; exact hT.dep

/-- Contract back with the frame to read off spatial weights in aligned coordinates. -/
theorem spatial (i j : Fin 3) :
    T.fm.Duo s (fun k z => (wpOf (T.point g k z)).ell i.succ j.succ)
      (T.d ^ (wt T.b i + wt T.b j - 1)) := by
  refine ((hT.dep_inv.mul ((hg.con hT).bil (Ok.frame_row hT i)
    (Ok.frame_row hT j))).mono ?_).congr ?_
  · change T.G.Dom _ _
    dominance! only [hT.sizes]
  · exact fun _ => Ev.all (.of_forall fun z => recover (T.dep_pos z) (T.vel z) _ _ _)

end Check

namespace Match

variable {m : ℋ (Two n)} (hp : T.Match 0 g m s) (hT : T.Ok)
include hp hT

theorem cov_error :
    T.fm.Duo s (fun i z => T.cov g i z - covModel (T.anchor m i z)) T.gain := by
  simpa only [model_sub, sub_add_sub_cancel] using
    ((hp.check hT).cov_err hT).gain.add (hp.advance hT).model

theorem ell_advance :
    T.fm.Duo s (fun i z => (wpOf (T.point g i z)).ell - (wpOf (T.anchor m i z)).ell) T.gain := by
  have hg := hp.check hT
  refine hg.point.smooth_sub (hp.base.anchor hT) (hp.advance hT)
    (fun i => (hg.temp i).poised (fun _ => ell_reg)) ?_
  intro i
  obtain ⟨a, cv, h⟩ := (hp.base.main i).limit
  exact ⟨a, cv, ell_reg h.temporal⟩

end Match

/-! ## Inverting the scaled covariant metric

Inverse symbol bounds follow entrywise from `con` (undo wave normalization).
For the approximation, the leading matrix is itself uniformly invertible.
Thus invert the approximation using the algebraic inverse-difference identity
(as packaged by `Sym.mat_inv_sub`). -/

namespace Check

variable (hg : T.Check 0 g s) (hT : T.Ok)
include hg

private theorem normalizer :
    T.fm.Duo s (fun i z => (T.point g i z).inv 0 0) 1 :=
  ((hg.post (fun _ h => Mat.smoothAt_inv h.isMetric.det)).apply 0).apply 0

private theorem inv_eq (i : Bool) :
    Ev (∀ᶠ z in 𝓝 T.fm.x, (T.cov g i z).inv =
      (T.point g i z).inv 0 0 • T.con g i z) := by
  evt [hg.temporal i] with t
  filter_upwards [t] with z hz
  rw [Shell.cov, inv_cov (T.dep_pos _), Shell.con, hz.ell_wpOf]
  simp only [Frames.con, Mat.smul_pull]
  rw [smul_comm, smul_inv_smul₀ hz.inv_zero_neg.ne]

private theorem inv_entry {r : ℋ ℝ} {a b : Fin 4}
    (h : T.fm.Duo s (fun i z => T.con g i z a b) r) :
    T.fm.Duo s (fun i z => (T.cov g i z).inv a b) r := by
  have v := hg.normalizer.smul h
  simp only [one_mul] at v
  apply v.congr
  intro i; evt [hg.inv_eq i] with e
  filter_upwards [e] with z hz
  exact congrArg (fun m => m a b) hz

include hT

theorem inv : T.fm.Duo s (fun i z => (T.cov g i z).inv) 1 :=
  Duo.pi fun a => Duo.pi fun b => hg.inv_entry (((hg.con hT).apply a).apply b)

theorem inv_tt : T.fm.Duo s (fun i z => (T.cov g i z).inv 0 0) T.d :=
  hg.inv_entry (con_tt hT)

theorem inv_ty (j : Fin 2) :
    T.fm.Duo s (fun i z => (T.cov g i z).inv 0 (Y j)) (rt T.d) :=
  hg.inv_entry (hg.con_ty hT j)

end Check

theorem Match.inv_error {m : ℋ (Two n)} (p : T.Match 0 g m s) (hT : T.Ok) (i : Bool) :
    T.fm.S (fun z => (T.cov g i z).inv - (covModel (T.anchor m i z)).inv) T.gain := by
  have hg := p.check hT
  have a := (p.base.anchor hT).model
  have b : T.fm.S (fun z => (covModel (T.anchor m i z)).inv) 1 := by
    apply Poised.smooth (a.single i)
    obtain ⟨m, cv, h⟩ := (p.base.main i).limit
    exact ⟨_, cv.post (model_reg m).continuousAt, Mat.smoothAt_inv h.det⟩
  have e : Ev ((T.cov g i T.fm.x).det ≠ 0) := by
    evt [hg.temporal i] with h
    rw [Shell.cov, det_cov (T.dep_pos _)]
    exact h.self_of_nhds.isMetric.det
  have d : Ev ((covModel (T.anchor m i T.fm.x)).det ≠ 0) := by
    evt [(p.base.main i).axial] with h
    exact h.det
  simpa only [one_mul, mul_one] using
    ((hg.inv hT).single i).mat_inv_sub b e d ((p.cov_error hT).single i)

/-! ## Reformulations in terms of scaledCov -/

theorem cov_eq (hT : T.Ok) (g : ℋ (Two n)) [Cur] :
    T.cov g = fun i z => T.scm (g i) z.1 z.2 := by
  funext i z
  rw [scm, scaledCov_eq, tangent_eq _ hT.rates.pos.ne']
  rfl

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
