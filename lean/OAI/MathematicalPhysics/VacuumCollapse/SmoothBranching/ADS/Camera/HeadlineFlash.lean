module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera.HeadlineCamera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Comparison
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TwoJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Identifying early regions and detecting the primary signal

Cf. ADb3–4; in particular ADS synthesis, twojet and closing.
Here is the argument for `Camera.API`.

* Two coordinate changes: rigid reversal with slowly varying rotation,
  and extension of a small boundary motion. We give analytic estimates
  including the action on metric fields.
* For a candidate cut, use both maps to identify early regions in common
  coordinates. Thus put a `Comparison.Frame` on each exposure, rendering
  its metric extremely close to a common `profile` in a gauge accurate
  also at the conformal boundary. Exact wall and slice transfers,
  and the estimates, culminating in `attach`.
* Also keep the much longer full reversal region in view. In the same
  gauge we have C⁰ closeness to empty through time `T + δ`; image covers
  launch since we hit it, have open image, and have a compact strip
  accounting for *all* hits (`at_seam`).
* The pump metric supplies that profile. For the lower bound: staying
  clear of the boundary adjustment, we can work in reversal coordinates
  comparing to just a rigidly pulled-back empty metric. Thus we have the
  signal in a cube, an *exact* difference of Weyl components. Apply the
  divergence argument of `TwoJet` and bring both zeroth and first order
  detections back to the profile in the final gauge (`flash`).
* Thus we can actually choose a cut; finish by `Comparison.sync`. `win` gives
  this argument up to power comparisons (using `Lamp` and `Scales`);
  then we give these comparisons to finish.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Years _root_.Set _root_.Filter
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise Topology

sb_fix_matrix

section Radial

variable {k : ℕ}

/-! ## Pullback estimates -/

abbrev pair := @PairAt (V 4) (Mat 4 4) _ _ _ _ Budget.base

/-- Bound positive-order derivatives, but allow values to include
large translations. -/
def Centered (k : ℕ) (f : Hy (V 4 → V 4)) (x : Hy (V 4)) : Prop :=
  ∃ c : Hy (V 4), JetAt Budget.base k 1 (fun z => f z - c) x

local notation "b" => Budget.base
variable {A : Hy ℝ} {x y : Hy (V 4)} {f g : Hy (V 4 → V 4)} {h h' : Hy Rep}

theorem pair_pullback (c : Hy (V 4))
    (hf : PairAt b (k + 1) A (fun z => f z - c) (fun z => g z - c) x y)
    (hh : pair k A h h' (f x) (g y)) :
    pair k A (Coord.pullback f h) (Coord.pullback g h') x y := by
  have hc := PairAt.comp_sub c c hh (hf.of_le (Nat.le_succ k))
  have hj := hf.fderiv.map (matCL 4 4).symm.toContinuousLinearMap
  have eq (F : V 4 → V 4) (d z : V 4) :
      (matCL 4 4).symm.toContinuousLinearMap (fderiv ℝ (fun z => F z - d) z) =
        jacmat F z := by
    rw [fderiv_sub_const, ← matCL_jacmat]
    exact (matCL 4 4).symm_apply_apply _
  simp only [eq] at hj
  have cp : ContDiff ℝ (k + 1) (fun p : Mat 4 4 × Mat 4 4 => pull p.1 p.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  exact (hc.prodMk hj).map_smooth cp

theorem Centered.pair (hf : Centered (k + 1) f x)
    (hh : pair k A h h' (f x) (f x)) :
    pair k A (Coord.pullback f h) (Coord.pullback f h') x x := by
  obtain ⟨c, hc⟩ := hf
  exact pair_pullback c (.refl hc) hh

theorem Centered.of_le (hf : Centered k f x) {j : ℕ} (hj : j ≤ k) :
    Centered j f x :=
  ⟨_, hf.choose_spec.of_le (.of_forall hj)⟩

theorem jet_id (k : ℕ) (x : Hy (V 4)) :
    JetAt b k 1 (fun z => z - x) x := by
  apply JetAt.of_at_origin
  simp only [add_sub_cancel_left]
  exact JetAt.id (.const _)

theorem jet_sp (k : ℕ) (hx : Ev (x ∈ tube)) : JetAt b k 1 sp x := by
  have hv : ‖sp x‖ ≲[b] 1 := .of_le (.of_forall (norm_nonneg _))
    (hx.mono fun hx => (norm_le_rad _).trans (mem_disk.mp hx))
  exact (((jet_id k x).map (spCLM 3)).add (.const hv)).congr
    (.of_forall (Eventually.of_forall fun z => by
      beta_reduce
      rw [map_sub]
      exact (sub_add_cancel (sp z) (sp x)).symm))

theorem jet_bg (k : ℕ) (hx : Ev (x ∈ tube)) : JetAt b k 1 bg x := by
  have h := (PairAt.refl (A := 1) (jet_sp k hx)).map_smooth
    ((contDiff_bg _).comp (contDiff_const (c := 0) |>.tx contDiff_id))
  simpa only [Function.comp_apply, id_eq, bg, sp_tx] using! h.left

def hall (J : Set ℝ) := {x ∈ tube | x 0 ∈ J}

theorem convex_tube : Convex ℝ tube :=
  convex_disk.linear_preimage (spCLM 3).toLinearMap

theorem convex_hall {J : Set ℝ} (h : Convex ℝ J) : Convex ℝ (hall J) :=
  convex_tube.inter (h.linear_preimage (LinearMap.proj (0 : Fin 4) : V 4 →ₗ[ℝ] ℝ))

theorem pair_bg (k : ℕ) (hx : Ev (x ∈ tube)) (hy : Ev (y ∈ tube)) (h : ‖x - y‖ ≲[b] A) :
    pair k A bg bg x y :=
  PairAt.of_segment (fun _ hz => jet_bg _
    ((hx.and (hy.and hz)).mono fun hh => convex_tube.segment_subset hh.1 hh.2.1 hh.2.2)) h

structure Fit (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → V 4)) (x : Hy (V 4)) : Prop where
  centered : Centered (k + 1) f x
  pull_bg : pair k A (Coord.pullback f bg) bg x x

theorem Fit.pull (hf : Fit k A f x) (hh : pair k A h bg (f x) (f x)) :
    pair k A (Coord.pullback f h) bg x x :=
  (hf.centered.pair hh).trans hf.pull_bg

/-! ## Rigid maps -/

def tick (a : Setup) (t s : ℝ) := t - s / a.α

def rig (a : Setup) (t : ℝ) (p : V 4) :=
  tx (tick a t (p 0)) ((a.R (tick a t (p 0)))ᵀ *ᵥ sp p)

def rev (a : Setup) (t : ℝ) (p : V 4) :=
  tx (a.α * (t - p 0)) (a.R (p 0) *ᵥ sp p)

section
variable {R : Mat 3 3} {a : Setup} {p : V 4} {t : ℝ}

def Orth (R : Mat 3 3) := Rᵀ * R = 1

lemma Orth.mul_transpose (h : Orth R) : R * Rᵀ = 1 := mul_eq_one_comm.mp h

lemma Orth.transpose (h : Orth R) : Orth Rᵀ := by
  rw [Orth, Matrix.transpose_transpose, h.mul_transpose]

lemma Orth.dot (h : Orth R) (x y : V 3) : (R *ᵥ x) ⬝ᵥ R *ᵥ y = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

lemma Orth.rad_eq (h : Orth R) (x : V 3) : rad (R *ᵥ x) = rad x := by
  rw [rad, rad, h.dot]

lemma Orth.bound (h : Orth R) : ‖R‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j =>
    (norm_le_pi_norm (R i) j).trans ((norm_le_rad _).trans (le_of_eq (rad_eq_one.mpr ?_)))
  simpa only [Matrix.one_apply_eq] using! congrArg (fun A : Mat 3 3 => A i i) h.mul_transpose

@[simp] theorem rig_time : rig a t p 0 = tick a t (p 0) := tx_zero ..
@[simp] theorem rev_time : rev a t p 0 = a.α * (t - p 0) := tx_zero ..

lemma rad_rig (hr : Orth (a.R (tick a t (p 0)))) :
    rad (sp (rig a t p)) = rad (sp p) := by rw [rig, sp_tx, hr.transpose.rad_eq]

lemma rad_rev (hr : Orth (a.R (p 0))) :
    rad (sp (rev a t p)) = rad (sp p) := by rw [rev, sp_tx, hr.rad_eq]

lemma tick_rev (ha : a.α ≠ 0) : tick a t (rev a t p 0) = p 0 := by
  rw [tick, rev_time, mul_div_cancel_left₀ _ ha, sub_sub_cancel]

lemma rig_rev (ha : a.α ≠ 0) (hr : Orth (a.R (p 0))) : rig a t (rev a t p) = p := by
  rw [rig, tick_rev ha, rev, sp_tx, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec, tx_sp]

lemma rev_rig (ha : a.α ≠ 0) (hr : Orth (a.R (tick a t (p 0)))) :
    rev a t (rig a t p) = p := by
  rw [rev, rig_time, rig, sp_tx, Matrix.mulVec_mulVec, hr.mul_transpose, Matrix.one_mulVec,
    tick, sub_sub_cancel, mul_div_cancel₀ _ ha, tx_sp]

lemma cd_tick (a : Setup) (t : ℝ) : ContDiff ℝ ∞ (fun p : V 4 => tick a t (p 0)) :=
  contDiff_const.sub ((contDiff_apply ℝ ℝ (0 : Fin 4)).div_const _)

lemma cd_rig (hr : ContDiffAt ℝ ∞ a.R (tick a t (p 0))) :
    ContDiffAt ℝ ∞ (rig a t) p :=
  (cd_tick a t).contDiffAt.tx (((hr.comp p
    (cd_tick a t).contDiffAt).matrix_transpose).matrix_mulVec contDiff_sp.contDiffAt)

lemma cd_rev (hr : ContDiffAt ℝ ∞ a.R (p 0)) :
    ContDiffAt ℝ ∞ (rev a t) p :=
  (contDiffAt_const.mul (contDiffAt_const.sub (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt)).tx
    ((hr.comp p (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt).matrix_mulVec contDiff_sp.contDiffAt)

lemma rev_bg (a : Setup) (t : ℝ) :
    Coord.pullback (rev a t) bg = Coord.pullback (rev a 0) bg := by
  funext p
  have ej : jacmat (rev a t) p = jacmat (rev a 0) p := by
    apply (matCL 4 4).injective
    rw [matCL_jacmat, matCL_jacmat]
    have e : rev a t = fun p => rev a 0 p + tx (a.α * t) 0 := by
      ext1 p
      rw [rev, rev, ← tx_add, add_zero]
      congr 1
      ring
    rw [e, fderiv_add_const]
  simp only [Coord.pullback, ej, bg]
  simp only [rev, sp_tx]

def frozen (S : ℝ) (R : Mat 3 3) (p : V 4) :=
  tx (S - p 0) (R *ᵥ sp p)

lemma frozen_bg (S : ℝ) (hr : Orth R) : Coord.pullback (frozen S R) bg = bg := by
  funext p
  have j (v : V 4) :
      jacmat (frozen S R) p *ᵥ v = tx (-v 0) (R *ᵥ sp v) := by
    let L : V 4 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
      { toFun := fun v => tx (-v 0) (R *ᵥ sp v)
        map_add' := fun x y => by
          simp only [Pi.add_apply, neg_add, sp_add, Matrix.mulVec_add, tx_add]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg, sp_smul, Matrix.mulVec_smul, tx_smul,
            RingHom.id_apply] }
    have e : frozen S R = fun x => tx S 0 + L x := by
      ext1 x
      change tx (S - x 0) _ = tx S 0 + tx (-x 0) _
      rw [← tx_add, zero_add]
      rfl
    rw [jacmat_mulVec, e, fderiv_const_add, L.fderiv]
    rfl
  refine bil_ext fun v w => ?_
  simp only [Coord.pullback, bil_pull, j, bil_bg]
  rw [frozen]
  simp only [sph.factor, sp_tx, hr.dot, tx_zero, neg_mul_neg]

end

theorem fit_basic (hx : Ev (x ∈ tube)) (T : Hy (V 4 → ℝ)) (R : Hy (V 4 → Mat 3 3))
    (hT : PairAt b (k + 1) A (fun z => T z - T x) (fun z => x 0 - z 0) x x)
    (ho : Ev (Orth (R x))) (hR : PairAt b (k + 1) A R (fun _ => R x) x x) :
    Fit k A (fun z => tx (T z) (R z *ᵥ sp z)) x := by
  let f : Hy (V 4 → V 4) := fun z => tx (T z) (R z *ᵥ sp z)
  let g : Hy (V 4 → V 4) := frozen (T x + x 0) (R x)
  let c : Hy (V 4) := tx (T x) 0
  have hp : PairAt b (k + 1) A (fun z => f z - c) (fun z => g z - c) x x := by
    simp only [f, g, c, frozen, ← tx_sub, sub_zero, add_sub_assoc, add_sub_cancel]
    have hv := (hR.prodMk (.refl (jet_sp _ hx))).map_smooth
      (contDiff_fst.matrix_mulVec contDiff_snd)
    exact (hT.prodMk hv).map_smooth (contDiff_fst.tx contDiff_snd)
  refine ⟨⟨c, hp.left⟩, ?_⟩
  have hb : pair k A bg bg (f x) (g x) := by
    simp only [f, g, frozen, add_sub_cancel_right]
    refine PairAt.refl (jet_bg k ?_)
    filter_upwards [hx, ho] with i hx ho
    rwa [tx_mem_tube, mem_disk, ho.rad_eq, ← mem_disk]
  exact (pair_pullback c hp hb).congr (.of_forall .rfl)
    (ho.mono fun ho => EventuallyEq.of_eq (frozen_bg _ ho).symm)

/-- Rigid estimates input at reversal time `s`. -/
structure Turning (k : ℕ) (A : Hy ℝ) (a : Hy Setup) (s : Hy ℝ) : Prop where
  tol : A ≲[b] 1
  rate : ‖a.α - 1‖ ≲[b] A
  range : Ev (a.α ∈ Icc (1/2) 2)
  ortho : Ev (Orth (a.R s))
  slow : JetAt b k A (fun z => a.R z - a.R s) s

variable {a : Hy Setup} {s t : Hy ℝ}

theorem jet_t (k : ℕ) (x : Hy (V 4)) : JetAt b k 1 (fun z => z 0 - x 0) x :=
  (jet_id k x).map (.proj 0)

theorem Turning.constPair (h : Turning k A a s) (x : Hy (V 4)) :
    PairAt b k A (fun _ => a.α) (fun _ => 1) x x :=
  .of_right (.const (.const _)) h.tol (.const h.rate)

theorem Turning.rotPair (h : Turning k A a s) :
    PairAt b k A a.R (fun _ => a.R s) s s :=
  .of_right (.const (.of_le (.of_forall (norm_nonneg _)) (h.ortho.mono Orth.bound))) h.tol h.slow

theorem Turning.fitRig (h : Turning (k + 1) A a (tick a t (x 0))) (hx : Ev (x ∈ tube)) :
    Fit k A (rig a t) x := by
  let T : Hy (V 4 → ℝ) := fun z => tick a t (z 0)
  have hT : PairAt b (k + 1) A (fun z => T z - T x) (fun z => x 0 - z 0) x x := by
    have hi := (h.constPair x).map_compact (q := fun z => z⁻¹) isCompact_Icc
      (fun _ hz => contDiffAt_id.inv (ne_of_gt ((by norm_num : (0 : ℝ) < 1/2).trans_le hz.1)))
      h.range (.of_forall (by norm_num [mem_Icc]))
    have hp := (PairAt.refl (jet_t _ x)).neg.mul hi
    simpa only [neg_sub, T, tick, div_eq_mul_inv, inv_one, mul_one, sub_mul,
      sub_sub_sub_cancel_left] using hp
  refine fit_basic hx T (fun z => (a.R (T z))ᵀ) hT (h.ortho.mono Orth.transpose) ?_
  exact (PairAt.comp_sub (f := T) (g := T) (T x) (T x) h.rotPair (.refl hT.left)).map transposeL

theorem Turning.fitRev (h : Turning (k + 1) A a (x 0)) (hx : Ev (x ∈ tube)) :
    Fit k A (rev a t) x := by
  apply fit_basic hx (fun z => a.α * (t - z 0)) (fun z => a.R (z 0)) _ h.ortho
  · exact PairAt.comp_sub (f := fun z : V 4 => z 0) (g := fun z : V 4 => z 0)
      (x 0) (x 0) h.rotPair (.refl (jet_t _ x))
  · simpa only [one_mul, neg_sub, ← mul_sub, sub_sub_sub_cancel_left] using
      (h.constPair x).mul (PairAt.refl (jet_t _ x)).neg

/-! ## Extension of boundary motions -/

def axis (v : V 3) := (rad v)⁻¹ • v

def shore (p : V 4) := tx (p 0) (axis (sp p))

def χ (v : V 3) := Real.smoothTransition (3 * rad v - 2)

def bend (v : V 3) (d : V 4) := v + χ v • sp d

def drift (v : V 3) (d : V 4) :=
  tx (χ v * d 0) (rad v • axis (bend v d) - v)

def extend (d : V 4 → V 4) (p : V 4) :=
  p + drift (sp p) (d (shore p))

/-- Good germ for maps. -/
@[expose] public def Nice (F : V 4 → V 4) (p : V 4) : Prop :=
  ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ F x ∧ rad (sp (F x)) = rad (sp x)

section
variable {F G d : V 4 → V 4} {p : V 4} {v : V 3}

lemma Nice.cd (h : Nice F p) : ContDiffAt ℝ ∞ F p := h.self_of_nhds.1

lemma Nice.maps (h : Nice F p) (hp : p ∈ tube) : F p ∈ tube := by
  rwa [mem_tube, mem_disk, h.self_of_nhds.2, ← mem_disk]

lemma Nice.comp (hg : Nice G (F p)) (hf : Nice F p) : Nice (G ∘ F) p := by
  filter_upwards [hf, hf.cd.continuousAt.eventually hg] with x hx hx'
  exact ⟨hx'.1.comp x hx.1, hx'.2.trans hx.2⟩

lemma rad_axis (hv : 0 < rad v) : rad (axis v) = 1 := by
  rw [axis, rad_smul, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']

lemma axis_mul (v : V 3) : rad v • axis v = v := by
  rcases (rad_nonneg v).eq_or_lt with e|e
  · rw [← e, zero_smul, rad_eq_zero.mp e.symm]
  · exact smul_inv_smul₀ e.ne' _

lemma axis_unit (hv : rad v = 1) : axis v = v := by simp [axis, hv]

lemma drift_zero (v : V 3) : drift v 0 = 0 := by
  simp [drift, bend, axis_mul]

lemma extend_core (d : V 4 → V 4) (hp : rad (sp p) < 2/3) : extend d =ᶠ[𝓝 p] id := by
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds hp)] with x hx
  change rad (sp x) < 2/3 at hx
  have e : χ (sp x) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [extend, drift, bend, e, axis_mul]

lemma extend_face (hp : rad (sp p) = 1) (hp' : rad (sp (p + d p)) = 1) :
    extend d p = p + d p := by
  rw [sp_add] at hp'
  have e : χ (sp p) = 1 := by unfold χ; rw [hp]; norm_num [Real.smoothTransition.one]
  rw [extend, drift, bend, e, one_smul, one_mul, hp, one_smul, shore, axis_unit hp, tx_sp,
    axis_unit hp', add_sub_cancel_left, tx_sp]

lemma bend_pos {d : V 4} (hv : 1/2 ≤ rad v) (hd : rad (sp d) ≤ 1/4) :
    0 < rad (bend v d) := by
  have h := rad_sub_le (bend v d) (χ v • sp d)
  rw [bend, add_sub_cancel_right, rad_smul,
    abs_of_nonneg (a := χ v) (Real.smoothTransition.nonneg _ : 0 ≤ χ v)] at h
  have h' : χ v * rad (sp d) ≤ 1 * (1/4) :=
    mul_le_mul (Real.smoothTransition.le_one _) hd (rad_nonneg _) zero_le_one
  unfold bend
  linarith only [h, h', hv]

lemma axis_cd (hv : 0 < rad v) : ContDiffAt ℝ ∞ axis v :=
  ((contDiffAt_rad (rad_pos_iff.mp hv)).inv hv.ne').smul contDiffAt_id

lemma drift_cd {z : V 3 × V 4} (hv : 1/2 ≤ rad z.1) (hd : rad (sp z.2) ≤ 1/4) :
    ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => drift z.1 z.2) z := by
  have hr : ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => rad z.1) z :=
    (contDiffAt_rad (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv))).comp z contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => χ z.1) z :=
    Real.smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul hr).sub contDiffAt_const)
  have hb : ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => bend z.1 z.2) z :=
    contDiffAt_fst.add (hc.smul contDiffAt_snd.sp)
  exact (hc.mul (((contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_snd).contDiffAt)).tx
    ((hr.smul ((axis_cd (bend_pos hv hd)).comp (g := axis) z hb)).sub contDiffAt_fst)

/-- Sphere regularity needed to have a good extension through radius 1. -/
def Wet (d : V 4 → V 4) : Prop :=
  ∀ p, rad (sp p) = 1 → ContDiffAt ℝ ∞ d p ∧ ‖d p‖ ≤ 1 ∧ rad (sp (d p)) ≤ 1/4

lemma shore_rad (hp : 0 < rad (sp p)) : rad (sp (shore p)) = 1 := by
  rw [shore, sp_tx, rad_axis hp]

lemma Wet.nice (h : Wet d) : Nice (extend d) p := by
  refine Eventually.of_forall fun x => ?_
  rcases lt_or_ge (rad (sp x)) (2/3) with hi|hi
  · have e := extend_core d hi
    exact ⟨contDiffAt_id.congr_of_eventuallyEq e, by rw [e.eq_of_nhds]; rfl⟩
  have hv : 1/2 ≤ rad (sp x) := by linarith
  have hp' : 0 < rad (sp x) := by linarith
  obtain ⟨hd, _, hs⟩ := h _ (shore_rad hp')
  have hc : ContDiffAt ℝ ∞ shore x :=
    (contDiff_apply ℝ ℝ _).contDiffAt.tx ((axis_cd hp').comp x contDiff_sp.contDiffAt)
  constructor
  · exact contDiffAt_id.add ((drift_cd (z := (sp x, d (shore x))) hv hs).comp
      (f := fun x => (sp x, d (shore x)))
      (g := fun z : V 3 × V 4 => drift z.1 z.2) x
      (contDiff_sp.contDiffAt.prodMk (hd.comp x hc)))
  · rw [extend, sp_add, drift, sp_tx, add_sub_cancel, rad_smul, abs_of_pos hp',
      rad_axis (bend_pos hv hs), mul_one]
end

lemma absorb_const {u : Hy ℝ} {C : ℝ} (h : u ≲[b] A) (ha : A ≺ 1) (hc : 0 < C) :
    Ev (u ≤ C) :=
  (((Budget.bound_base.mp h).trans_strict ha).lt_mul hc).mono fun hx =>
    (le_abs_self _).trans (by simpa using hx.le)

/-- A boundary motion small with all required jets. -/
structure Ripple (k : ℕ) (A : Hy ℝ) (d : Hy (V 4 → V 4)) : Prop where
  tiny : A ≺ 1
  face : Ev (∀ p, rad (sp p) = 1 →
    ContDiffAt ℝ ∞ d p ∧ jnorm k d p ≤ A)

namespace Ripple

variable {d : Hy (V 4 → V 4)}

lemma jet (h : Ripple k A d) (hx : Ev (rad (sp x) = 1)) :
    JetAt b k A d x := by
  have hg := (h.face.and hx).mono (q := ContDiffAt ℝ ∞ d x ∧ jnorm k d x ≤ A)
    fun hh => hh.1 _ hh.2
  exact ⟨hg.left.mono (fun hx => hx.of_le (WithTop.coe_le_coe.mpr le_top)),
    .of_le (.of_forall (jnorm_nonneg ..)) hg.right⟩

lemma wet (h : Ripple k A d) : Ev (Wet d) := by
  have he : 0 ∈ interior {z : V 4 | ‖z‖ ≤ 1 ∧ rad (sp z) ≤ 1/4} := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (continuous_norm.continuousAt.eventually (ge_mem_nhds (by simp))).and
      ((continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds (by norm_num)))
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp he)
  filter_upwards [h.face, absorb_const (.refl (x := A)) h.tiny hr] with i hi ha
  intro p hp
  obtain ⟨hc, hb⟩ := hi _ hp
  exact ⟨hc, hs (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (norm_le_jnorm ..).trans (hb.trans ha)))⟩

def ann := {z : V 3 | z ∈ disk ∧ 1/2 ≤ rad z}
def knobs := {z : V 4 | ‖z‖ ≤ 1 ∧ rad (sp z) ≤ 1/4}

lemma compact_ann : IsCompact ann :=
  isCompact_disk.inter_right (isClosed_le continuous_const continuous_rad)

lemma compact_knobs : IsCompact knobs := by
  have : IsCompact {z : V 4 | ‖z‖ ≤ 1} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : V 4) 1
  exact this.inter_right (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)

lemma shore_jet (hx : Ev (sp x ∈ ann)) :
    PairAt b k A (fun z => shore z - tx (x 0) 0) (fun z => shore z - tx (x 0) 0) x x := by
  have hx' : Ev (x ∈ tube) := hx.mono fun h => h.1
  have hu : JetAt b k 1 axis (sp x) := .of_compact compact_ann
    (fun _ hz => (axis_cd (lt_of_lt_of_le (by norm_num) hz.2)).of_le
      (WithTop.coe_le_coe.mpr le_top)) hx
  have hp := (jet_t k x).prodMk ((jet_sp k hx').comp_left hu (.const _))
  simp only [shore, ← tx_sub, sub_zero]
  exact (PairAt.refl hp).map_smooth (contDiff_fst.tx contDiff_snd)

lemma pair_extend (h : Ripple k A d) (hx : Ev (x ∈ tube)) :
    PairAt b k A (fun z => extend d z - x) (fun z => z - x) x x := by
  rcases ev_or.mp (.of_forall (lt_or_ge (rad (sp x)) (2/3))) with hi|hi
  · exact (PairAt.refl (jet_id k x)).congr
      (hi.mono fun hi => (extend_core _ hi).sub (.refl _ _)) (.of_forall .rfl)
  have ha : Ev (sp x ∈ ann) :=
    (hx.and hi).mono fun hp => ⟨hp.1, le_trans (by norm_num) hp.2⟩
  have hr : Ev (rad (sp (shore x)) = 1) :=
    hi.mono fun hp => shore_rad (lt_of_lt_of_le (by norm_num) hp)
  have hd : PairAt b k A d (fun _ => 0) (shore x) (shore x) :=
    .of_right .zero (Budget.bound_base.mpr h.tiny.bound)
      (by simpa only [sub_zero] using h.jet hr)
  have hu := PairAt.comp_sub (tx (x 0) 0) (tx (x 0) 0) hd (shore_jet ha)
  have hl : Ev ((sp x, d (shore x)) ∈ ann ×ˢ knobs) := by
    filter_upwards [ha, h.wet, hr] with i ha hw hr
    exact ⟨ha, (hw _ hr).2⟩
  have hr' : Ev ((sp x, 0) ∈ ann ×ˢ knobs) :=
    ha.mono fun ha => ⟨ha, (by norm_num [knobs])⟩
  have hb := ((PairAt.refl (jet_sp k hx)).prodMk hu).map_compact
    (q := fun z : V 3 × V 4 => drift z.1 z.2) (compact_ann.prod compact_knobs)
    (fun _ hz => (drift_cd hz.1.2 hz.2.2).of_le (by
      exact_mod_cast (le_top : (k:ℕ∞) + 1 ≤ ⊤))) hl hr'
  simpa only [drift_zero, add_zero, extend, add_sub_right_comm] using
    (PairAt.refl (jet_id k x)).add hb

lemma shift_bound (h : Ripple k A d) (hx : Ev (x ∈ tube)) :
    ‖extend d x - x‖ ≲[b] A := by simpa using (h.pair_extend hx).val

lemma pull {g g' : Hy Rep} (h : Ripple (k + 1) A d) (hx : Ev (x ∈ tube))
    (hp : pair k A g g' (extend d x) x) :
    pair k A (Coord.pullback (extend d) g) g' x x := by
  have e (r : Rep) : Coord.pullback id r = r := by
    funext p
    simp [Coord.pullback, jacmat_id, SmoothBranching.pull]
  simpa only [e] using pair_pullback (g := id) x (h.pair_extend hx) hp

lemma fit (h : Ripple (k + 1) A d) (hx : Ev (x ∈ tube)) :
    Fit k A (extend d) x := by
  have hx' : Ev (extend d x ∈ tube) :=
    (h.wet.and hx).mono fun hx => hx.1.nice.maps hx.2
  exact ⟨⟨x, (h.pair_extend hx).left⟩, h.pull hx
    (pair_bg _ hx' hx (h.shift_bound hx))⟩

end Ripple

lemma absorb {A B u : Hy ℝ} (h : u ≲[b] A) (hab : A ≺ B) (hb : Ev (0 < B)) : Ev (u < B) :=
  (hb.and ((Budget.bound_base.mp h).trans_strict hab).lt).mono fun hh =>
    lt_of_le_of_lt (le_abs_self _) (by rw [← abs_of_pos hh.1]; exact hh.2)

structure Still (d : V 4 → V 4) (e : ℝ) : Prop where
  nice : ∀ p, Nice (extend d) p
  time : ∀ p ∈ tube, |extend d p 0 - p 0| ≤ e
  inj : InjOn (extend d) tube

lemma Ripple.still {d : Hy (V 4 → V 4)} {e : Hy ℝ} (h : Ripple (k + 1) A d)
    (ha : A ≺ e) (he : Ev (e ∈ Ioc 0 (1/10))) : Ev (Still d e) := by
  have hb : Ev (∀ x ∈ tube, jnorm (k + 1) (extend d - id) x ≤ e) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hp := (h.pair_extend hx).sub_jet
    simp only [sub_sub_sub_cancel_right] at hp
    exact (absorb hp.bound ha he.left).mono le_of_lt
  filter_upwards [h.wet, he, hb] with i hw he hb
  refine ⟨fun _ => hw.nice, fun p hp =>
    (norm_le_pi_norm ((extend d - id : V 4 → V 4) p) 0).trans
      ((norm_le_jnorm ..).trans (hb p hp)), fun x hx y hy eq => ?_⟩
  have hi := convex_tube.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (hw.nice.cd.differentiableAt (by decide)).sub differentiableAt_id)
    (fun p hp => (fderiv_le_jnorm (by simp)).trans ((hb p hp).trans he.2)) hx hy
  simp [eq] at hi
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_sub_rev x y]))

end Radial

section Lens

/-! ## Attaching the wall -/

@[expose] public def Threaded (a : Mat 4 4) : Prop :=
  Sliced a ∧ (Cone.ofSlice a).time (tx 1 0)

section
variable {D U : Set (V 4)} {W : Wall (flat 4)} {F : V 4 → V 4}

public structure Mounted (W : Wall (flat 4)) (D U : Set (V 4)) (F : V 4 → V 4) : Prop where
  wall : W.Local ∞ D
  Ω : W.Ω = defZ
  relOpen : RelOpen U tube
  conn : IsPreconnected U
  sheet_sub : sheet ⊆ U
  maps : MapsTo F U D
  nice : ∀ p ∈ U, Nice F p
  inj : InjOn F U
  mark : ∀ q, cylMap q ∈ U → W.mark (F (cylMap q)) = q
  future : W.h.time (F 0) (jacmat F 0 *ᵥ tx 1 0)

lemma basic_of_threaded {g : Lor (flat 4)} (ho : RelOpen U tube)
    (hr : RegNear g ∞ U) (ht : ∀ x ∈ U, Threaded (g.mat x)) :
    (Rep.wall g.mat).Basic ∞ U := by
  obtain ⟨O, hs, h⟩ := hr
  obtain ⟨hg, hoo, hc⟩ := Lor.regular_flat.mp h
  let S := {x ∈ O | Sliced (g.mat x)}
  have hop : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨hx, hx'⟩
    apply mem_nhds_iff.mp
    have m := hoo.mem_nhds hx
    exact (hoo.eventually_mem hx).and ((hc.continuousOn.continuousAt m).tendsto.eventually_sliced
      hx' ((hoo.eventually_mem hx).mono fun y hy => (hg.good y hy).isSymm))
  exact Rep.basic _ (by decide) le_rfl ho ⟨S, fun _ hx => ⟨hs hx, (ht _ hx).1⟩,
    Rep.regular_of_sliced _ hop (hc.mono fun _ hx => hx.1) (fun _ hx => hx.2)⟩

lemma Mounted.embed [CurvatureAPI] (h : Mounted W D U F)
    (ht : ∀ x ∈ U, Threaded (Coord.pullback F W.h.mat x)) :
    let m := Rep.wall (Coord.pullback F W.h.mat)
    m.Pane ∞ U ∧ m.Emb W ∞ U D F := by
  let g := W.h.pullback (flat 4) F
  let a : Rep := g.mat
  have h0 : (0 : V 4) ∈ U :=
    h.sheet_sub ⟨_, interior_subset zero_mem_interior_disk, tx_zero_zero⟩
  have hc : CdNear (flat 4) (flat 4) (∞ + 1) F U :=
    cdNear_iff.mpr fun x hx => by
      simpa [cdAt_flat_iff] using (h.nice x hx).mono fun _ hz => hz.1
  have hr : RegNear g ∞ U := by
    refine RegNear.pullback h.wall.regularNear reg_flat hc h.maps ?_
    intro x hx e
    apply (ht _ hx).1.det_ne
    rw [Coord.pullback, det_pull, jacmat_eq_jac, e]
    simp
  have hb : a.wall.Basic ∞ U := basic_of_threaded h.relOpen hr ht
  have he : EqOn g.cone a.wall.h.cone U :=
    hr.goodOn.eqOn_of_mat hb.goodOn (fun _ _ => rfl) h.conn h0
      ((hr.goodOn.good _ h0).eq_of_time (hb.good h0) rfl
        ((Cone.pull_time ..).mpr h.future) (ht _ h0).2)
  have hi : a.wall.Imm W ∞ U D F := by
    refine Wall.Imm.of_conformal hb h.wall.toBasic h.maps hc ?_ ?_
    · intro x hx
      refine ⟨1, zero_lt_one, ?_, ?_⟩
      · rw [h.Ω, one_mul]
        change defZ (F x) = defZ x
        unfold defZ sph.factor
        rw [← rad_sq, ← rad_sq, (h.nice x hx).self_of_nhds.2]
      · rw [one_pow, Cone.scale_one]
        exact he hx
    · rintro x ⟨hx, hx'⟩
      obtain ⟨q, rfl⟩ := mem_range_cylMap.mpr hx'
      rw [Function.comp_apply, h.mark _ hx, Rep.mark_cylMap]
  refine ⟨⟨a.good (h.wall.transfer hb hi), h.relOpen, fun _ hx => (ht _ hx).2, ?_⟩, hi, h.inj⟩
  intro t x hx
  rw [first_tx]
  exact (ht _ hx).1.sliceMetric_posDef

public lemma Mounted_attach [CurvatureAPI] [SurfaceAPI] (h : Mounted W D U F)
    (ht : ∀ x ∈ U, Threaded (Coord.pullback F W.h.mat x)) :
    let a : Rep := Coord.pullback F W.h.mat
    a.wall.Pane ∞ U ∧ W.Slice D (F ∘ tx 0) ∧ W.data (F ∘ tx 0) = a.data := by
  obtain ⟨hp, he⟩ := h.embed ht
  have s := (hp.germ h.sheet_sub).toAdapted.slice h.sheet_sub
  exact ⟨hp, s.image hp.toLocal h.wall he,
    (s.span hp.toLocal).toSection.imm_data hp.toDirichlet h.wall.toBasic he.toImm s.maps⟩

end

lemma near_bg {p : Hy (V 4)} {A : Hy (Mat 4 4)}
    (hp : Ev (p ∈ tube)) (ha : ‖A - bg p‖ ≺ 1) :
    ∃ x ∈ sheet, Near (𝓝 (bg x)) A := by
  obtain ⟨x, hx, hn⟩ := near_of_isCompact (x := tx 0 (sp p)) isCompact_sheet
    (hp.mono fun hh => mem_image_of_mem _ hh)
  have hb : Near (𝓝 (bg x)) (bg p) := by
    simpa only [bg, sp_tx] using hn.map ((contDiff_bg ∞).continuous.tendsto x)
  have hz : Near (𝓝 0) (A - bg p) := near_nhds_iff.mpr (by simpa)
  refine ⟨x, hx, ?_⟩
  have : Near (𝓝 (0 + bg x)) (A - bg p + bg p) := hz.tendsto.add hb.tendsto
  simpa only [zero_add, sub_add_cancel] using this

lemma threaded {p : Hy (V 4)} {A : Hy (Mat 4 4)}
    (hp : Ev (p ∈ tube)) (ha : ‖A - bg p‖ ≺ 1) (hs : Ev A.IsSymm) :
    Ev (Threaded A) := by
  obtain ⟨x, _, hb⟩ := near_bg hp ha
  have hn : Ev (bil A (tx 1 0) (tx 1 0) < 0) :=
    (hb.tendsto.bil tendsto_const_nhds tendsto_const_nhds).eventually
      (gt_mem_nhds (time_bg x).1)
  exact (show Ev (Sliced A) from hb.tendsto.eventually_sliced (sliced_bg _) hs).and
    (hn.mono fun hn => (Cone.ofSlice_time ..).mpr ⟨hn, by simp⟩)

/-! ## Exact maps and metrics -/

def through (a : Setup) (t : ℝ) := extend a.shift ∘ rig a t

def lens (a : Setup) (t : ℝ) (y : Exposure) := through a t ∘ extend y.b

def profile (a : Setup) (t : ℝ) : Rep := Coord.pullback (through a t) a.g

def actual (a : Setup) (t : ℝ) (y : Exposure) : Rep :=
  Coord.pullback (lens a t y) y.W.h.mat

def shoot (a : Setup) (t : ℝ) : Cut :=
  ⟨t, actual a t, fun y => lens a t y ∘ tx 0⟩

section Maps
variable [Request] [Design]

section Ordinary
variable [Moment] [Tempo] {u : ℝ} {a : Setup} {t : ℝ} {p : V 4}

def closeTime (a : Setup) (t : ℝ) := a.α * t - r0

abbrev front := earlySlab early

def wide (a : Setup) (t : ℝ) := hall (Ioo (-1) (closeTime a t + r2/6))

def tail (a : Setup) (t : ℝ) := {p ∈ tube | |p 0 - closeTime a t| ≤ r2/8}

omit [Tempo] in
lemma r0_small : r0 ≤ 1 := (r0_lt_h.trans (h_lt_d.trans d_lt_one)).le

omit [Tempo] in
lemma r2_small : r2 ≤ 1 := (r2_lt_r1.trans r1_lt_r0).le.trans r0_small

omit [Tempo] in
lemma margin : r2/1000 ∈ Ioc (0:ℝ) (1/10) :=
  ⟨div_pos r2_pos (by norm_num), by linarith only [r2_small]⟩

structure SceneAt (u : ℝ) (a : Setup) (t : ℝ) : Prop extends Input u a where
  room : 20 ≤ early
  long : 20 * early ≤ fullT
  speed : |a.α - 1| ≤ r2/1000
  cut : t ∈ cutInterval
  shift : Still a.shift (r2/1000)

omit [Tempo] in
lemma ranged (ha : |a.α - 1| ≤ r2/1000) : a.α ∈ Icc (1/2) 2 := by
  constructor <;> linarith only [abs_le.mp ha, r2_small]

namespace SceneAt
variable (h : SceneAt u a t)
include h

lemma range : a.α ∈ Icc (1/2) 2 := ranged h.speed
lemma pos : 0 < a.α := lt_of_lt_of_le (by norm_num) h.range.1

lemma big : early ≤ closeTime a t := by
  have ht : 0 ≤ t := by linarith only [h.cut.1, h.room, h.long]
  unfold closeTime
  linarith only [mul_le_mul_of_nonneg_right h.range.1 ht,
    h.cut.1, h.room, h.long, r0_small]

lemma sheet : sheet ⊆ front := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx, le_rfl, le_trans (by norm_num) h.room⟩

lemma front_wide : front ⊆ wide a t := fun _ hp =>
  ⟨hp.1, by constructor <;> linarith only [hp.2.1, hp.2.2, h.big, r2_pos]⟩

lemma tail_wide : tail a t ⊆ wide a t := fun _ hp =>
  ⟨hp.1, by constructor <;> linarith only [abs_le.mp hp.2, h.big, h.room, r2_pos, r2_small]⟩

lemma niceRig : Nice (rig a t) p :=
  .of_forall fun _ => ⟨cd_rig (h.rot_smooth _), rad_rig (h.rot _)⟩

lemma nice : Nice (through a t) p := (h.shift.nice _).comp h.niceRig

lemma inj : InjOn (through a t) tube :=
  h.shift.inj.comp (LeftInvOn.injOn fun _ _ => rev_rig h.pos.ne' (h.rot _))
    fun _ => h.niceRig.maps

end SceneAt

structure Take (u : ℝ) (a : Setup) (t : ℝ) (y : Exposure) : Prop extends SceneAt u a t where
  valid : y.Valid a t
  boost : Still y.b (r2/1000)

namespace Take

variable {y : Exposure} (h : Take u a t y)
include h

lemma nice : Nice (lens a t y) p :=
  h.toSceneAt.nice.comp (h.boost.nice _)

/-- Lens coordinates track the rigid affine clock on the whole reel. -/
lemma timing (hp : p ∈ tube) : |p 0 + a.α * (lens a t y p 0 - t)| ≤ r2/200 := by
  let q := extend y.b p
  have hs : |q 0 - p 0| ≤ r2/1000 := h.boost.time p hp
  have hr : |lens a t y p 0 - (t - q 0 / a.α)| ≤ r2/1000 :=
    h.shift.time _ (h.niceRig.maps ((h.boost.nice _).maps hp))
  have hm : |a.α * (lens a t y p 0 - (t - q 0 / a.α))| ≤ 2 * (r2/1000) := by
    rw [abs_mul, abs_of_pos h.pos]
    exact mul_le_mul h.range.2 hr (abs_nonneg _) (by norm_num)
  rw [mul_sub, mul_sub _ t, mul_div_cancel₀ _ h.pos.ne'] at hm
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hm, abs_le.mp hs]

lemma timing' (hp : p ∈ tube) :
    |(p 0 - closeTime a t) + a.α * (lens a t y p 0 - r0)| ≤ r2/100 := by
  have hr : |(a.α - 1) * r0| ≤ r2/1000 := by
    rw [abs_mul, abs_of_pos r0_pos, ← mul_one (r2/1000)]
    exact mul_le_mul h.speed r0_small r0_pos.le margin.1.le
  rw [closeTime, abs_le]
  constructor <;> linarith only [abs_le.mp (h.timing hp), abs_le.mp hr]

/-- Allowing a factor two in either direction. -/
lemma upper {z c : ℝ} (hc : 0 ≤ c) (hz : a.α * z ≤ c) : z ≤ 2 * c := by
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [hz, mul_le_mul_of_nonneg_right h.range.1 hc]

lemma high (hp : p ∈ tube) (ht : -1 ≤ p 0) : lens a t y p 0 ≤ fullT + 100 := by
  have h' : lens a t y p 0 - t ≤ 2 * 2 :=
    h.upper (by norm_num) (by linarith only [abs_le.mp (h.timing hp), ht, r2_small])
  linarith only [h', h.cut.2]

lemma wide_reel : MapsTo (lens a t y) (wide a t) reel := by
  intro p hp
  have h' : r0 - lens a t y p 0 ≤ 2 * (r2/4) :=
    h.upper (by linarith only [r2_pos]) (by linarith only [abs_le.mp (h.timing' hp.1), hp.2.2])
  exact ⟨h.nice.maps hp.1, by linarith only [h'], h.high hp.1 hp.2.1.le⟩

lemma front_slab : MapsTo (lens a t y) front slab := by
  intro p hp
  refine ⟨h.nice.maps hp.1, ?_, h.high hp.1 (le_trans (by norm_num) hp.2.1)⟩
  have he := h.room
  have h' : t - lens a t y p 0 ≤ 2 * (early+1) :=
    h.upper (by linarith only [he]) (by linarith only [abs_le.mp (h.timing hp.1), hp.2.2, r2_small])
  unfold early at he h'
  linarith only [h', he, h.cut.1]

lemma start (x : V 3) (hx : x ∈ disk) :
    lens a t y (tx 0 x) ∈ slab ∧ |lens a t y (tx 0 x) 0 - t| ≤ 1 := by
  have hp := h.sheet ⟨_, hx, rfl⟩
  refine ⟨h.front_slab hp, ?_⟩
  have hz := h.timing hp.1
  rw [tx_zero, zero_add, abs_mul, abs_of_pos h.pos] at hz
  exact (h.upper (by linarith only [r2_pos]) hz).trans (by linarith only [r2_small])

lemma mark (q : cyl) : y.W.mark (lens a t y (cylMap q)) = q := by
  let p := extend y.b (cylMap q)
  let x := rig a t p
  have hc := defZ_zero.mp (defZ_cylMap q)
  have ep : p = cylMap q + y.b (cylMap q) :=
    extend_face hc (rad_eq_one.mpr (h.valid.sphere q))
  have hx : rad (sp x) = 1 := (h.niceRig.self_of_nhds.2.trans
    (h.boost.nice _).self_of_nhds.2).trans hc
  have e : lens a t y (cylMap q) = x + a.shift x := by
    apply extend_face hx
    obtain ⟨r, er⟩ := mem_range_cylMap.mpr (defZ_zero.mpr hx)
    rw [← er]
    exact rad_eq_one.mpr (h.shift_sphere r)
  have hm := h.valid.marked q
  rw [← ep] at hm
  rw [e]
  exact hm

lemma future :
    y.W.h.time (lens a t y 0) (jacmat (lens a t y) 0 *ᵥ tx 1 0) := by
  have h0 := h.sheet ⟨_, interior_subset zero_mem_interior_disk, rfl⟩
  have hl := ((h.nice (p := tx 0 0)).cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).tx (hasDerivAt_const _ 0))
  have e : lens a t y ∘ (fun s => tx s 0) = (fun s => tx (t - s / a.α) 0) := by
    have fix (d : V 4 → V 4) (s : ℝ) : extend d (tx s 0) = tx s 0 :=
      (extend_core d (p := tx s 0) (by norm_num)).eq_of_nhds
    ext1
    simp [lens, through, fix, rig, tick]
  rw [e, tx_zero_zero] at hl
  rw [tx_zero_zero] at h0
  have ej := hl.unique (((hasDerivAt_const _ t).sub
    ((hasDerivAt_id' (0 : ℝ)).div_const _)).tx (hasDerivAt_const _ 0))
  rw [jacmat_mulVec, ej, show tx (0 - 1 / a.α) 0 = a.α⁻¹ • (tx (-1) 0 : V 4) by
    rw [← tx_smul]; simp]
  have hz := h.wide_reel (h.front_wide h0)
  exact (h.valid.solution.good (h.valid.extent hz)).time_smul (inv_pos.mpr h.pos)
    (h.valid.past _ hz)

lemma mounted : Mounted y.W y.D (wide a t) (lens a t y) where
  wall := h.valid.solution
  Ω := h.valid.defining
  relOpen := by
    change RelOpen (tube ∩ (fun x => x 0) ⁻¹' Ioo _ _) tube
    exact (RelOpen.refl _).inter_open (isOpen_Ioo.preimage (continuous_apply _))
  conn := (convex_hall (convex_Ioo ..)).isPreconnected
  sheet_sub := h.sheet.trans h.front_wide
  maps _ hp := h.valid.extent (h.wide_reel hp)
  nice _ _ := h.nice
  inj := (h.inj.comp h.boost.inj (fun _ => (h.boost.nice _).maps)).mono fun _ hp => hp.1
  mark q _ := h.mark q
  future := h.future

end Take

/-! ## Covering the launch seam -/

omit [Request] [Design] [Moment] [Tempo] in
lemma strip (c δ : ℝ) : {p ∈ tube | |p 0 - c| ≤ δ} = hall (Icc (c-δ) (c+δ)) := by
  ext p
  simp only [hall, mem_ofPred, abs_le, mem_Icc]
  exact and_congr_right fun _ => by constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

omit [Tempo] in
lemma compact_tail : IsCompact (tail a t) := by
  rw [tail, strip]
  generalize closeTime a t - r2 / 8 = l, closeTime a t + r2 / 8 = r
  convert ((isCompact_Icc (a := l) (b := r)).prod isCompact_disk).image
    (continuous_fst.tx continuous_snd) using 1
  ext p
  refine ⟨fun hp => ⟨(p 0, sp p), ⟨hp.2, hp.1⟩, tx_sp p⟩, ?_⟩
  rintro ⟨⟨_, _⟩, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx.2, hx.1⟩

namespace Take
variable {y : Exposure} (h : Take u a t y)
include h

lemma seam_extent : seamBand ⊆ y.D := by
  rintro p ⟨hp, ht⟩
  rw [abs_le] at ht
  exact h.valid.extent ⟨hp, by
    constructor <;> linarith only [ht.1, ht.2, r2_small, r0_small, h.long, h.room]⟩

lemma hit : (seamBand ∩ lens a t y '' tail a t).Nonempty := by
  let p : V 4 := tx (closeTime a t) 0
  have e : p 0 = closeTime a t := rfl
  have hp : p ∈ tail a t :=
    ⟨tx_mem_tube.mpr (interior_subset zero_mem_interior_disk),
      by rw [e, sub_self, abs_zero]; exact div_nonneg r2_pos.le (by norm_num)⟩
  refine ⟨_, ⟨h.nice.maps hp.1, ?_⟩, mem_image_of_mem _ hp⟩
  have hz := h.timing' hp.1
  rw [e, sub_self, zero_add, abs_mul, abs_of_pos h.pos] at hz
  exact (h.upper (by linarith only [r2_pos]) hz).trans (by linarith)

lemma trapped (hp : p ∈ tube) (hq : lens a t y p ∈ seamBand) : p ∈ tail a t := by
  have hz : |a.α * (lens a t y p 0 - r0)| ≤ 2 * (r2/50) := by
    rw [abs_mul, abs_of_pos h.pos]
    exact mul_le_mul h.range.2 hq.2 (abs_nonneg _) (by norm_num)
  refine ⟨hp, abs_le.mpr ?_⟩
  constructor <;> linarith only [abs_le.mp (h.timing' hp), abs_le.mp hz]

lemma cover (ho : RelOpen (lens a t y '' wide a t) y.D) :
    seamBand ⊆ lens a t y '' tail a t := by
  obtain ⟨O, hO, e⟩ := ho.exists_open
  let K := lens a t y '' tail a t
  have hk : IsClosed K :=
    (compact_tail.image_of_continuousOn fun _ _ =>
      h.nice.cd.continuousAt.continuousWithinAt).isClosed
  have hs : IsPreconnected seamBand := by
    rw [seamBand, strip]
    exact (convex_hall (convex_Icc ..)).isPreconnected
  have sub : K ⊆ O := (image_mono h.tail_wide).trans (by rw [e]; exact inter_subset_right)
  intro p hp
  by_contra hn
  obtain ⟨x, hx, ho, hk⟩ := hs O Kᶜ hO hk.isOpen_compl
    (fun x _ => (em (x ∈ K)).imp_left fun hx => sub hx)
    (h.hit.mono (inter_subset_inter_right _ sub)) ⟨p, hp, hn⟩
  obtain ⟨q, hq, rfl⟩ := e.symm.subset ⟨h.seam_extent hx, ho⟩
  exact hk ⟨_, h.trapped hq.1 hx, rfl⟩

lemma at_seam [CurvatureAPI] (ht : ∀ p ∈ wide a t, Threaded (actual a t y p)) :
    ∃ f, y.W.Copy (actual a t y).wall ∞ seamBand f ∧ MapsTo f seamBand (tail a t) := by
  obtain ⟨hp, he⟩ := h.mounted.embed ht
  have hs := h.cover (he.relOpen_image hp.toBasic h.valid.solution.toBasic)
  obtain ⟨e, ee, hsrc, _, _, hc⟩ :=
    (he.asCopy hp.toLocal h.valid.solution h.tail_wide).exists_oph
  refine ⟨_, hc.mono hs, fun p hp => ?_⟩
  rw [← ee] at hs
  obtain ⟨q, hq, rfl⟩ := hs hp
  rwa [e.left_inv (hsrc hq)]

end Take

end Ordinary

end Maps

/-! ## Estimates, through these changes -/

local notation "b₀" => Budget.base

section
variable {F G : Hy (V 4 → V 4)} {x : Hy (V 4)} {A : Hy ℝ} {k : ℕ}

lemma Centered.comp (hg : Centered k G (F x)) (hf : Centered k F x) :
    Centered k (G ∘ F) x := by
  obtain ⟨d, hd⟩ := hg
  obtain ⟨c, hc⟩ := hf
  exact ⟨d, (PairAt.comp_sub (f := F) (g := F) (A := 1) c c (.refl hd) (.refl hc)).left⟩

lemma Centered.cd (h : Centered (k + 1) F x) : Ev (ContDiffAt ℝ 1 F x) := by
  obtain ⟨c, hc⟩ := h
  filter_upwards [hc.cd] with i hi
  have h₁ := hi.of_le (show (1 : ℕ∞ω) ≤ ↑(k + 1) by simp)
  simpa only [sub_add_cancel] using! h₁.add (contDiffAt_const (c := c))

lemma Centered.chain (hf : Centered (k + 1) F x) (hg : Centered (k + 1) G (F x)) (g : Hy Rep) :
    Ev (Coord.pullback (G ∘ F) g =ᶠ[𝓝 x] Coord.pullback F (Coord.pullback G g)) := by
  filter_upwards [hf.cd, hg.cd] with i hf hg
  filter_upwards [hf.eventually (by decide), hf.continuousAt.eventually
    (hg.eventually (by decide))] with z hz hz'
  exact Coord.pullback_comp hz'.differentiableAt_one hz.differentiableAt_one g

lemma Fit.comp (hg : Fit k A G (F x)) (hf : Fit k A F x) : Fit k A (G ∘ F) x where
  centered := hg.centered.comp hf.centered
  pull_bg := (hf.pull hg.pull_bg).congr (hf.centered.chain hg.centered _) (.of_forall .rfl)

lemma Fit.mono_zero {B : Hy ℝ} (h : Fit k A F x) (hb : A ≺ B) : Fit 0 B F x :=
  ⟨h.centered.of_le (by omega),
    (h.pull_bg.of_le (Nat.zero_le k)).mono (Budget.bound_base.mpr hb.bound)⟩

end

variable [Request] [Design] [Scene] [Pace]

structure Buffer : Prop where
  room : Ev (20 ≤ early)
  long : Ev (20 * early ≤ fullT)
  error : err ≺ tol
  sharp : tol ≺ r2/1000
  fine : tol ≺ d
  crude : d ≺ 1

structure Arena (u : Hy ℝ) (a : Hy Setup) : Prop extends Buffer where
  input : Ev (Input u a)

structure Pointed (u : Hy ℝ) (a : Hy Setup) (t : Hy ℝ) : Prop extends Arena u a where
  cut : Ev (t ∈ cutInterval)

abbrev order := Request.k + 19
abbrev order' := Request.k + 18

variable {u : Hy ℝ} {a : Hy Setup} {t : Hy ℝ} {p : Hy (V 4)}

namespace Arena
variable (h : Arena u a)
include h

lemma speed : Ev (|a.α - 1| ≤ r2/1000) := by
  filter_upwards [h.input, absorb (.refl _) h.sharp (.of_forall margin.1)]
    with _ hi ht using hi.rate.trans ht.le

lemma tolerable : tol ≺ 1 := h.fine.trans h.crude

lemma small : tol ≲[b₀] 1 := Budget.bound_base.mpr h.tolerable.bound

lemma turning : Turning cost tol a t where
  tol := h.small
  rate := .of_le (.of_forall (norm_nonneg _)) (h.input.mono fun hi => hi.rate)
  range := h.speed.mono ranged
  ortho := h.input.mono fun hi => hi.rot _
  slow := ⟨h.input.mono (fun hi => ((hi.rot_smooth _).of_le
    (WithTop.coe_le_coe.mpr le_top)).sub contDiffAt_const),
    .of_le (.of_forall (jnorm_nonneg ..)) (h.input.mono fun hi => hi.rot_slow _)⟩

lemma shift : Ripple cost tol a.shift :=
  ⟨h.tolerable, h.input.mono fun hi p hp => by
    obtain ⟨q, rfl⟩ := mem_range_cylMap.mpr (defZ_zero.mpr hp)
    exact ⟨hi.shift_smooth q, hi.shift_small q⟩⟩

lemma pump (hp : Ev (p ∈ tube)) : pair cost tol a.g bg p p :=
  PairAt.of_right (jet_bg _ hp) h.small
    ⟨(h.input.and hp).mono fun hq => (hq.1.smooth _ hq.2).sub (contDiff_bg _).contDiffAt,
      .of_le (.of_forall (jnorm_nonneg ..)) ((h.input.and hp).mono fun hq =>
        hq.1.close _ hq.2)⟩

lemma revFit (t : Hy ℝ) (hp : Ev (p ∈ tube)) : Fit order tol (rev a t) p :=
  h.turning.fitRev hp

end Arena

namespace Pointed
variable (h : Pointed u a t)
include h

lemma scene : Ev (SceneAt u a t) := by
  have hs := h.shift.still h.sharp (.of_forall margin)
  filter_upwards [h.input, h.room, h.long, h.speed, h.cut, hs]
    with _ hi hr hl ha ht hs using ⟨hi, hr, hl, ha, ht, hs⟩

lemma throughFit (hp : Ev (p ∈ tube)) : Fit order tol (through a t) p := by
  have hr : Ev (rig a t p ∈ tube) := (h.scene.and hp).mono fun hq => hq.1.niceRig.maps hq.2
  exact (h.shift.fit hr).comp (h.turning.fitRig hp)

lemma maps (hp : Ev (p ∈ tube)) : Ev (through a t p ∈ tube) :=
  (h.scene.and hp).mono fun hq => hq.1.nice.maps hq.2

lemma at_profile (hp : Ev (p ∈ tube)) : pair order tol (profile a t) bg p p :=
  (h.throughFit hp).pull ((h.pump (h.maps hp)).of_le (Nat.le_succ order))

end Pointed

structure Shot (u : Hy ℝ) (a : Hy Setup) (t : Hy ℝ) (y : Hy Exposure) : Prop
    extends Pointed u a t where
  valid : Ev (y.Valid a t)

namespace Shot
variable {y : Hy Exposure} (h : Shot u a t y)
include h

lemma tiny : err ≺ 1 := h.error.trans h.tolerable

lemma ripple : Ripple order err y.b :=
  ⟨h.tiny, h.valid.mono fun hy p hp => by
    obtain ⟨q, rfl⟩ := mem_range_cylMap.mpr (defZ_zero.mpr hp)
    exact ⟨hy.smooth q, (jnorm_mono (Nat.le_succ _)).trans (hy.small q)⟩⟩

lemma take : Ev (Take u a t y) := by
  have hs := h.ripple.still (h.error.trans h.sharp) (.of_forall margin)
  filter_upwards [h.scene, h.valid, hs] with i hi hy hs using ⟨hi, hy, hs⟩

lemma cd (hp : Ev (p ∈ reel)) (k : ℕ) : Ev (ContDiffAt ℝ k y.W.h.mat p) := by
  filter_upwards [hp, h.valid] with i hp hy
  obtain ⟨O, hs, hr⟩ := hy.solution.regularNear
  obtain ⟨-, ho, hc⟩ := Lor.regular_flat.mp hr
  exact (hc.contDiffAt (ho.mem_nhds (hs (hy.extent hp)))).of_le (WithTop.coe_le_coe.mpr le_top)

lemma reel_mem (hp : Ev (p ∈ wide a t)) : Ev (lens a t y p ∈ reel) :=
  (h.take.and hp).mono fun h => h.1.wide_reel h.2

lemma boosted (hp : Ev (p ∈ tube)) : Ev (extend y.b p ∈ tube) :=
  (h.take.and hp).mono fun h => (h.1.boost.nice _).maps h.2

lemma exposed (hp : Ev (p ∈ slab)) (hp' : Ev (p ∈ reel)) :
    pair cost err y.W.h.mat a.g p p := by
  have hc := h.cd hp' cost
  have g := (h.pump hp.left).left
  exact PairAt.of_right g (Budget.bound_base.mpr h.tiny.bound)
    ⟨(hc.and g.cd).mono (fun hh => hh.1.sub hh.2), .of_le (.of_forall (jnorm_nonneg ..))
      ((h.valid.and hp).mono fun hh => hh.1.close _ hh.2)⟩

lemma actual_pair (hp : Ev (p ∈ front)) : pair order' err (actual a t y) (profile a t) p p := by
  let q : Hy (V 4) := extend y.b p
  have hq := h.boosted hp.left
  have hs : Ev (lens a t y p ∈ slab) := (h.take.and hp).mono fun h => h.1.front_slab h.2
  have hr := h.reel_mem ((h.take.and hp).mono fun h => h.1.front_wide h.2)
  have ht := (h.throughFit hq).centered
  have hi : pair order err (Coord.pullback (through a t) y.W.h.mat) (profile a t) q q :=
    ht.pair ((h.exposed hs hr).of_le (Nat.le_succ _))
  have hb : pair order' err (profile a t) (profile a t) q p := by
    refine PairAt.of_segment (fun z hz => (h.at_profile (p := z) ?_).left)
      (h.ripple.shift_bound hp.left)
    filter_upwards [hp, hq, hz] with i hp hq hz
    exact convex_tube.segment_subset hq hp.1 hz
  have hc := (h.ripple.fit hp.left).centered
  exact (h.ripple.pull hp.left ((hi.of_le (Nat.le_succ _)).trans hb)).congr
    (hc.chain (ht.of_le (Nat.le_succ _)) _) (.of_forall .rfl)

lemma wide_estimate (hp : Ev (p ∈ wide a t)) : ‖actual a t y p - bg p‖ ≺ 1 := by
  have hr := h.reel_mem hp
  have hb := jet_bg 0 hr.left
  have hw : pair 0 d y.W.h.mat bg (lens a t y p) (lens a t y p) := by
    refine PairAt.of_right hb (Budget.bound_base.mpr h.crude.bound) ⟨?_, ?_⟩
    · exact ((h.cd hr 0).and hb.cd).mono fun h => h.1.sub h.2
    · refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
      filter_upwards [h.valid, hr] with i hv hr
      rw [jnorm_zero]
      exact hv.crude _ hr
  have hf : Fit 0 d (lens a t y) p :=
    ((h.throughFit (h.boosted hp.left)).mono_zero h.fine).comp
      ((h.ripple.fit hp.left).mono_zero (h.error.trans h.fine))
  exact (Budget.bound_base.mp (hf.pull hw).val).trans_strict h.crude

lemma threaded_actual : Ev (∀ p ∈ wide a t, Threaded (actual a t y p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  refine threaded hp.left (h.wide_estimate hp) ?_
  filter_upwards [h.take, hp] with i hi hp
  exact (hi.valid.solution.good (hi.mounted.maps hp)).isSymm.pull _

end Shot

/-! ## Output frame -/

structure Attachment [Moment] [Tempo] (a : Setup) (t : ℝ) (y : Exposure) (e : ℝ) : Prop where
  slice : y.W.Slice y.D ((shoot a t).σ y)
  start (x : V 3) : x ∈ disk →
    (shoot a t).σ y x ∈ slab ∧ |(shoot a t).σ y x 0 - t| ≤ 1
  frame : Comparison.Frame Request.k early (profile a t) e ((shoot a t).a y)
  data : y.W.data ((shoot a t).σ y) = ((shoot a t).a y).data
  through : Comparison.Raw (closeTime a t + r2/8) ((shoot a t).a y)
  near : ∀ p ∈ earlySlab (closeTime a t + r2/8),
    ‖actual a t y p - bg p‖ ≤ Scale.tol Request.k
  seam : ∃ f, y.W.Copy (actual a t y).wall ∞ seamBand f ∧ MapsTo f seamBand (tail a t)

lemma Pointed.attach [CurvatureAPI] [SurfaceAPI] (h : Pointed u a t) (e : Hy ℝ)
    (he : err ≺ e) (hpos : Ev (0 < e)) :
    Ev (∀ y : Exposure, y.Valid a t → Attachment a t y e) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have h : Shot u a t y := ⟨h, hy⟩
  have hb : Ev (∀ p ∈ earlySlab early,
      jnorm (Request.k + 10) (actual a t y - profile a t) p ≤ e) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have hh := h.actual_pair hp
    exact (absorb (hh.of_le (by unfold order'; omega)).sub_jet.bound he hpos).mono le_of_lt
  have hw : Ev (∀ p ∈ wide a t, ‖actual a t y p - bg p‖ ≤ Scale.tol Request.k) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      absorb_const (.refl _) (h.wide_estimate hp) (by unfold Scale.tol; positivity)
  filter_upwards [h.take, h.threaded_actual, hb, hw] with i hi ht hb hw
  obtain ⟨hp, hs, hd⟩ := Mounted_attach hi.mounted ht
  have sub : earlySlab (closeTime a t + r2/8) ⊆ wide a t := fun _ hp =>
    ⟨hp.1, by constructor <;> linarith only [hp.2.1, hp.2.2, r2_pos]⟩
  exact ⟨hs, hi.start, ⟨⟨_, hi.front_wide, hp⟩, hb⟩, hd,
    ⟨_, sub, hp⟩, fun p h => hw _ (sub h), hi.at_seam ht⟩

end Lens

section Flash

/-! ## Choosing the cut -/

open Metric

lemma stable_mono {g : Rep} {p : V 4} {B C : ℝ} (h : TwoJet.Stable B g p) (hle : B ≤ C) :
    TwoJet.Stable C g p :=
  ⟨h.1, h.2.1.trans hle, h.2.2.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

def shifted (a : Setup) : Rep := Coord.pullback (rev a 0) bg

variable [Request] [Design]

section
variable [Moment] [Tempo] {u : ℝ} {a : Setup} {p : V 4}

lemma flat_shifted [GeoCurveTheory] [CurvatureAPI] {B : ℝ}
    (hi : Input u a) (hs : TwoJet.Stable B (shifted a) p) :
    Coord.weyl (shifted a) p = 0 := by
  have hd : (jacmat (rev a 0) p).det ≠ 0 := by
    intro e
    have h := hs.2.2
    rw [shifted, Coord.pullback, det_pull, e] at h
    norm_num at h
  have hc := cd_rev (p := p) (t := 0) (hi.rot_smooth _)
  rw [shifted, ((GeoCurveTheory.bg_metric _).of_le (by decide)).weyl_pullback (hc.of_le (by decide))
     hd, GeoCurveTheory.bg_weyl]
  funext i j k l
  simp [pull4, eval4]

structure Spot (p : V 4) : Prop where
  tube : p ∈ tube
  core : rad (sp p) < 2/3
  cut : p 0 ∈ cutInterval

lemma back (h : SceneAt u a (p 0)) (hp : Spot p) :
    rev a (p 0) p ∈ sheet ∧
      Coord.pullback (rev a (p 0)) (profile a (p 0)) =ᶠ[𝓝 p] a.g := by
  let t := p 0
  let q := rev a t p
  have hq : q ∈ sheet := by
    have e : q 0 = 0 := by simp [q, t]
    refine ⟨sp q, ?_, by rw [← e, tx_sp]⟩
    rw [mem_disk, rad_rev (h.rot _)]
    exact mem_disk.mp hp.tube
  have e : through a t ∘ rev a t =ᶠ[𝓝 p] id := by
    filter_upwards [extend_core a.shift hp.core] with z he
    change extend a.shift (rig a t (rev a t z)) = _
    rwa [rig_rev h.pos.ne' (h.rot _)]
  refine ⟨hq, ?_⟩
  filter_upwards [e.eventuallyEq_nhds] with z he
  rw [profile, ← Coord.pullback_comp ((h.nice (p := rev a t z)).cd.differentiableAt (by decide))
    ((cd_rev (h.rot_smooth _)).differentiableAt (by decide)), Coord.pullback]
  rw [he.jacmat_eq, he.eq_of_nhds, jacmat_id]
  simp [pull]

end

local notation "b₀" => Budget.base
variable [Scene] [Pace]

omit [Pace] in
lemma stable (h : tol ≺ 1) (g : Hy Rep)
    (hg : ∀ p : Hy (V 4), Ev (p ∈ tube) → pair 2 tol g bg p p) :
    ∃ B : ℝ, Ev (∀ p ∈ tube, TwoJet.Stable B g p) := by
  obtain ⟨B, _, hb⟩ := uniformizeBound (· ∈ tube) (jnorm 2 g) (fun _ => 1)
    (fun p hp => Budget.bound_base.mp (hg p hp).left.bound)
  have hdet (p : Hy (V 4)) (hp : Ev (p ∈ tube)) : 1 ≲ (g p).det := by
    obtain ⟨x, _, hx⟩ := near_bg hp
      ((Budget.bound_base.mp (hg p hp).val).trans_strict h)
    have hd := abs_pos.mpr (sliced_bg x).det_ne
    have hh := ((continuous_id.matrix_det.abs.tendsto (bg x)).comp hx.tendsto).eventually
      (le_mem_nhds (half_lt_self hd))
    refine ⟨_, inv_pos.mpr (half_pos hd), ?_⟩
    filter_upwards [hh] with i hi
    rwa [abs_one, le_inv_mul_iff₀ (half_pos hd), mul_one]
  obtain ⟨C, _, hc⟩ := uniformizeBound (· ∈ tube) (fun _ => 1) (fun p => (g p).det) hdet
  refine ⟨max B C, ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_⟩
  simp only [abs_one, mul_one] at hb hc
  filter_upwards [hp, hb, hc, (hg p hp).left.cd] with i hp hb hc hd
  exact ⟨by simpa using hd,
    (jnorm_mono (by decide : 1 ≤ 2)).trans
      (((le_abs_self _).trans (hb p hp)).trans (le_max_left ..)),
    (hc p hp).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))⟩

/-- Intermediate levels `s` (for detecting a first jet) and `r` (to
locate a zeroth jet at the same point). -/
structure Lamp (u s r : Hy ℝ) (l : Hy Comparison.Levels) : Prop where
  gap : s ≺ (√M * u ^ (-2.3 : ℝ)) * u ^ (1.2 : ℝ)
  positive : Ev (0 < (√M * u ^ (-2.3 : ℝ)) * u ^ (1.2 : ℝ))
  pos : Ev (0 < s)
  width : Ev (u ^ (1.2 : ℝ) ∈ Ioc 0 1)
  radius : Ev (r ∈ Ioc 0 (u ^ (1.2 : ℝ) / 2))
  tiny : r * tol ≺ s
  zeroth : l.l ≺ r * s
  first : l.b ≺ s
  upper : tol ≺ l.u
  up : Ev (0 < l.u)

variable {u s r : Hy ℝ} {a : Hy Setup} {l : Hy Comparison.Levels}

lemma find [GeoCurveTheory] [CurvatureAPI] (h : Arena u a) (w : Lamp u s r l) :
    Ev (∃ p, Spot p ∧
      r * s ≤ jnorm 0 (a.g - shifted a) p ∧ s ≤ jnorm 1 (a.g - shifted a) p) := by
  have hg (p : Hy (V 4)) (hp : Ev (p ∈ tube)) :=
    (h.pump hp).of_le (show 2 ≤ cost by unfold cost; omega)
  have hf (p : Hy (V 4)) (hp : Ev (p ∈ tube)) : pair 2 tol (shifted a) bg p p :=
    (h.revFit 0 hp).pull_bg.of_le (by unfold order; omega)
  obtain ⟨B, hB⟩ := stable h.tolerable _ hg
  obtain ⟨B', hB'⟩ := stable h.tolerable _ hf
  have he : Ev (∀ p ∈ tube, r * jnorm 2 (a.g - shifted a) p < s) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      absorb (.mul (.refl _) ((hg p hp).trans (hf p hp).symm).sub_jet.bound) w.tiny w.pos
  obtain ⟨C, hC⟩ := TwoJet.detect (max B B')
  have hgap := absorb (.mul_left (.const C) (.refl s)) w.gap w.positive
  filter_upwards [h.input, w.pos, w.width, w.radius, hgap, hB, hB', he]
    with _ hi hs hw hr hgap hb hb' he
  obtain ⟨p, i, j, k, n, hf⟩ := hi.bright
  have spot (x : V 4) (hx : x ∈ closedBall p (u ^ (1.2 : ℝ))) : Spot x := by
    obtain ⟨hd, ht, _⟩ := hf _ hx
    refine ⟨hd.trans (by norm_num), ?_, ht⟩
    rw [← sq_lt_sq₀ (rad_nonneg _) (by norm_num), rad_sq]
    exact lt_of_le_of_lt hd (by norm_num)
  obtain ⟨x, hx, hx₁, hx₀⟩ := hC a.g (shifted a) p _ _ s r hs hw hr hgap
    (fun x hx =>
      let hp := (spot x hx).tube
      ⟨stable_mono (hb x hp) (le_max_left ..), stable_mono (hb' x hp) (le_max_right ..),
        (he x hp).le⟩)
    ⟨i, j, k, n, fun x hx => by
      have hp := (spot x hx).tube
      rw [flat_shifted hi (hb' x hp)]
      simpa using (hf x hx).2.2⟩
  exact ⟨x, spot x hx, hx₀, hx₁⟩

theorem Arena.flash [GeoCurveTheory] [CurvatureAPI] (h : Arena u a) (w : Lamp u s r l) :
    ∃ t : Hy ℝ, Pointed u a t ∧
      Ev (Comparison.Profile Request.k early l (profile a t)) := by
  obtain ⟨p, hp⟩ := ev_exists.mp (find h w)
  let t : Hy ℝ := p 0
  let q : Hy (V 4) := rev a t p
  have h : Pointed u a t := ⟨h, hp.left.mono fun hh => hh.cut⟩
  refine ⟨t, h, ?_⟩
  have hq : Ev (q ∈ sheet ∧ Coord.pullback (rev a t) (profile a t) =ᶠ[𝓝 p] a.g) :=
    (h.scene.and hp.left).mono fun hh => back hh.1 hh.2
  have lower (k : ℕ) (hk : k ≤ order) (L S : Hy ℝ) (hl : L ≺ S) (hs : Ev (0 < S))
      (hd : Ev (S ≤ jnorm k (a.g - shifted a) p)) :
      Ev (L ≤ jnorm k (profile a t - bg) q) := by
    have hm : Ev (q ∈ tube) :=
      (h.scene.and hq.left).mono fun hh => (hh.1.sheet hh.2).1
    have hc := (h.at_profile hm).of_le hk
    let Y : Hy ℝ := jnorm k (profile a t - bg) q
    have hy : pair k Y (profile a t) bg q q :=
      PairAt.mk_same hc.left hc.right ⟨hc.sub_jet.cd, .refl _⟩
    have hf := (h.revFit t (hp.left.mono fun hh => hh.tube)).centered.of_le (Nat.succ_le_succ hk)
    have hb : pair k Y a.g (shifted a) p p :=
      (hf.pair hy).congr (hq.right.mono fun he => he.symm)
        (.of_forall (EventuallyEq.of_eq (rev_bg _ _).symm))
    have hsy : S ≲[b₀] Y := .trans (.of_le (hs.mono le_of_lt) hd) hb.sub_jet.bound
    refine ((hl.trans_bound (Budget.bound_base.mp hsy)).lt).mono fun hi => (le_abs_self _).trans ?_
    exact hi.le.trans (abs_of_nonneg (jnorm_nonneg ..)).le
  have hzero := lower 0 (by unfold order; omega) _ _ w.zeroth
    ((w.radius.and w.pos).mono fun h => mul_pos h.1.1 h.2) hp.right.left
  have hone := lower 1 (by unfold order; omega) _ _ w.first w.pos hp.right.right
  have upper : Ev (∀ p ∈ earlySlab early,
      ContDiffAt ℝ (↑(Request.k + 10 : ℕ)) (profile a t) p ∧
        jnorm (Request.k + 10) (profile a t - bg) p ≤ l.u) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have he := (h.at_profile hp.left).of_le (show Request.k + 10 ≤ order by unfold order; omega)
    exact he.left.cd.and ((absorb he.sub_jet.bound w.upper w.up).mono le_of_lt)
  have core : Ev (rad (sp q) < 2/3) := (h.scene.and hp.left).mono fun hh =>
    lt_of_eq_of_lt (rad_rev (hh.1.rot _)) hh.2.core
  filter_upwards [hq.left, hzero, hone, upper, core] with i hq hzero hone hu hr
  exact ⟨fun p hp => (hu p hp).1, fun p hp => (hu p hp).2, q, hq, hr, hzero, hone⟩

structure Scales (u s r : Hy ℝ) (l : Hy Comparison.Levels) : Prop extends Buffer where
  interval : Ev (r2/8 ∈ Ioc 0 (Scale.tol Request.k))
  error' : err ≺ l.e
  small : Ev (0 < l.e)
  lamp : Lamp u s r l
  ready (δ C : ℝ) : 0 < δ → 0 < C → Ev (∀ R : Scale,
    R.T₀ = early → R.m = m →
    R.T ∈ Icc (fullT/2) (2 * fullT) → R.E ∈ Icc (M * h) (M * u ^ (-0.4 : ℝ)) →
    Comparison.Ready R Request.k δ C l)

/-- Numerical conditions sufficient for the cut. -/
theorem win [GeoCurveTheory] [CurvatureAPI] [SurfaceAPI] [Lor.PathTheory]
    [Lor.LimitAPI] [InitialAPI] [Wall.FGAPI] [Charge.API] [Sweep.PaneAPI] [Sweep.Gloss]
    (hs : Scales u s r l) (hi : Ev (Input u a)) :
    Ev (∃ c : Cut, c.Success u a) := by
  obtain ⟨δ, C, hδ, hC, hc⟩ := Comparison.sync Request.k
  obtain ⟨t, ht, hp⟩ := Arena.flash ⟨hs.toBuffer, hi⟩ hs.lamp
  filter_upwards [ht.scene, hp, ht.attach l.e hs.error' hs.small, hs.ready δ C hδ hC, hs.interval]
    with i ht hp ha hr he
  refine ⟨shoot a t, ht.cut, fun y hy => ⟨(ha y hy).slice, (ha y hy).start⟩, ?_, ?_⟩
  · intro y ref T hy hm hd hT hE
    have hy := ha y hy
    obtain ⟨hg, hz⟩ :=
      hc (hr ((shoot a t).scale y ref T) rfl rfl hT hE) hp hm (hd.trans hy.data) hy.frame
    exact ⟨hg, fun z hv => (ha z hv).data.symm ▸ hz _ (ha z hv).frame⟩
  · intro y ref T hy hm hd
    have hy := ha y hy
    have hT : 0 ≤ closeTime a t + r2/8 := by linarith only [ht.room, ht.big, r2_pos]
    exact ⟨_, he, hy.through.chart hT hm (hd.trans hy.data), hy.near, hy.seam⟩

end Flash

/-! ## Scales -/

namespace Powers
open scoped Ultra.Auction
attribute [local price_def] Years.gam

variable [Request] [Design] [Scene] [thin : Sparse]
include thin

def levels [UIdx] (u : ℝ) : Comparison.Levels where
  e := m ^ (0.005 : ℝ)
  u := √M * d ^ (-(S 580 : ℝ))
  l := √M * d ^ (S 570 : ℝ)
  b := √M * u ^ (-0.9 : ℝ)

variable {B : ℝ} (hB : 1 ≤ B)
include hB

attribute [local price_def] tol err

lemma bulbs : Lamp (d ^ B) (√M / d ^ B) (d ^ (S 560 : ℝ)) (levels (d ^ B)) := by
  constructor
  all_goals
    try simp only [Set.mem_Ioc, levels]
    price [hB]

lemma duration [Pace]
    (hs : Ev (M * (d ^ B) ^ (-0.7 : ℝ) ≤ sigma ∧ sigma ≤ M * (d ^ B) ^ (-1.3 : ℝ))) :
    Ev ((d ^ B) ^ (1.4 : ℝ) / M ≤ early ∧
      early + 4 ≤ fullT / 2 ∧ 2 * fullT ≤ (d ^ B) ^ (0.6 : ℝ) / M) := by
  have hn : Ev (1 ≤ (1 - gam) * (-Real.log m)) := by price []
  have lo : Ev ((d ^ B) ^ (1.31 : ℝ) / M ≤ fullT) := by
    unfold fullT
    suffices ∀ n : Hy ℝ, Ev (1 ≤ n) → Ev ((d ^ B) ^ (1.31 : ℝ) / M ≤ n / sigma)
      from this _ hn
    intro n hn
    price [hB, hs, hn]
  refine ev_and.mpr ⟨?_, ev_and.mpr ⟨?_, ?_⟩⟩
  · unfold early; price [hB, lo]
  · unfold early; price [hB, lo]
  · unfold fullT; price [hB, hs]

section Compute

variable {R : Hy Scale}
variable (he : Ev (M * h ≤ R.E ∧ R.E ≤ M * (d ^ B) ^ (-0.4 : ℝ)))
include he

local notation "η" => Scale.tol Request.k

attribute [local price_def] Scale.tol

omit hB in
lemma tiny : Ev (0 < R.E ∧ R.E ≤ η) := by price [he]

omit he hB thin [Scene] in
lemma precise : gam ≤ η ∧ η ≤ 1 := by price []

lemma clocks (t : Hy ℝ)
    (ht : Ev ((d ^ B) ^ (1.4 : ℝ) / M ≤ t ∧ t ≤ (d ^ B) ^ (0.6 : ℝ) / M)) :
    Ev (R.KeepsTime Request.k t) := by
  have lo : Ev (R.E ^ (-1 + gam) ≤ t) := by price [hB, he, ht]
  have hi : Ev (t ≤ R.E ^ (-1 - gam)) := by price [hB, he, ht]
  have lt : Ev (R.E * t ≤ η) := by price [hB, he, ht]
  filter_upwards [tiny he, lo, hi, lt] with _ ⟨he₁, he₂⟩ x y z
  refine ⟨le_trans ?_ x, le_trans y ?_, z⟩ <;>
    apply Real.rpow_le_rpow_of_exponent_ge he₁ (he₂.trans precise.2) <;>
    gcongr <;> exact precise.1

local notation "v" => levels (d ^ B)

omit hB in
lemma accurate :
    Ev (R.E ^ (1/2 + η) ≤ (v).l / 2 ∧ 2 * (v).u ≤ R.E ^ (1/2 - η)) := by
  have lo : Ev (R.E ^ (1/2 + gam) ≤ (v).l / 2) := by
    simp only [levels]
    price [he]
  have hi : Ev (2 * (v).u ≤ R.E ^ (1/2 - gam)) := by
    simp only [levels]
    price [he]
  filter_upwards [tiny he, lo, hi] with _ ⟨he₁, he₂⟩ x y
  refine ⟨le_trans ?_ x, le_trans y ?_⟩ <;>
    apply Real.rpow_le_rpow_of_exponent_ge he₁ (he₂.trans precise.2) <;>
    gcongr <;> exact precise.1

omit hB in
lemma error (C : ℝ) :
    Ev (m ≤ R.E ^ Request.k ∧ C * (4 * (v).e) ≤ R.E ^ Request.k) := by
  have hk : Request.k ≤ c 3 := by price []
  have hh : Ev (m ≤ R.E ^ c 3 ∧ C * (4 * (v).e) ≤ R.E ^ c 3) := by
    simp only [levels]
    price [he]
  filter_upwards [tiny he, hh] with _ ⟨he₁, he₂⟩ ⟨h₁, h₂⟩
  have hl := pow_le_pow_of_le_one he₁.le (he₂.trans precise.2) hk
  exact ⟨h₁.trans hl, h₂.trans hl⟩

omit hB he in
lemma crude {δ : ℝ} (hδ : 0 < δ) :
    Ev (0 < (v).e ∧ 4 * (v).e ≤ (v).l ∧ 4 * (v).e ≤ (v).b ∧
      4 * (v).e ≤ (v).u ∧ 2 * (v).u ≤ δ) := by
  simp only [levels]
  price [hδ]

local notation "floorT" => (d ^ B) ^ (1.4 : ℝ) / M
local notation "capT" => (d ^ B) ^ (0.6 : ℝ) / M

omit he hB in
lemma floor_ge : Ev (20 ≤ floorT) := by price []

lemma ready (δ C : ℝ) (hδ : 0 < δ)
    (hm : Ev (R.m = m))
    (ht : Ev (floorT ≤ R.T₀ ∧ R.T₀ + 4 ≤ R.T ∧ R.T ≤ capT)) :
    Ev (Comparison.Ready R Request.k δ C v) := by
  have c₀ := clocks hB he R.T₀ (ht.mono fun h =>
    ⟨h.1, ((le_add_of_nonneg_right (by norm_num)).trans h.2.1).trans h.2.2⟩)
  have c₁ := clocks hB he R.T (ht.mono fun h =>
    ⟨h.1.trans ((le_add_of_nonneg_right (by norm_num)).trans h.2.1), h.2.2⟩)
  have gap : Ev ((Request.k : ℝ) ≤ R.T₀ * ((v).b / 2)^2) := by
    simp only [levels]
    price [hB, ht]
  have rev : Ev (R.E * (-Real.log m) ≤ 1) := by price [he]
  filter_upwards [tiny he, floor_ge (B := B), ht, hm, c₀, c₁, error he C, crude (B := B) hδ,
      accurate he, gap, rev]
    with _ ⟨hp, hs⟩ hf ⟨ht, hl, _⟩ hm c₀ c₁ ⟨hty, her⟩ ⟨he, h₁, h₂, h₃, h₄⟩ ⟨lo, hi⟩ hg hv
  exact ⟨hp, hs, hf.trans ht, hl, c₀, c₁, hm.symm ▸ m_pos, hm.symm ▸ hty, hm.symm ▸ hv,
    he, h₁, h₂, h₃, h₄, her, lo, hi, hg⟩

end Compute

attribute [local price_def] r2 Scale.tol

omit hB in
lemma buffer [Pace] (hr : Ev (20 ≤ early)) : Buffer := by
  constructor
  · exact hr
  · have hg : gam ≤ 1 := precise.1.trans precise.2
    filter_upwards [hr] with _ he
    unfold early at he ⊢
    have hT : 0 ≤ fullT := by
      by_contra! hn
      linarith only [mul_neg_of_pos_of_neg gam_pos hn, he]
    linarith only [mul_le_mul_of_nonneg_right hg hT, hT]
  all_goals price []

lemma scales [Pace] {a : Hy Setup} (hi : Ev (Input (d ^ B) a)) :
    Scales (d ^ B) (√M / d ^ B) (d ^ (S 560 : ℝ)) (levels (d ^ B)) := by
  have t := duration hB (hi.mono fun g => g.slow)
  constructor
  · exact buffer (((floor_ge (B := B)).and t).mono fun h => h.1.trans h.2.1)
  · simp only [mem_Ioc]; price []
  · simp only [levels]; price []
  · simp only [levels]; price []
  · exact bulbs hB
  · intro δ C hδ _
    rw [ev_forall]
    intro R
    apply ev_imp.mpr; intro h₀
    apply ev_imp.mpr; intro hm
    apply ev_imp.mpr; intro ht
    apply ev_imp.mpr; intro he
    apply ready hB he δ C hδ hm
    filter_upwards [h₀, ht, t] with _ e ht t
    rw [e]
    exact ⟨t.1, t.2.1.trans ht.1, ht.2.trans t.2.2⟩
end Powers

public theorem camera [Request] [Design] [Scene] [Pace] [Sparse] [GeoCurveTheory]
    [CurvatureAPI] [SurfaceAPI] [Lor.PathTheory] [Lor.LimitAPI] [InitialAPI] [Wall.FGAPI]
    [Charge.API] [Sweep.PaneAPI] [Sweep.Gloss] : API where
  choose _ hB := ev_forall.mpr fun _ => ev_imp.mpr fun hi => win (Powers.scales hB hi) hi

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Camera.camera

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera
