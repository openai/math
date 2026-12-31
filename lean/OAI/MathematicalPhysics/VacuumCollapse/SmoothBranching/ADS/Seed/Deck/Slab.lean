module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APISlab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Compact slab coordinate geometry

Implementation of `SlabAPI`; see the API file for the maps and their domains.
Sections through “Gate clip” verify all chart, scale and geometric-region
claims except the differential formulas and metric identities. Two useful
calculations there are:

* `horizontal`: under the native inversion, time minus cap time equals a
  positive factor times height above ground.
* `secant`: displacement from the peel ring in the radial coordinate is
  solved out in terms of time since peel and phase. In particular we need
  no differentiation of a radial inverse at a limiting slab parameter to
  certify the uniform slant bounds.

We verify metric identities by evaluating bilinear forms. In particular:

* The Vaidya formula from the end chart splits into angular, radial and mass
  identities; see `end_vaidya`, also valid beyond scri.
* For spatial positivity it suffices to check a radial margin: the negative
  part of the Vaidya coefficient is of order at most ε³, whereas the
  spacelike graph bound has room of order ε².
* In `gate_lim` we raise the gate covector explicitly in the base chart.
  This cancels the null-leading terms exactly even with the mass correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck.Slab

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix KArith RealLinear

open _root_.Set _root_.Filter _root_.Matrix
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed
sb_fix_matrix

variable {D : Deck} (hD : D.Good) {x : V 4}

lemma compact : IsCompact slab := by
  have e : slab = (fun p : ℝ × V 3 => tx p.1 p.2) '' (Icc 0 0.25 ×ˢ {x | rad x ≤ 0.29}) := by
    ext x
    constructor
    · intro h; exact ⟨(x 0, sp x), h, tx_sp _⟩
    · rintro ⟨y, h, rfl⟩
      simpa only [slab, mem_ofPred, tx_zero, R, sp_tx]
  rw [e]
  exact (isCompact_Icc.prod (isCompact_rad_le _)).image (continuous_fst.tx continuous_snd)

lemma mono_label : StrictMonoOn label (Ioi (-4)) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left
    (div_lt_div_of_pos_left (by karith : (0:ℝ) < 2)
      (show 0 < 4 + x by rlinear [hx]) (by karith [hxy])) _

public lemma nn (x : V 4) : 0 ≤ R x := rad_nonneg _

public lemma cR : Continuous R := continuous_rad.comp continuous_sp

public lemma cdR (h : 0 < R x) : ContDiffAt ℝ ∞ R x :=
  (contDiffAt_rad (rad_pos_iff.mp h)).comp x contDiff_sp.contDiffAt

lemma cdR2 : ContDiff ℝ ∞ (fun x => R x ^ 2) := contDiff_sq_rad.comp contDiff_sp

lemma chart {n : ℕ} {f g : V n → V n} {x}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hf' : g ∘ f =ᶠ[𝓝 x] id) (hg' : f ∘ g =ᶠ[𝓝 (f x)] id) :
    ChartAt f g x := by
  refine ⟨hf, hg, hf', hg', ?_⟩
  have e := (jacmat_comp (hg.differentiableAt (by decide)) (hf.differentiableAt (by decide))).symm
  rw [hf'.jacmat_eq, jacmat_id] at e
  have d := congrArg det e
  rw [det_mul, det_one] at d
  exact (mul_ne_zero_iff.mp (d ▸ one_ne_zero)).2

/-! ### Slab foliation -/

include hD

lemma cap_lim : D.cap ∈ Ico 1.99 2 := by unfold cap; rlinear [hD.delta]

public lemma a_lim : D.a ∈ Ioo (1/6) 0.167 := by
  unfold a
  rw [← one_div]
  have h := cap_lim hD
  have p : 0 < 4 + D.cap := by rlinear [h]
  exact ⟨(lt_div_iff₀ p).mpr (by karith [h.2]), (div_lt_iff₀ p).mpr (by karith [h.1])⟩

lemma a_pos : 0 < D.a := by rlinear [a_lim hD]

omit hD in
public lemma root_sq (r b : ℝ) : √(r^2+b^2) ^ 2 = r^2+b^2 := Real.sq_sqrt (by positivity)

omit hD in
public lemma root_abs (r b : ℝ) : |r| ≤ √(r^2+b^2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by karith [sq_nonneg b])

omit hD in
public lemma root_low (r b : ℝ) : b ≤ √(r^2+b^2) := by rw [add_comm]; rlinear [root_abs b r]

omit hD in
public lemma root_hi {b : ℝ} (hb : 0 < b) (r : ℝ) : √(r^2+b^2) ≤ |r|+b :=
  Real.sqrt_le_iff.mpr ⟨by rlinear [hb], by karith [sq_abs r, hb * abs_nonneg r]⟩

lemma lapse_lim (r : ℝ) : D.lapse r ∈ Ioo 0.6 1.4 := by
  unfold lapse top bottom
  rlinear [hD.eps, a_lim hD, root_abs r D.ε, root_hi hD.eps.1 r,
    root_abs r D.a, root_hi (a_pos hD) r]

lemma lapse_pos (r : ℝ) : 0 < D.lapse r := by rlinear [lapse_lim hD r]

lemma slab_iff (x) :
    x ∈ slab ↔ D.T x ∈ Icc (D.bottom (R x)) (D.top (R x)) ∧ R x ≤ 0.29 := by
  simp only [slab, mem_ofPred, mem_Icc, T]
  have h := lapse_pos hD (R x)
  rw [← mul_le_mul_iff_right₀ h (b := (0 : ℝ)), ← mul_le_mul_iff_right₀ h (b := x 0)]
  have e : D.lapse (R x) * 0.25 = D.top (R x) - D.bottom (R x) := by unfold lapse; karith
  rlinear [e]

lemma cdBot : ContDiff ℝ ∞ (fun x => D.bottom (R x)) :=
  contDiff_const.sub ((cdR2.add contDiff_const).sqrt fun _ =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (a_pos hD) 2)).ne')

lemma cdTop : ContDiff ℝ ∞ (fun x => D.top (R x)) :=
  contDiff_const.sub ((cdR2.add contDiff_const).sqrt fun _ =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hD.eps.1 2)).ne')

lemma cdLap : ContDiff ℝ ∞ (fun x => D.lapse (R x)) :=
  contDiff_const.mul ((cdTop hD).sub (cdBot hD))

lemma cdT : ContDiff ℝ ∞ D.T :=
  (cdBot hD).add ((cdLap hD).mul (contDiff_apply ℝ ℝ 0))

lemma cdUB : ContDiff ℝ ∞ D.unBase :=
  (((contDiff_apply ℝ ℝ 0).sub (cdBot hD)).div (cdLap hD)
    fun _ => (lapse_pos hD _).ne').tx contDiff_sp

lemma bu (y : V 4) : D.base (D.unBase y) = y := by
  have hR : R (D.unBase y) = R y := by simp [unBase, R]
  rw [base, T, hR, unBase, tx_zero, sp_tx,
    mul_div_cancel₀ _ (lapse_pos hD _).ne', add_sub_cancel, tx_sp]

lemma ub (x : V 4) : D.unBase (D.base x) = x := by
  have hR : R (D.base x) = R x := by simp [base, R]
  rw [unBase, hR, base, tx_zero, sp_tx, T,
    add_sub_cancel_left, mul_div_cancel_left₀ _ (lapse_pos hD _).ne', tx_sp]

lemma base_chart (x) : ChartAt D.base D.unBase x :=
  chart ((cdT hD).tx contDiff_sp).contDiffAt (cdUB hD).contDiffAt
    (.of_forall (ub hD)) (.of_forall (bu hD))

lemma T_unBase (y : V 4) : D.T (D.unBase y) = y 0 :=
  congrFun (bu hD y) 0

lemma slope_lim (hx : x ∈ slab) : D.slope x ∈ Icc (-1 + D.ε ^ 2) 0 := by
  have hr := nn x
  have aux (b : ℝ) (hb : b ∈ Icc D.ε 0.167) :
      R x / √(R x^2 + b^2) ∈ Icc 0 (1 - D.ε^2) := by
    set s := √(R x^2 + b^2)
    have bp : 0 < b := by rlinear [hb, hD.eps]
    have sp : 0 < s := bp.trans_le (root_low _ _)
    have su : s + R x ≤ 1 := by rlinear [root_hi bp (R x), hr, hx.2, hb]
    have sl : R x ≤ s := by rlinear [root_abs (R x) b]
    have e : D.ε^2 ≤ s - R x := by
      karith [root_sq (R x) b, pow_le_pow_left₀ hD.eps.1.le hb.1 2, su * sl]
    refine ⟨div_nonneg hr sp.le, (div_le_iff₀ sp).mpr ?_⟩
    have s1 : s ≤ 1 := by rlinear [su, hr]
    karith [e, s1 * sq_nonneg D.ε]
  have a := aux D.a (by rlinear [hD.eps, a_lim hD])
  have b := aux D.ε (by rlinear [hD.eps])
  have z := hx.1
  simp only [slope]
  exact ⟨by karith [z.2 * a.2, z.1 * b.2], by karith [z.2 * a.1, z.1 * b.1]⟩

/-! ### Conformal scale -/

lemma cdO : ContDiff ℝ ∞ D.omg :=
  (((cdT hD).pow 2).sub cdR2).div_const _

omit hD in
lemma small (h : D.omg x ≤ 0.01) : D.factor x = 1 := by
  rw [factor, Real.smoothTransition.zero_of_nonpos (by rlinear [h]), zero_mul, add_zero]

omit hD in
lemma large (h : 0.02 ≤ D.omg x) : D.defining x = 1 := by
  rw [defining, factor, Real.smoothTransition.one_of_one_le (by rlinear [h]), one_mul,
    add_sub_cancel, inv_mul_cancel₀ (by rlinear [h])]

omit hD in
lemma factor_pos (D : Deck) (x) : 0 < D.factor x := by
  by_cases h : D.omg x ≤ 0.01
  · rw [small h]; exact one_pos
  unfold factor
  let t := Real.smoothTransition (100 * D.omg x - 1)
  have a : 0 ≤ t := Real.smoothTransition.nonneg _
  have b : t ≤ 1 := Real.smoothTransition.le_one _
  have v : 0 < (D.omg x)⁻¹ := inv_pos.mpr (by rlinear [h])
  rcases a.eq_or_lt with e|e
  · karith [e * ((D.omg x)⁻¹-1)]
  · karith [b, e * v]

lemma cdF : ContDiff ℝ ∞ D.factor := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have c := (cdO hD).contDiffAt (x := x)
  by_cases h : D.omg x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((c.continuousAt.eventually (gt_mem_nhds (show D.omg x < 0.01 by rlinear [h]))).mono
        fun _ he => small (le_of_lt he))
  · exact contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul c).sub contDiffAt_const)).mul ((c.inv h).sub contDiffAt_const))

lemma cdD : ContDiff ℝ ∞ D.defining :=
  (cdF hD).mul (cdO hD)

lemma dense (x) : x ∈ closure {y | D.defining y ≠ 0} := by
  suffices h : x ∈ closure {y | D.omg y ≠ 0} from closure_mono
    (show {y | D.omg y ≠ 0} ⊆ {y | D.defining y ≠ 0} from fun y hy =>
      mul_ne_zero (factor_pos D y).ne' hy) h
  by_cases hz : D.omg x = 0
  swap; · exact subset_closure hz
  rw [omg] at hz
  let a : ℝ := if D.T x < 0 then -1 else 1
  let f := fun s : ℝ => D.unBase (tx (D.T x + a*s) (sp x))
  have c : Continuous f := (cdUB hD).continuous.comp
    ((continuous_const.add (continuous_const.mul continuous_id')).tx continuous_const)
  have e : f 0 = x := by unfold f; rw [mul_zero, add_zero]; exact ub hD x
  have t : Tendsto f (𝓝[>] 0) (𝓝 x) := e ▸ c.continuousWithinAt
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hR : R (f s) = R x := by simp [f, unBase, R]
  change D.omg (f s) ≠ 0
  rw [omg, hR, T_unBase hD, tx_zero]
  unfold a
  split_ifs with h <;> karith [hz, hs * hs, h * hs]

/-! ### Native inversion -/

def den (y : V 4) := (y 0 + 4)^2 - R y^2

omit hD in
lemma cdDen : ContDiff ℝ ∞ den :=
  (((contDiff_apply ℝ ℝ 0).add contDiff_const).pow 2).sub cdR2

omit hD in
lemma den_native (ho : D.omg x ≠ 0) :
    den (D.native x) = 2 / D.omg x := by
  have r : R (D.native x) ^ 2 = ((D.omg x)⁻¹)^2 * R x^2 := by
    simp [R, native, rad_smul, mul_pow]
  rw [den, r, native, tx_zero, sub_add_cancel]
  field_simp
  rw [omg]
  karith

omit hD in
lemma den_ne (ho : D.omg x ≠ 0) : den (D.native x) ≠ 0 := by
  rw [den_native ho]; exact div_ne_zero (by karith) ho

omit hD in
lemma unNative_eq (D : Deck) (y) :
    D.unNative y = D.unBase
      (tx (-(y 0 + 4) * (2 / den y)) ((2 / den y) • sp y)) := rfl

lemma un_n (ho : D.omg x ≠ 0) : D.unNative (D.native x) = x := by
  rw [unNative_eq, den_native ho,
    show 2 / (2 / D.omg x) = D.omg x by field_simp,
    native, tx_zero, sp_tx, sub_add_cancel, neg_div, neg_neg,
    div_mul_cancel₀ _ ho, smul_inv_smul₀ ho]
  exact ub hD _

lemma omg_un {y} (ho : den y ≠ 0) : D.omg (D.unNative y) = 2 / den y := by
  have r : R (D.unNative y)^2 = (2 / den y)^2 * R y^2 := by
    simp [R, unNative_eq, unBase, rad_smul, mul_pow]
  rw [omg, r, unNative_eq, T_unBase hD, tx_zero]
  field_simp
  unfold den
  karith

lemma n_un {y} (ho : den y ≠ 0) : D.native (D.unNative y) = y := by
  have h : 2 / den y ≠ 0 := div_ne_zero (by karith) ho
  rw [native, omg_un hD ho, unNative_eq, T_unBase hD, tx_zero,
    neg_mul, neg_neg, mul_div_cancel_right₀ _ h, add_sub_cancel_right,
    unBase, sp_tx, sp_tx, inv_smul_smul₀ h, tx_sp]

lemma cdUn {y} (ho : den y ≠ 0) : ContDiffAt ℝ ∞ D.unNative y := by
  have o : ContDiffAt ℝ ∞ (fun y => 2 / den y) y :=
    contDiffAt_const.div cdDen.contDiffAt ho
  exact (cdUB hD).contDiffAt.comp y
    (((((contDiff_apply ℝ ℝ 0).contDiffAt.add contDiffAt_const).neg).mul o).tx
      (o.smul contDiff_sp.contDiffAt))

lemma native_chart (ho : D.omg x ≠ 0) : ChartAt D.native D.unNative x := by
  have c := (cdO hD).contDiffAt (x := x)
  refine chart
    ((((cdT hD).contDiffAt.neg.div c ho).sub contDiffAt_const).tx
      ((c.inv ho).smul contDiff_sp.contDiffAt)) (cdUn hD (den_ne ho)) ?_ ?_
  · filter_upwards [c.continuousAt.eventually_ne ho] with y hy using un_n hD hy
  · filter_upwards [cdDen.continuous.continuousAt.eventually_ne (den_ne ho)] with y hy using n_un hD hy

omit hD

lemma pq (D : Deck) (x) : D.omg x = 2 * D.p x * D.q x := by
  unfold omg p q; karith

public lemma R_native (ho : 0 < D.omg x) : R (D.native x) = R x / D.omg x := by
  rw [R, native, sp_tx, rad_smul, abs_of_pos (inv_pos.mpr ho), ← R]
  karith

lemma p_pos (hx : D.Physical x) : 0 < D.p x := by
  unfold p; karith [nn x, hx.1]

lemma ret_eq (hx : D.Physical x) : D.ret x = D.native x 0 - R (D.native x) := by
  rw [R_native hx.2, ret, native, tx_zero]
  field_simp [(p_pos hx).ne', hx.2.ne']
  unfold omg p; karith

lemma label_ret (hp : 0 < D.p x) : D.ret x > -4 ∧ label (D.ret x) = D.phase x := by
  unfold ret label
  rw [add_sub_cancel, div_inv_eq_mul]
  exact ⟨by karith [inv_pos.mpr hp], by unfold p phase; karith⟩

/-! ### Port chart -/

@[expose] public def image : Set (V 4) :=
  {z | 0 < R z ∧ 0 < 4 + z 0 ∧ 0 < 2 + (4 + z 0) * Align.v z}

lemma open_image : IsOpen image :=
  have c := continuous_const (y := (4:ℝ)) |>.add
    (show Continuous (fun z : V 4 => z 0) from continuous_apply _)
  (isOpen_lt continuous_const cR).inter ((isOpen_lt continuous_const c).inter
    (isOpen_lt continuous_const (continuous_const.add (c.mul Align.continuous_v))))

lemma harbor_mem {z} (hz : z ∈ harbor 2) : z ∈ image := by
  have e : 1 + Align.v z = R z := Align.one_add_v z
  have p : 0 < 4 + z 0 := by rlinear [hz.1]
  exact ⟨by rlinear [e, hz.2], p, by karith [p * hz.2.1, hz.1.2]⟩

lemma port_v (hx : x ∈ D.domain) : Align.v (D.port x) = D.depth x := by
  rw [Align.v, port, sp_tx, rad_smul, abs_of_pos (by karith [hx.2.2]),
    rad_dir (rad_pos_iff.mp hx.1), mul_one, add_sub_cancel_left]

lemma port_dir (hx : x ∈ D.domain) : dir (sp (D.port x)) = dir (sp x) := by
  rw [port, sp_tx, dir_smul (by karith [hx.2.2]), dir_dir]

lemma port_t (D : Deck) (x) : 4 + D.port x 0 = (D.p x)⁻¹ := by
  rw [port, tx_zero, ret, add_sub_cancel]

lemma port_two (hx : x ∈ D.domain) :
    2 + (4 + D.port x 0) * Align.v (D.port x) = 2 * D.p x / R x := by
  rw [port_t, port_v hx, depth, pq]
  field_simp [hx.1.ne', hx.2.1.ne']
  unfold p q
  karith

lemma port_mem (hx : x ∈ D.domain) : D.port x ∈ image := by
  refine ⟨?_, port_t D x ▸ inv_pos.mpr hx.2.1, ?_⟩
  · rw [R, ← Align.one_add_v, port_v hx]
    karith [hx.2.2]
  · rw [port_two hx]
    exact div_pos (by karith [hx.2.1]) hx.1

include hD

lemma cdP (h : 0 < R x) : ContDiffAt ℝ ∞ D.p x :=
  ((cdR h).sub (cdT hD).contDiffAt).div_const _

lemma cdDepth (h : 0 < R x) : ContDiffAt ℝ ∞ D.depth x :=
  (cdO hD).contDiffAt.div (cdR h) h.ne'

lemma open_domain : IsOpen D.domain := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [cR.continuousAt.eventually (lt_mem_nhds hx.1),
    (cdP hD hx.1).continuousAt.eventually (lt_mem_nhds hx.2.1),
    (cdDepth hD hx.1).continuousAt.eventually (lt_mem_nhds hx.2.2)]
    with y hr hp hd using ⟨hr, hp, hd⟩

lemma dock_port (hx : x ∈ D.domain) : D.dock (D.port x) = x := by
  have e : D.depth x / (2 * D.p x / R x) = D.q x := by
    rw [depth, pq]
    field_simp [hx.1.ne', hx.2.1.ne']
  rw [dock, port_two hx, port_v hx, port_t, inv_inv, port_dir hx, e]
  rw [show -D.p x - D.q x = D.T x by unfold p q; karith,
    show D.p x - D.q x = R x by unfold p q; karith, R, rad_smul_dir]
  exact ub hD _

public lemma port_dock {z} (hz : z ∈ image) :
    D.dock z ∈ D.domain ∧ D.port (D.dock z) = z := by
  let x := D.dock z
  let w := 4 + z 0
  let d := 2 + w * Align.v z
  let p' := w⁻¹
  let q' := Align.v z / d
  have hw : 0 < w := hz.2.1
  have hd : 0 < d := hz.2.2
  have hp' : 0 < p' := inv_pos.mpr hw
  have eq : p' - q' = 2 * p' / d := by
    unfold p' q'
    field_simp
    unfold d; karith
  have hr : 0 < p' - q' := eq ▸ div_pos (by karith [hp']) hd
  have T' : D.T x = -p' - q' := T_unBase hD _ |>.trans (tx_zero ..)
  have s : sp x = (p'-q') • dir (sp z) := by simp [x, dock, unBase, p', q', w, d]
  have r : R x = p' - q' := by
    rw [R, s, rad_smul, abs_of_pos hr, rad_dir (rad_pos_iff.mp hz.1), mul_one]
  have px : D.p x = p' := by rw [p, r, T']; karith
  have qx : D.q x = q' := by rw [q, r, T']; karith
  have v : D.depth x = Align.v z := by
    rw [depth, pq, px, qx, r, eq]
    unfold q'
    field_simp
  change x ∈ D.domain ∧ D.port x = z
  constructor
  · refine ⟨r ▸ hr, px ▸ hp', ?_⟩
    rw [v]
    have : 1 + Align.v z = R z := Align.one_add_v z
    karith [this, hz.1]
  · have u : D.ret x = z 0 := by
      rw [ret, px]; unfold p' w; rw [inv_inv, add_sub_cancel_left]
    rw [port, u, v, s, dir_smul hr, dir_dir, Align.one_add_v, rad_smul_dir, tx_sp]

omit hD in
lemma cdDir (hr : 0 < R x) : ContDiffAt ℝ ∞ (fun x : V 4 => dir (sp x)) x :=
  (contDiffAt_dir (rad_pos_iff.mp hr)).comp x contDiff_sp.contDiffAt

lemma cdDock {z} (hz : z ∈ image) : ContDiffAt ℝ ∞ D.dock z := by
  have w : ContDiffAt ℝ ∞ (fun z : V 4 => 4 + z 0) z :=
    contDiffAt_const.add (contDiff_apply ℝ ℝ 0).contDiffAt
  have v : ContDiffAt ℝ ∞ Align.v z := (cdR hz.1).sub contDiffAt_const
  have p := w.inv hz.2.1.ne'
  have q := v.div (contDiffAt_const.add (w.mul v)) hz.2.2.ne'
  exact (cdUB hD).contDiffAt.comp z
    ((p.neg.sub q).tx ((p.sub q).smul (cdDir hz.1)))

lemma port_chart (hx : x ∈ D.domain) : ChartAt D.port D.dock x := by
  refine chart ?_ (cdDock hD (port_mem hx)) ?_ ?_
  · exact (((cdP hD hx.1).inv hx.2.1.ne').sub contDiffAt_const).tx
      ((contDiffAt_const.add (cdDepth hD hx.1)).smul (cdDir hx.1))
  · filter_upwards [(open_domain hD).mem_nhds hx] with _ hy using dock_port hD hy
  · filter_upwards [open_image.mem_nhds (port_mem hx)] with _ hy using (port_dock hD hy).2

omit hD

lemma phys_of_p (hp : 0 < D.p x) (ho : 0 < D.omg x) : D.Physical x := by
  have hq : 0 < D.q x := by
    rw [pq] at ho
    exact pos_of_mul_pos_right ho (by karith [hp])
  exact ⟨by unfold q at hq; karith [hq, nn x], ho⟩

lemma link (hx : x ∈ D.domain) (ho : 0 < D.omg x) :
    Align.ef (D.port x) = D.native x := by
  have r : (Align.v (D.port x))⁻¹ = R (D.native x) := by
    rw [port_v hx, depth, inv_div, R_native ho]
  have u : D.port x 0 = _ := (tx_zero ..).trans (ret_eq (phys_of_p hx.2.1 ho))
  have s : dir (sp (D.port x)) = dir (sp (D.native x)) := by
    rw [port_dir hx, native, sp_tx, dir_smul (inv_pos.mpr ho)]
  rw [Align.ef, r, u, sub_add_cancel, s, R, rad_smul_dir, tx_sp]

/-! ### Ground slice -/

include hD

lemma cap_plus : 0 < 4 + D.cap := by rlinear [cap_lim hD]

/-- Quantitative horizontality all the way to the scri equation. -/
lemma horizontal (hx : D.Physical x) :
    ∃ f > 0, D.native x 0 - D.cap = f * x 0 := by
  let z := √(R x ^ 2 + D.a ^ 2) - (D.T x + D.a)
  have hz : 0 < z := by unfold z; karith [root_low (R x) D.a, hx.1]
  have a := a_pos hD
  have e : D.a * (4 + D.cap) = 1 := inv_mul_cancel₀ (cap_plus hD).ne'
  have l := lapse_pos hD (R x)
  have g := hx.2
  refine ⟨z * D.lapse (R x) / (2 * D.a * D.omg x), by positivity, ?_⟩
  have te : D.lapse (R x) * x 0 = D.T x - D.bottom (R x) := by rw [T]; karith
  rw [native, tx_zero]
  field_simp
  have o : D.omg x = _ := show D.omg x = (D.T x^2 - R x^2)/2 from rfl
  unfold z
  unfold bottom at te
  karith [te * (√(R x ^ 2 + D.a ^ 2) - (D.T x + D.a)), o, e * D.omg x, root_sq (R x) D.a]

lemma ground_pos (y : V 3) : D.Physical (tx 0 y) ∧ 0.05 < D.omg (tx 0 y) := by
  have e : D.T (tx 0 y) = -D.a - √(R (tx 0 y)^2 + D.a^2) := by
    rw [T, tx_zero, mul_zero, add_zero, bottom]
  have a := (a_lim hD).1
  have h := root_low (R (tx 0 y)) D.a
  have g : 0.05 < D.omg (tx 0 y) := by
    rw [omg, e]
    karith [root_sq (R (tx 0 y)) D.a, a, a * a, a_pos hD * h]
  exact ⟨⟨by karith [e, a, h], by karith [g]⟩, g⟩

lemma floor_eq (y) : D.native (tx 0 y) = tx D.cap (D.floor y) := by
  obtain ⟨_, _, e⟩ := horizontal hD (ground_pos hD y).1
  rw [tx_zero, mul_zero, sub_eq_zero] at e
  rw [← e, floor, tx_sp]

lemma floor_ret (y) : D.ret (tx 0 y) = D.cap - rad (D.floor y) := by
  rw [ret_eq (ground_pos hD y).1, floor_eq hD, tx_zero, R, sp_tx]

lemma floor_bound (y) : rad (D.floor y) < 4 + D.cap := by
  have h := (label_ret (p_pos (ground_pos hD y).1)).1
  rw [floor_ret hD] at h
  karith [h]

lemma floor_left (y) : D.unFloor (D.floor y) = y := by
  rw [unFloor, ← floor_eq hD, un_n hD (ground_pos hD y).1.2.ne', sp_tx]

omit hD in
lemma den_gt {r : ℝ} (hr : 0 ≤ r) (h : r < 4 + D.cap) :
    0 < (4 + D.cap)^2 - r^2 := by karith [h*h, h*hr]

omit hD in
lemma den_floor {y : V 3} (hy : rad y < 4 + D.cap) : 0 < den (tx D.cap y) := by
  rw [den, tx_zero, R, sp_tx, add_comm]
  exact den_gt (rad_nonneg _) hy

lemma floor_right {y : V 3} (hy : rad y < 4 + D.cap) :
    D.floor (D.unFloor y) = y ∧ D.unNative (tx D.cap y) = tx 0 (D.unFloor y) := by
  have d := den_floor hy
  have u := n_un hD d.ne'
  have o : 0 < 2 / den (tx D.cap y) := by positivity
  have ph : D.Physical (D.unNative (tx D.cap y)) := by
    refine ⟨?_, omg_un hD d.ne' ▸ o⟩
    rw [unNative_eq, T_unBase hD, tx_zero, tx_zero]
    karith [cap_plus hD * o]
  obtain ⟨f, hf, e⟩ := horizontal hD ph
  rw [u, tx_zero, sub_self, eq_comm, mul_eq_zero_iff_left hf.ne'] at e
  have t : D.unNative (tx D.cap y) = tx 0 (D.unFloor y) := by
    rw [← e, unFloor, tx_sp]
  exact ⟨by rw [floor, ← t, u, sp_tx], t⟩

lemma floor_chart (y : V 3) : ChartAt D.floor D.unFloor y := by
  have hy := floor_bound hD y
  refine chart ?_ ?_ (.of_forall (floor_left hD)) ?_
  · exact ((native_chart hD (ground_pos hD y).1.2.ne').cd.comp y
      (contDiffAt_const.tx contDiffAt_id)).sp
  · exact ((cdUn hD (den_floor hy).ne').comp (D.floor y)
      (contDiffAt_const.tx contDiffAt_id)).sp
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hy)]
      with _ hz using (floor_right hD hz).1

def ratio (D : Deck) (r : ℝ) := 2 / ((4 + D.cap)^2 - r^2) * r

omit hD in
lemma ratio_mono (D : Deck) : StrictMonoOn (ratio D) (Ico 0 (4 + D.cap)) := by
  intro r hr s hs h
  have a := den_gt hr.1 hr.2
  have b := den_gt hs.1 hs.2
  unfold ratio
  exact mul_lt_mul_of_nonneg_of_pos
    (div_lt_div_of_pos_left (by karith) b (by karith [h*h, h*hr.1])) h.le
    (by positivity) (hr.1.trans_lt h)

omit hD in
lemma unFloor_rad {y : V 3} (hy : rad y < 4 + D.cap) :
    rad (D.unFloor y) = ratio D (rad y) := by
  have h : 0 < 2 / den (tx D.cap y) := div_pos (by karith) (den_floor hy)
  rw [unFloor, unNative_eq, unBase, sp_tx, sp_tx, sp_tx, rad_smul, abs_of_pos h,
    den, tx_zero, R, sp_tx, add_comm, ratio]

omit hD in
lemma square {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc a b) :
    x^2 ∈ Icc (a^2) (b^2) :=
  ⟨pow_le_pow_left₀ ha hx.1 _, pow_le_pow_left₀ (ha.trans hx.1) hx.2 _⟩

lemma capRad_lim {u} (hu : u ∈ Icc (-0.1) 0.1) : D.capRad u ∈ Ioo 0.1 0.2 := by
  have c := cap_lim hD
  have a : 4 + D.cap ∈ Icc 5.99 6 := by rlinear [c]
  have b : D.cap - u ∈ Icc 1.89 2.1 := by rlinear [c, hu]
  have ax := square (by karith) a
  have bx := square (by karith) b
  have p : 0 < (4+D.cap)^2 - (D.cap-u)^2 := by karith [ax.1, bx.2]
  rw [capRad, div_mul_eq_mul_div]
  exact ⟨(lt_div_iff₀ p).mpr (by karith [ax.2, bx.1, b.1]),
    (div_lt_iff₀ p).mpr (by karith [ax.1, bx.2, b.2])⟩

lemma unFloor_small {y : V 3} (hy : rad y ≤ D.cap + 0.1) :
    rad (D.unFloor y) < 0.27 := by
  have h : rad y < 4 + D.cap := by rlinear [hy]
  rw [unFloor_rad h]
  have hc : ratio D (rad y) ≤ D.capRad (-0.1) :=
    (ratio_mono D).monotoneOn ⟨rad_nonneg _, h⟩ (by rlinear [cap_lim hD]) (by karith [hy])
  rlinear [hc, capRad_lim hD (u := -0.1) (by rlinear)]

lemma phase_cmp {u} (hu : u ∈ Icc (-0.1) 0.1) (y : V 3) :
    (D.phase (tx 0 y) ≤ label u ↔ D.capRad u ≤ rad y) ∧
    (D.phase (tx 0 y) < label u ↔ D.capRad u < rad y) := by
  obtain ⟨a, l⟩ := label_ret (p_pos (ground_pos hD y).1)
  have b : u ∈ Ioi (-4) := by rlinear [hu]
  have hy := floor_bound hD y
  have e := unFloor_rad hy
  rw [floor_left hD] at e
  have s : rad (D.floor y) ∈ Ico 0 (4 + D.cap) := ⟨rad_nonneg _, hy⟩
  have r : D.cap - u ∈ Ico 0 (4 + D.cap) := by rlinear [cap_lim hD, hu]
  rw [← l, e, mono_label.le_iff_le a b, mono_label.lt_iff_lt a b, floor_ret hD,
    show D.capRad u = ratio D (D.cap-u) from rfl, (ratio_mono D).le_iff_le r s,
    (ratio_mono D).lt_iff_lt r s]
  rlinear

lemma ground : D.GroundFacts where
  chart := floor_chart hD
  floor_eq := floor_eq hD
  floor_rad y := by
    have e := R_native (ground_pos hD y).1.2
    rwa [floor_eq hD, R, sp_tx, R, sp_tx] at e
  above y := (ground_pos hD y).1
  omg y := (ground_pos hD y).2
  defining y := by
    have p : 0.02 < D.omg (tx 0 y) := by rlinear [(ground_pos hD y).2]
    filter_upwards [(cdO hD).continuous.continuousAt.eventually (lt_mem_nhds p)]
      with _ h using large (le_of_lt h)
  ret := floor_ret hD
  unFloor_eq := floor_right hD
  unFloor_small := unFloor_small hD
  phase_le hu y := (phase_cmp hD hu y).1
  phase_lt hu y := (phase_cmp hD hu y).2
  capRad := capRad_lim hD

/-! ### Sector bounds -/

lemma t_low (hx : x ∈ slab) {r s} (hr : R x ≤ r) (hs : 0 ≤ s)
    (h : r^2 + 0.167^2 ≤ s^2) : -0.167 - s < D.T x := by
  apply lt_of_lt_of_le _ ((slab_iff hD x).mp hx).1.1
  unfold bottom
  have u : √(R x^2+D.a^2) ≤ s := Real.sqrt_le_iff.mpr
    ⟨hs, (add_le_add (pow_le_pow_left₀ (nn x) hr _)
      (pow_le_pow_left₀ (a_pos hD).le (a_lim hD).2.le _)).trans h⟩
  karith [u, (a_lim hD).2]

public lemma t_min (hx : x ∈ slab) : -0.502 ≤ D.T x := by
  karith [t_low hD hx hx.2 (s := 0.335) (by karith) (by karith)]

public lemma t_hi (hx : x ∈ slab) : D.T x ≤ 2 * D.ε - R x := by
  apply le_trans ((slab_iff hD x).mp hx).1.2
  unfold top; rlinear [root_abs (R x) D.ε]

lemma inner (hx : x ∈ slab) (hr : R x ≤ 0.1) (k : ℝ) (hk : k ∈ Icc 0 0.01) :
    0.03 < D.gate k x := by
  have t := t_low hD hx hr (s := 0.20) (by karith) (by karith)
  unfold gate phase; karith [t, hr, hk.1 * nn x]

lemma outer (hx : x ∈ slab) (hr : 0.27 ≤ R x) (k : ℝ) (hk : k ∈ Icc 0 0.01) :
    D.gate k x < -0.03 := by
  unfold gate phase; karith [t_hi hD hx, hD.eps.2, hr, hk.2 * nn x]

lemma early_bounds (hx : x ∈ D.early) :
    0.12 < R x ∧ D.p x ∈ Ioo 0.24 0.4 := by
  have l : label (D.δ/2) ≤ label 0.005 :=
    mono_label.monotoneOn (by rlinear [hD.delta]) (by rlinear) (by rlinear [hD.delta])
  have g := hx.2.trans l
  unfold phase label at g
  constructor
  · by_contra! h
    karith [g, h, t_low hD hx.1 h (s := 0.21) (by karith) (by karith)]
  · unfold p
    exact ⟨by karith [g], by karith [hx.1.2, t_min hD hx.1]⟩

lemma early_ret (hx : x ∈ D.early) :
    |D.ret x| < 2 ∧ D.ret x ≤ D.δ / 2 := by
  have hp := (early_bounds hD hx).2
  have hp0 : 0 < D.p x := by rlinear [hp]
  obtain ⟨a, l⟩ := label_ret hp0
  have h : D.ret x ≤ D.δ / 2 :=
    (mono_label.le_iff_le a (by rlinear [hD.delta])).mp (l ▸ hx.2)
  have g : -2 < D.ret x := by
    rw [ret, ← one_div, lt_sub_iff_add_lt, lt_div_iff₀ hp0]
    karith [hp.2]
  rlinear [h, g, hD.delta]

lemma early_native (hx : x ∈ D.early) (ho : 0 < D.omg x) :
    D.Physical x ∧ 2 - 2 * D.δ < R (D.native x) := by
  have hp := (early_bounds hD hx).2
  have ph := phys_of_p (show 0 < D.p x by rlinear [hp]) ho
  obtain ⟨f, hf, e⟩ := horizontal hD ph
  unfold cap at e
  exact ⟨ph, by karith [ret_eq ph, (early_ret hD hx).2, hD.delta.1, e, hf * hx.1.1.1]⟩

lemma q_low (hx : x ∈ slab) : -D.ε ≤ D.q x := by unfold q; karith [t_hi hD hx]

lemma early_depth (hx : x ∈ D.early) : D.depth x ∈ Ioo (-7 * D.ε) 0.51 := by
  obtain ⟨r, p⟩ := early_bounds hD hx
  have z : 0 < R x := by karith [r]
  constructor
  · rw [depth, lt_div_iff₀ z, pq]
    have p0 : 0 < D.p x := by rlinear [p]
    karith [q_low hD hx.1 * p0, r * hD.eps.1, p.2 * hD.eps.1, hD.eps.1]
  rw [depth, div_lt_iff₀ z]
  by_cases ho : 0 < D.omg x
  · have e : 1.98 < R (D.native x) := by rlinear [(early_native hD hx ho).2, hD.delta]
    rw [R_native ho, lt_div_iff₀ ho] at e
    karith [e, z]
  · rlinear [ho, z]

lemma coeff_lim (hx : x ∈ D.early) {b} (hb : b ∈ Icc 0 1) :
    D.coeff b x ∈ Ioo (-500 * D.ε ^ 3) 0.4 := by
  obtain ⟨r, p⟩ := early_bounds hD hx
  have z : 0 < R x := by karith [r]
  have p0 : 0 < D.p x := by rlinear [p]
  have e := hD.eps.1
  obtain ⟨dl, du⟩ := early_depth hD hx
  let c := 2 * b * D.depth x
  let k := D.q x / D.p x
  change c * k^2 ∈ _
  have k2 := sq_nonneg k
  rcases le_total 0 (D.q x) with hq|hq
  · have d : 0 ≤ D.depth x := by rw [depth, pq]; positivity
    have cl : 0 ≤ c := mul_nonneg (by karith [hb.1]) d
    have cu : c ≤ 1.02 := by unfold c; karith [du, hb.2*d]
    have k0 : 0 ≤ k := div_nonneg hq p0.le
    have k1 : k ≤ 0.62 := by
      apply (div_le_iff₀ p0).mpr
      unfold Deck.q Deck.p
      karith [r, t_min hD hx.1]
    exact ⟨by karith [cl * k2, pow_pos e 3],
      by karith [cu * k2, pow_le_pow_left₀ k0 k1 2]⟩
  · have d : D.depth x ≤ 0 := by
      rw [depth, div_le_iff₀ z, pq]
      karith [hq*p0]
    have cu : c ≤ 0 := by unfold c; karith [hb.1*d]
    have cl : -14 * D.ε ≤ c := by unfold c; karith [dl, hb.2*d]
    have k0 : 0 ≤ -k := by simpa [k] using div_nonpos_of_nonpos_of_nonneg hq p0.le
    have k1 : -k ≤ 5 * D.ε := by
      unfold k
      rw [← neg_div, div_le_iff₀ p0]
      karith [q_low hD hx.1, p.1 * e, e]
    exact ⟨by karith [cl * k2, pow_le_pow_left₀ k0 k1 2 * e, pow_pos e 3],
      by karith [cu * k2]⟩

lemma early (hx : x ∈ D.early) : D.EarlyFacts x := by
  obtain ⟨r, p⟩ := early_bounds hD hx
  obtain ⟨u, u'⟩ := early_ret hD hx
  have d := early_depth hD hx
  have h : x ∈ D.domain := ⟨by rlinear [r], by rlinear [p], by rlinear [d, hD.eps]⟩
  refine ⟨h, r, p, u, u', by rlinear [d, hD.eps], ?_, early_native hD hx, coeff_lim hD hx⟩
  intro _ hu
  exact ⟨⟨(abs_lt.mp u).1, hu⟩, by rw [port_v h]; rlinear [d, hD.eps]⟩

/-! ### Peel -/

lemma peel_pos (hx : x ∈ slab) (ht : x 0 ≤ 0.05) :
    D.Physical x ∧ 0.025 < D.omg x := by
  have a := (a_lim hD).1
  let s := √(R x^2 + D.a^2)
  have hs : 1/6 < s := a.trans_le (root_low _ _)
  have et : D.T x = -D.a - s + D.lapse (R x) * x 0 := rfl
  have t : s + 0.09 ≤ -D.T x := by
    karith [a, et, ht, (lapse_lim hD (R x)).2 * hx.1.1]
  have pos : 0.025 < D.omg x := by
    rw [omg]
    have e : s^2 = R x^2 + D.a^2 := root_sq _ _
    karith [pow_le_pow_left₀ (by rlinear [hs]) t 2, e, a, a*a, hs]
  exact ⟨⟨by rlinear [t, hs], by rlinear [pos]⟩, pos⟩

lemma star_lim : D.star ∈ Ioo 0.04 0.05 := by
  have a := a_lim hD
  have sq := square (by karith) (show D.a ∈ Icc (1/6) 0.167 by rlinear [a])
  have lo : 0.224 ≤ √(0.15^2+D.a^2) := Real.le_sqrt_of_sq_le (by karith [sq.1])
  have hi : √(0.15^2+D.a^2) ≤ 0.225 :=
    Real.sqrt_le_iff.mpr ⟨by karith, by karith [sq.2]⟩
  rw [star, mem_Ioo, lt_div_iff₀ (lapse_pos hD _), div_lt_iff₀ (lapse_pos hD _)]
  unfold lapse top bottom
  rlinear [a, hD.eps, lo, hi, root_abs 0.15 D.ε, root_hi hD.eps.1 0.15]

public lemma star_eq : D.bottom 0.15 + D.lapse 0.15 * D.star = -0.35 := by
  rw [star, mul_div_cancel₀ _ (lapse_pos hD _).ne', add_sub_cancel]

omit hD in
lemma root_sec {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    ∃ k ∈ Icc 0 1, √(r^2+b^2) - √(0.15^2+b^2) = k * (r - 0.15) := by
  have h : 0 < √(r^2+b^2) + √(0.15^2+b^2) := by positivity
  refine ⟨(r + 0.15) / _, ⟨div_nonneg (by karith [hr]) h.le, (div_le_iff₀ h).mpr ?_⟩, ?_⟩
  · rlinear [root_abs r b, root_abs 0.15 b]
  · field_simp; karith [root_sq r b, root_sq 0.15 b]

lemma secant (hx : x ∈ slab) :
    ∃ k ∈ Icc 0 1, (1+k) * (R x - 0.15) =
      D.lapse 0.15 * (x 0 - D.star) - D.phase x := by
  obtain ⟨i, hi, ei⟩ := root_sec (nn x) (a_pos hD)
  obtain ⟨j, hj, ej⟩ := root_sec (nn x) hD.eps.1
  refine ⟨(1 - 4*x 0)*i + 4*x 0*j,
    ⟨by karith [hx.1.2 * hi.1, hx.1.1 * hj.1],
      by karith [hx.1.2 * hi.2, hx.1.1 * hj.2]⟩, ?_⟩
  have e := star_eq hD
  unfold phase T
  unfold lapse top bottom at e ⊢
  karith [e, ei * (1 - 4*x 0), ej * (4*x 0)]

public lemma mark_all (hx : x ∈ slab) :
    ∃ a ∈ Ioo 0.1 10, ∃ b ∈ Ioo 0.01 10,
      D.mark x = a * (x 0 - D.star) - b * D.phase x := by
  obtain ⟨k, hk, e⟩ := secant hD hx
  have p : D.p x ∈ Ioo (-0.01) 0.4 := by
    unfold Deck.p
    rlinear [nn x, hx.2,t_min hD hx,t_hi hD hx,hD.eps]
  let z := (1.75 + 3 * D.p x) / (1 + k)
  have kp : 0 < 1 + k := by rlinear [hk]
  have pos : 0 < z := div_pos (by rlinear [p]) kp
  have ez : z * (1 + k) = 1.75 + 3 * D.p x := div_mul_cancel₀ _ kp.ne'
  have l : 1.75 + 3 * D.p x ≤ 2 * z := by karith [ez, pos * hk.2]
  have dl : 0.8 ≤ z := by rlinear [l, p]
  have du : z ≤ 3 := by karith [ez, pos * hk.1, p.2]
  have L := lapse_lim hD 0.15
  refine ⟨z * D.lapse 0.15, ?_, z + 1.5*(D.T x-0.35), ?_, ?_⟩
  · exact ⟨by karith [pos*L.1, dl], by karith [pos*L.2, du]⟩
  · unfold Deck.p at l p
    have low := ((slab_iff hD x).mp hx).1.1
    unfold bottom at low
    rlinear [l, p, du, nn x, hx.2, low, root_hi (a_pos hD) (R x), a_lim hD]
  · unfold Deck.p at ez
    unfold phase at e
    unfold mark omg phase
    karith [ez * (R x - 0.15), e * z]

lemma peel : D.PeelFacts where
  star := star_lim hD
  star_phase := by
    intro x h r
    have s : x ∈ slab := ⟨by rlinear [h, star_lim hD], by rlinear [r]⟩
    have t : D.T x = -0.35 := by rw [T, r, h, star_eq hD]
    refine ⟨s, ?_, ?_⟩
    · rw [phase, t, r]; karith
    · rw [mark, omg, t, r]; karith
  mark hx := mark_all hD hx.1
  positive := peel_pos hD

/-! ### Gate clip -/

lemma continuous_phase : Continuous D.phase :=
  ((cdT hD).continuous.sub cR).add continuous_const

lemma continuous_gate (k) : Continuous (D.gate k) :=
  (continuous_phase hD).add (continuous_const.mul cR)

lemma cd_phase (hr : 0 < R x) : ContDiffAt ℝ ∞ D.phase x :=
  ((cdT hD).contDiffAt.sub (cdR hr)).add contDiffAt_const

lemma cd_gate (k) (hr : 0 < R x) : ContDiffAt ℝ ∞ (D.gate k) x :=
  (cd_phase hD hr).add (contDiffAt_const.mul (cdR hr))

omit hD

open Real

def clip (b : ℝ) :=
  b + smoothTransition (b - 7) * (8 - b)
    + smoothTransition (-1 - b) * (-2 - b)

lemma cd_clip : ContDiff ℝ ∞ clip := by
  exact (contDiff_id.add ((smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id))).add
    ((smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (contDiff_const.sub contDiff_id))

lemma clip_far {b} (h : b ≤ -2) : clip b = -2 := by
  rw [clip, smoothTransition.zero_of_nonpos (by rlinear [h]),
    smoothTransition.one_of_one_le (by rlinear [h])]
  karith

lemma clip_near {b} (h : 8 ≤ b) : clip b = 8 := by
  rw [clip, smoothTransition.one_of_one_le (by rlinear [h]),
    smoothTransition.zero_of_nonpos (by rlinear [h])]
  karith

lemma clip_mid {b} (h : b ∈ Icc (-1) 7) : clip b = b := by
  rw [clip, smoothTransition.zero_of_nonpos (by rlinear [h]),
    smoothTransition.zero_of_nonpos (by rlinear [h])]
  karith

lemma clip_low {b} (h : b < -1) : clip b < 0 := by
  rw [clip, smoothTransition.zero_of_nonpos (by rlinear [h])]
  karith [h * smoothTransition.le_one (-1-b), smoothTransition.nonneg (-1-b)]

lemma clip_high {b} (h : 7 < b) : 6 < clip b := by
  unfold clip
  rw [smoothTransition.zero_of_nonpos (show -1-b ≤ 0 by rlinear [h])]
  karith [h * smoothTransition.le_one (b-7), smoothTransition.nonneg (b-7)]

lemma clip_cmp {c} (hc : c ∈ Icc 0 6) (b : ℝ) :
    (clip b ≤ c ↔ b ≤ c) ∧ (clip b < c ↔ b < c) := by
  by_cases h : b < -1
  · rlinear [clip_low h, h, hc]
  by_cases g : 7 < b
  · rlinear [clip_high g, g, hc]
  rw [clip_mid (by rlinear [h, g])]; exact ⟨.rfl, .rfl⟩

def sideVal (D : Deck) (x) := 1000 * (D.gate 0.01 x + 0.02)

lemma side_le {c} (hc : c ∈ Icc 0 6) (x) :
    D.side x ≤ c ↔ D.gate 0.01 x ≤ c / 1000 - 0.02 :=
  (clip_cmp hc (sideVal D x)).1.trans (by unfold sideVal; rlinear)

lemma side_lt {c} (hc : c ∈ Icc 0 6) (x) :
    D.side x < c ↔ D.gate 0.01 x < c / 1000 - 0.02 :=
  (clip_cmp hc (sideVal D x)).2.trans (by unfold sideVal; rlinear)

include hD

lemma side_far (hx : x ∈ slab) (hr : 0.27 ≤ R x) : D.side x = -2 :=
  clip_far (by rlinear [outer hD hx hr 0.01 (by rlinear)])

lemma cSide : Continuous (sideVal D) :=
  continuous_const.mul ((continuous_gate hD _).add continuous_const)

lemma side_eq (h : D.side x ∈ Icc 0 6) :
    D.side =ᶠ[𝓝 x] fun y => 1000 * (D.gate 0.01 y + 0.02) := by
  change clip (sideVal D x) ∈ _ at h
  have m : sideVal D x ∈ Ioo (-1) 7 := by
    rlinear [h, clip_cmp h (sideVal D x)]
  filter_upwards [(cSide hD).continuousAt.eventually (isOpen_Ioo.mem_nhds m)]
    with _ g using clip_mid (Ioo_subset_Icc_self g)

lemma cd_side (hx : x ∈ slab) : ContDiffAt ℝ ∞ D.side x := by
  by_cases hr : 0 < R x
  · exact cd_clip.contDiffAt.comp x
      (contDiffAt_const.mul ((cd_gate hD _ hr).add contDiffAt_const))
  have m : 8 < sideVal D x := by
    unfold sideVal
    rlinear [inner hD hx (by rlinear [hr]) 0.01 (by rlinear)]
  refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 8) ?_
  filter_upwards [(cSide hD).continuousAt.eventually (lt_mem_nhds m)]
    with _ h using clip_near (le_of_lt h)

omit hD

/-! ### Differentials -/

variable (x v : V 4)

def path (t : ℝ) := x + t • v

lemma path_zero : path x v 0 = x := by simp [path]

lemma dpath : HasDerivAt (path x v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

lemma along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {z : E} (hf : ContDiffAt ℝ ∞ f x)
    (hz : HasDerivAt (fun t => f (path x v t)) z 0) : fderiv ℝ f x v = z :=
  ((show HasFDerivAt f (fderiv ℝ f x) (path x v 0) from by
    rw [path_zero]; exact (hf.differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt _ (dpath x v)).unique hz

def dr := dir (sp x) ⬝ᵥ sp v

lemma r_dr : R x * dr x v = sp x ⬝ᵥ sp v := by
  rw [dr, ← smul_eq_mul, ← smul_dotProduct, R, rad_smul_dir]

lemma d_sq : HasDerivAt (fun t => R (path x v t)^2)
    (2 * R x * dr x v) 0 := by
  have h := ((contDiff_sq_rad (k := ∞)).differentiable (by decide)
    _).hasFDerivAt.comp_hasDerivAt _ (dpath x v).sp
  rw [fderiv_sq_rad, path_zero] at h
  rw [mul_assoc, r_dr]
  exact h

lemma d_root {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t => √(R (path x v t)^2 + b^2))
      (R x * dr x v / √(R x^2+b^2)) 0 := by
  have h := ((d_sq x v).add_const (b^2)).sqrt (by positivity)
  rw [path_zero, mul_assoc, mul_div_mul_left _ _ (by karith : (2:ℝ) ≠ 0)] at h
  exact h

lemma d_rad (hr : 0 < R x) : HasDerivAt (fun t => R (path x v t)) (dr x v) 0 := by
  have p : sp (path x v 0) ≠ 0 := by rw [path_zero]; exact rad_pos_iff.mp hr
  have h := (differentiableAt_rad p).hasFDerivAt.comp_hasDerivAt _ (dpath x v).sp
  rw [fderiv_rad p, path_zero] at h
  exact h

def dt (D : Deck) (x v : V 4) := D.lapse (R x) * v 0 + D.slope x * dr x v

include hD

lemma dT : HasDerivAt (fun t => D.T (path x v t)) (dt D x v) 0 := by
  have a := (d_root x v (a_pos hD)).const_sub (-D.a)
  have b := (d_root x v hD.eps.1).const_sub (2 * D.ε)
  have h := a.add (((b.sub a).const_mul 4).mul ((hasDerivAt_pi.mp (dpath x v)) 0))
  rw [path_zero] at h
  convert! h using 1
  simp only [dt, slope, lapse, bottom, top, Pi.sub_apply, path_zero]
  karith

lemma jac_base :
    jacmat D.base x *ᵥ v = tx (dt D x v) (sp v) := by
  rw [jacmat_mulVec]
  exact along x v (base_chart hD x).cd ((dT hD x v).tx (dpath x v).sp)

omit hD in
lemma dot (z : ℝ) (y : V 3) (w : V 4) :
    tx z y ⬝ᵥ w = z * w 0 + y ⬝ᵥ sp w := by
  rw [dotProduct, Fin.sum_univ_succ]
  rfl

lemma d_gate (k) (hr : 0 < R x) : D.dgate k x =
    tx (D.lapse (R x)) ((D.slope x - 1 + k) • dir (sp x)) := by
  ext i
  let v := (Pi.single i 1 : V 4)
  have h := along x v (cd_gate hD k hr)
    ((((dT hD x v).sub (d_rad x v hr)).add_const 0.5).add ((d_rad x v hr).const_mul k))
  change fderiv ℝ (D.gate k) x v = _
  rw [h, ← mul_one ((tx _ _) i), ← dotProduct_single, dot, smul_dotProduct, smul_eq_mul]
  unfold dt dr v
  karith

def dO (D : Deck) (x v : V 4) := D.T x * dt D x v - R x * dr x v

lemma d_omg :
    HasDerivAt (fun t => D.omg (path x v t)) (dO D x v) 0 := by
  convert! ((((dT hD x v).pow 2).sub (d_sq x v)).div_const 2) using 1
  norm_num [path_zero, dO]
  karith

def ds (D : Deck) (x v : V 4) := dO D x v / D.omg x

lemma jac_native (ho : D.omg x ≠ 0) :
    D.omg x • (jacmat D.native x *ᵥ v) =
    tx (-dt D x v + ds D x v * D.T x)
      (sp v - ds D x v • sp x) := by
  have p : D.omg (path x v 0) ≠ 0 := by rwa [path_zero]
  have h := along x v (native_chart hD ho).cd
    (((((dT hD x v).neg).div (d_omg hD x v) p).sub_const 4).tx
      (((d_omg hD x v).inv p).smul (dpath x v).sp))
  rw [jacmat_mulVec, h, ← tx_smul]
  simp only [Pi.neg_apply, Pi.inv_apply, path_zero, ds]
  congr 1
  · field_simp; karith
  · rw [smul_add, smul_inv_smul₀ ho, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp

variable {x}

lemma native_flat (ho : D.omg x ≠ 0) :
    D.fromNative (fun _ => eta 4) x = D.flat x := by
  apply bil_ext
  intro v w
  rw [fromNative, Coord.pullback, flat, defining, smul_bil, bil_pull,
    smul_bil, bil_pull, mul_pow, mul_assoc, ← bil_smul_smul,
    jac_native hD x v ho, jac_native hD x w ho, jac_base hD, jac_base hD,
    bil_eta_tx, bil_eta_tx]
  congr 1
  have h (z) : ds D x z * D.omg x = D.T x * dt D x z - sp x ⬝ᵥ sp z := by
    rw [ds, div_mul_cancel₀ _ ho, dO, r_dr]
  have e : 2 * D.omg x = D.T x ^ 2 - sp x ⬝ᵥ sp x := by rw [omg, R, rad_sq]; karith
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (sp v) (sp x)]
  karith [h v * ds D x w, h w * ds D x v, e * (ds D x v * ds D x w)]

lemma bil_vaidya (m : ℝ) (x v w : V 4) :
    bil (D.vaidya m x) v w = D.factor x ^ 2 *
    (-(dt D x v * dt D x w) + (sp v ⬝ᵥ sp w) +
     D.coeff m x * ((dt D x v - dr x v) * (dt D x w - dr x w))) := by
  simp only [vaidya, smul_bil, bil_pull, jac_base hD, add_bil,
    bil_eta_tx, bil_vecMulVec, dot, tx_zero, sp_tx,
    one_mul, neg_dotProduct, dr, sub_eq_add_neg]

def du (D : Deck) (x v : V 4) :=
  (dt D x v - dr x v) / (2 * D.p x ^ 2)
def dv (D : Deck) (x v : V 4) :=
  (dO D x v * R x - D.omg x * dr x v) / R x ^ 2
def yratio (D : Deck) (x : V 4) := (1 + D.depth x) * (R x)⁻¹
def dy (D : Deck) (x v : V 4) :=
  yratio D x • (sp v - dr x v • dir (sp x)) + dv D x v • dir (sp x)

lemma jac_port (hx : x ∈ D.domain) :
    jacmat D.port x *ᵥ v = tx (du D x v) (dy D x v) := by
  have r := d_rad x v hx.1
  have hr : R (path x v 0) ≠ 0 := by rw [path_zero]; exact hx.1.ne'
  have hp : D.p (path x v 0) ≠ 0 := by rw [path_zero]; exact hx.2.1.ne'
  have p : HasDerivAt (fun t => D.p (path x v t)) _ 0 :=
    (r.sub (dT hD x v)).div_const 2
  have u : HasDerivAt (fun t => D.ret (path x v t)) (du D x v) 0 := by
    convert! (p.inv hp).sub_const 4 using 1
    rw [du, path_zero, ← div_div]; karith
  have d : HasDerivAt (fun t => D.depth (path x v t)) (dv D x v) 0 := by
    have h := (d_omg hD x v).div r hr
    rw [path_zero] at h
    exact h
  have nn : sp (path x v 0) ≠ 0 := by rw [path_zero]; exact rad_pos_iff.mp hx.1
  have hd := (differentiableAt_dir nn).hasFDerivAt.comp_hasDerivAt _ (dpath x v).sp
  rw [fderiv_dir nn] at hd
  rw [jacmat_mulVec, along x v (port_chart hD hx).cd (u.tx ((d.const_add 1).smul hd))]
  simp only [path_zero, smul_smul]
  rfl

omit hD

lemma dir_unit (h : 0 < R x) : dir (sp x) ⬝ᵥ dir (sp x) = 1 :=
  rad_eq_one.mp (rad_dir (rad_pos_iff.mp h))

lemma dir_dy (hx : x ∈ D.domain) :
    dir (sp x) ⬝ᵥ dy D x v = dv D x v := by
  simp [dy, dotProduct_add, dotProduct_smul, dotProduct_sub, dr, dir_unit hx.1]

lemma dy_dy (w : V 4) (hx : x ∈ D.domain) :
    dy D x v ⬝ᵥ dy D x w - dv D x v * dv D x w =
      yratio D x ^ 2 * ((sp v ⬝ᵥ sp w) - dr x v * dr x w) := by
  simp only [dy, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_eq_mul, dir_unit hx.1]
  rw [dotProduct_comm (sp v) (dir _)]
  unfold dr; karith

lemma ang_eq (w : V 4) (hx : x ∈ D.domain) :
    R x ^ 2 * ((dy D x v ⬝ᵥ dy D x w - dv D x v * dv D x w) / (1+D.depth x)^2) =
      (sp v ⬝ᵥ sp w) - dr x v * dr x w := by
  have h : 0 < 1 + D.depth x := by karith [hx.2.2]
  rw [dy_dy v w hx, yratio]
  field_simp [hx.1.ne']

lemma radial_eq (w : V 4) (hx : x ∈ D.domain) :
    R x ^ 2 * (-(D.depth x ^ 2) * (du D x v * du D x w) +
      du D x v * dv D x w + du D x w * dv D x v) =
      -(dt D x v * dt D x w) + dr x v * dr x w := by
  unfold du dv dO depth
  rw [pq]
  field_simp [hx.1.ne', hx.2.1.ne']
  rw [show R x = D.p x - D.q x by unfold p q; karith,
    show D.T x = -D.p x - D.q x by unfold p q; karith]
  karith

lemma mass_eq (w : V 4) (hx : x ∈ D.domain) (b : ℝ) :
    R x ^ 2 * (2*b*D.depth x^3) * (du D x v * du D x w) =
      D.coeff b x * ((dt D x v - dr x v) * (dt D x w - dr x w)) := by
  unfold coeff du depth
  rw [pq]
  field_simp [hx.1.ne', hx.2.1.ne']

lemma tail_static (a : ℝ) (z : V 4) :
    tailEnd (tx a 0) z = (Align.v z ^ 3 * a) • vecMulVec (tx 1 0) (tx 1 0) := by
  simp [tailEnd, smul_smul]

section
variable [Align.EndAPI]
include hD

lemma end_vaidya (b : ℝ) (hx : x ∈ D.domain) :
    D.fromEnd (vaidyaEnd b) x = D.vaidya b x := by
  apply bil_ext
  intro v w
  rw [bil_vaidya hD, fromEnd, Coord.pullback, smul_bil, bil_pull,
    jac_port hD v hx, jac_port hD w hx, mul_pow, mul_assoc]
  congr 1
  rw [vaidyaEnd, tail_static, add_bil, smul_bil, bil_vecMulVec,
    Align.EndAPI.bil_schwEnd, ← Align.one_add_v,
    port_v hx, port_dir hx]
  simp only [dot, tx_zero, sp_tx, zero_dotProduct, dir_dy _ hx]
  karith [ang_eq v w hx, radial_eq v w hx, mass_eq v w hx b]

lemma link_pull (g) (hx : x ∈ D.domain) (ho : 0 < D.omg x) :
    D.fromEnd (Align.scriPull g) x = D.fromNative g x := by
  have hv : 0 < Align.v (D.port x) := by rw [port_v hx]; exact div_pos ho hx.1
  have eq : Align.ef ∘ D.port =ᶠ[𝓝 x] D.native := by
    filter_upwards [(open_domain hD).mem_nhds hx,
      (cdO hD).continuous.continuousAt.eventually (lt_mem_nhds ho)]
      with _ hy hoy using link hy hoy
  rw [fromEnd, fromNative, Coord.pullback, Coord.pullback, Align.scriPull, Coord.pullback,
    smul_pull, smul_smul, ← mul_pow, port_v hx, depth, mul_assoc, mul_div_cancel₀ _ hx.1.ne',
    defining, ← pull_mul, link hx ho, ← jacmat_comp
      ((Align.EndAPI.smooth_ef hv).differentiableAt (by decide))
      ((port_chart hD hx).cd.differentiableAt (by decide)), eq.jacmat_eq]

lemma schwarzschild (hx : x ∈ D.domain) (ho : 0 < D.omg x) :
    D.fromNative Align.schw x = D.vaidya 1 x := by
  have hv : 0 < Align.v (D.port x) := by rw [port_v hx]; exact div_pos ho hx.1
  rw [← link_pull hD _ hx ho, ← end_vaidya hD 1 hx]
  rw [fromEnd, fromEnd, Coord.pullback, Coord.pullback, Align.EndAPI.scriPull_schw hv,
    vaidyaEnd, tail_static, mul_one, sub_self, mul_zero, zero_smul, add_zero]

end

/-! ### Tail in the end chart -/

section

def sr (p z : V 4) :=
  tx 0 ((R z)⁻¹ • (sp p ⨯₃ dir (sp z)))

variable [Align.EndAPI] {z : V 4}

lemma dot_spin (p) (hz : 0 < Align.v z) :
    tx 0 (sp p ⨯₃ sp (Align.ef z)) ⬝ᵥ (jacmat Align.ef z *ᵥ v) =
    (Align.v z)⁻¹ ^ 2 * (sr p z ⬝ᵥ v) := by
  have h : (sp p ⨯₃ dir (sp z)) ⬝ᵥ dir (sp z) = 0 := by
    rw [dotProduct_comm, dot_cross_self]
  rw [Align.EndAPI.jacmat_ef hz, Align.ef, sp_tx, map_smul, sr, R]
  simp only [dot, zero_mul, sp_tx, zero_add, smul_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_sub, h, smul_eq_mul, _root_.mul_inv_rev]
  karith

lemma dot_null (hz : 0 < Align.v z) :
    tx 1 (-(rad (sp (Align.ef z)))⁻¹ • sp (Align.ef z)) ⬝ᵥ (jacmat Align.ef z *ᵥ v) =
    tx 1 (0 : V 3) ⬝ᵥ v := by
  have r := dir_unit (Align.radius_of_v hz.le)
  rw [Align.EndAPI.jacmat_ef hz, neg_smul, ← dir, Align.ef_dir hz]
  simp only [dot, tx_zero, sp_tx, neg_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_sub, smul_eq_mul, zero_dotProduct, r]
  karith

lemma tail (p) (hz : 0 < Align.v z) :
    Align.scriPull (tailVar p) z = tailEnd p z := by
  apply bil_ext
  intro v w
  simp only [Align.scriPull, Coord.pullback, tailVar, tailEnd,
    bil_pull, add_bil, smul_bil, bil_vecMulVec, dot_spin _ _ hz, dot_null _ hz, sr]
  rw [Align.ef_radius hz]
  field_simp
  karith

end

/-! ### Slice positivity and gate estimate -/

lemma dr_sq (x) : dr x v ^ 2 ≤ rad (sp v)^2 := by
  by_cases h : sp x = 0
  · simp [dr, h, sq_nonneg]
  have e := abs_dotProduct_le (dir (sp x)) (sp v)
  rw [rad_dir h, one_mul] at e
  rw [dr, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e _

include hD

lemma eps_neg : - D.ε ^ 2 / 4 < -500 * D.ε ^ 3 := by
  karith [pow_pos hD.eps.1 2, pow_pos hD.eps.1 2 * hD.eps.2]

lemma margin (hx : x ∈ slab) {c : ℝ} (hc : -500 * D.ε ^ 3 < c) :
    0 < 1 - D.slope x ^ 2 + c * (D.slope x - 1) ^ 2 := by
  obtain ⟨a, b⟩ := slope_lim hD hx
  have z := pow_pos hD.eps.1 2
  have l : -1 ≤ D.slope x := by karith [a, z]
  have p : 0 < 1 - D.slope x := by karith [b]
  have q : 0 < 1 + D.slope x + c * (1 - D.slope x) := by
    karith [a, (eps_neg hD).trans hc * p, z * l, z]
  karith [p*q]

lemma positive (hx : x ∈ slab) {m : ℝ}
    (hc : D.coeff m x ∈ Ioo (-500 * D.ε ^ 3) 0.4) :
    Sliced (D.vaidya m x) ∧ D.vaidya m x 0 0 < 0 := by
  have f := pow_pos (factor_pos D x) 2
  have t : bil (D.vaidya m x) (Pi.single 0 1) (Pi.single 0 1) < 0 := by
    rw [bil_vaidya hD]
    apply mul_neg_of_pos_of_neg f
    rw [dt, dr, sp_single_zero, Pi.single_eq_same, dotProduct_zero, dotProduct_zero]
    have l := pow_pos (lapse_pos hD (R x)) 2
    karith [l * hc.2, l]
  refine ⟨sliced_of_pos ?_ t ?_, by rwa [bil_single] at t⟩
  · apply isSymm_iff_bil.mpr
    intro v w
    rw [bil_vaidya hD, bil_vaidya hD, dotProduct_comm (sp v)]
    congr 1
    karith
  · intro v hv hn
    have r : 0 < rad (sp v) := by
      apply rad_pos_iff.mpr
      intro h
      exact hn (by rw [← tx_sp v, hv, h, tx_zero_zero])
    rw [bil_vaidya hD]
    apply mul_pos f
    rw [dt, hv, ← rad_sq]
    by_cases h : dr x v = 0
    · rw [h]; karith [r*r]
    · karith [dr_sq v x, margin hD hx hc.1 * sq_pos_of_ne_zero h]

open scoped Matrix.Norms.Elementwise in
lemma cd_flat : ContDiff ℝ ∞ D.flat := by
  have j : ContDiff ℝ ∞ (jacmat D.base) := contDiff_iff_contDiffAt.mpr
    fun x => (base_chart hD x).cd.jacmat (by decide)
  exact ((cdF hD).pow 2).smul
    ((j.matrix_transpose.matrix_mul contDiff_const).matrix_mul j)

lemma flat_pos (hx : x ∈ slab) : Sliced (D.flat x) ∧ D.flat x 0 0 < 0 := by
  have z : D.coeff 0 x = 0 := by simp [coeff]
  rw [show D.flat x = D.vaidya 0 x by simp [flat, vaidya, z]]
  exact positive hD hx (by rw [z]; exact ⟨by karith [pow_pos hD.eps.1 3], by karith⟩)

lemma gate_dot (hr : 0 < R x) (k) (w) :
    D.dgate k x ⬝ᵥ w = dt D x w + (k-1)* dr x w := by
  rw [d_gate hD x k hr, dot, smul_dotProduct, smul_eq_mul, dt, dr]
  karith

lemma gate_lim (hx : x ∈ D.early) {m k} (hm : m ∈ Icc 0 1) (hk : k ∈ Icc 0 0.01) :
    D.factor x ^ 2 * bil (D.vaidya m x)⁻¹ (D.dgate k x) (D.dgate k x)
      ∈ Icc (-3 * k) (-k) := by
  have r := (early hD hx).domain.1
  have hc := coeff_lim hD hx hm
  have det := (positive hD hx.1 hc).1.det_ne
  let t := -1 - D.coeff m x * k
  obtain ⟨v, j⟩ := mulVec_surjective_iff_det_ne.mpr (base_chart hD x).det
    (tx t ((t+k) • dir (sp x)))
  rw [jac_base hD] at j
  have et : dt D x v = t := congrFun j 0
  have es : sp v = (t+k) • dir (sp x) := by simpa using congrArg sp j
  have er : dr x v = t+k := by
    rw [dr, es, dotProduct_smul, smul_eq_mul, dir_unit r, mul_one]
  have e (w) : D.factor x ^ 2 * (D.dgate k x ⬝ᵥ w) =
      bil (D.vaidya m x) v w := by
    rw [bil_vaidya hD, et, er, es, smul_dotProduct, smul_eq_mul,
      gate_dot hD r]
    congr 1
    unfold t dr
    karith
  rw [bil, e, bil_raise_right det, gate_dot hD r, et, er]
  have lo : -1 ≤ D.coeff m x :=
    by karith [hc.1, eps_neg hD, pow_le_pow_left₀ hD.eps.1.le hD.eps.2 2]
  unfold t
  exact ⟨by karith [hc.2 * sq_nonneg k, sq_nonneg k, hk.1],
    by karith [lo * sq_nonneg k, hk.1*hk.2, hk.1]⟩

/-! ### Assembly -/

variable [Align.EndAPI]

lemma model : D.ModelFacts where
  flat := cd_flat hD
  positive := flat_pos hD
  vaidya hx hm := positive hD hx.1 (coeff_lim hD hx hm)
  gate hx := gate_lim hD hx
  native_flat := native_flat hD
  end_vaidya := end_vaidya hD
  schwarzschild := schwarzschild hD

lemma geometry : D.Geometry where
  early := early hD
  ground := ground hD
  peel := peel hD
  model := model hD
  lapse := lapse_lim hD
  slope := slope_lim hD
  cd_T := cdT hD
  jac_base := jac_base hD
  base := base_chart hD
  base_unBase := bu hD
  base_slab := slab_iff hD
  cd_omg := cdO hD
  cd_factor := cdF hD
  cd_defining := cdD hD
  factor_pos := factor_pos D
  factor_small := small
  defining_large := large
  dense := dense hD
  open_domain := open_domain hD
  port := port_chart hD
  port_v := port_v
  dock hz := port_dock hD (harbor_mem hz)
  native := native_chart hD
  ret := ret_eq
  label_ret := label_ret
  link := link
  fromEnd_scriPull := link_pull hD
  continuous_phase := continuous_phase hD
  continuous_gate := continuous_gate hD
  cd_phase := cd_phase hD
  cd_gate k := cd_gate hD k
  dgate k := d_gate hD _ k
  outer := outer hD
  inner := inner hD
  cd_side := cd_side hD
  side_le := side_le
  side_lt := side_lt
  side_eq := side_eq hD
  side_far := side_far hD

omit hD

public theorem slabAPI : SlabAPI where
  geometry h := geometry h
  compact_slab := compact
  mono_label := mono_label
  scriPull_tailVar p _ hz := tail p hz

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Deck.Slab.slabAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck.Slab
