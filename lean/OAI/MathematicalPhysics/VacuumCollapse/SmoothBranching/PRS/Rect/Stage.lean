module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitDetect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteSpinal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Archive
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Stages and their updates

The rectangle construction; compare PRS VI.E, also
VI.D, VI.F.1. We pair the single-chamber emission theorem with background
swaps along a spine (a sequence of arcs). The key operation transports the
two disks from one stage to the next, then thickens, adding one axis in
each chamber. Finally we prove the hypotheses for the diagonal theorem
in Archive.

Itinerary:

* `splice`, `transmission`: interface between Cartesian metrics and
  chamber emission problems.
* `Bed.Ready.advance`: change of stage background.
* `Stage.Live`: our stages. Tangent chords rather than comparing
  pairs of distinct labels.
* `Stage.Live.resolve`: access to regular resolutions.
* `Trip.reach`: move criterion, including control all the way into
  the puncture.
* `Trip.transfer` and `Trip.thicken`: prescribe the emissions.
* `Stage.Live.progress`: the combined update, tracking derivative orders.
* Ultimately `charge`, existence of local rectangle packages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Splicing emitted metrics

In the chamber chart we add a supported emission; outside we do nothing.
The chart change *back* to Cartesian coordinates extends nicely in all
inputs (also at zero modification). Here:

* `paint`: action on the metric fiber of adding to the chamber code;
* `splice`: add emissions in two chambers to a Cartesian background;
  in such a way that this operation itself is continuous
  (`splice_tends`). To make this easy we cut off the modification
  near the rim, where in actual applications it's already zero.
  Also `spliceSlope` for a chord slope.
* `phys_put`: the modification indeed results in the physical metric
  of the emissions in the relevant region; in particular vacuum
  transfers (`splice_vac`).
* `transmission`: the speaker validation for a whole periodic
  spacetime. In fact we work on lenses too, for a `Sound` metric which
  satisfies the temporal, regularity and vacuum conditions.

This is how we assemble fast disks into rectangles; cf. PRS VI.E.
-/

section

open _root_.Filter _root_.Set Cyl Render House EAlg EAlg.Reduced
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => Ten ℝ
local notation "Frame" => Mat 4 4 × Mat 4 4

section
open scoped SmoothAt

/-- Add delta to metric code. J stores the frame change and its inverse. -/
def paint (J : Frame) (g d : T) : T :=
  Real.exp (2 * size d) • (g +
    (pull (mat g) J.1 1 1) • ten (pull (mat (dBody d)) J.2))

theorem paint_zero (J : Frame) (g : T) : paint J g 0 = g := by
  simp [paint, size, zero_pull]

theorem paint_cd :
    ContDiff ℝ ∞ (fun z : Frame × T × T => paint z.1 z.2.1 z.2.2) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  unfold paint pull
  smooth_at [size_cd]

theorem decode_add (u d : T) :
    decode (u + d) =
      Real.exp (2 * size d) • (decode u + decode u 1 1 • mat (dBody d)) := by
  rw [decode_entry]
  unfold decode body
  rw [map_add dBody, add_right_comm, map_add, size_add, mul_add, Real.exp_add]
  module

theorem paint_spec {J : Mat 4 4} {g : T} (hJ : J.det ≠ 0) (hg : Sliced (pull (mat g) J)) (d : T) :
    pull (mat (paint (J, J⁻¹) g d)) J = decode (encode (pull (mat g) J) + d) := by
  rw [decode_add, decode_encode_sliced hg, paint, Prod.fst, Prod.snd, map_smul, map_add, map_smul,
    mat_ten_of_isSymm ((isSymm_mat _).pull _),
    smul_pull, add_pull, smul_pull, pull_inv_pull _ hJ]

theorem paintSec_exists : ∃ F : Frame × T × T × T × T → T,
    ContDiff ℝ ∞ F ∧
    ∀ J g p q d (t : ℝ), q - p = t • d →
      paint J g q - paint J g p = t • F (J, g, p, q, d) := by
  obtain ⟨S, hs, e, -⟩ := PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ
    (Subset.refl _) paint_cd.contDiffOn
  refine ⟨fun z => S ((z.1, z.2.1, z.2.2.2.1), (z.1, z.2.1, z.2.2.1))
    (0, 0, z.2.2.2.2), ?_, ?_⟩
  · refine (hs.comp ?_).clm_apply ?_ <;> fun_prop
  · intro J g p q d t he
    have a := e (J, g, q) (mem_univ _) (J, g, p) (mem_univ _)
    rwa [show (J, g, q) - (J, g, p) = t • (0, 0, d) from Prod.ext (by simp)
      (Prod.ext (by simp) he), map_smul] at a

/-- Smoothly factor differences across chords in code space. -/
def paintSec : Frame × T × T × T × T → T := paintSec_exists.choose

theorem paintSec_cd : ContDiff ℝ ∞ paintSec := paintSec_exists.choose_spec.1

theorem paintSec_spec (J : Frame) (g : T) {p q d : T} {t : ℝ} (h : q - p = t • d) :
    paint J g q - paint J g p = t • paintSec (J, g, p, q, d) :=
  paintSec_exists.choose_spec.2 J g p q d t h

lemma paintSec_pull {J : Mat 4 4} {g : T}
    (hJ : J.det ≠ 0) (hg : Sliced (pull (mat g) J)) (p d : T) :
    pull (mat (paintSec ((J, J⁻¹), g, p, p, d))) J =
      fderiv ℝ decode (encode (pull (mat g) J) + p) d := by
  let u := encode (pull (mat g) J)
  have hd : HasDerivAt (fun t : ℝ => u + (p + t • d)) d 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p).const_add u)
  have dd (v) : DifferentiableAt ℝ decode v :=
    (decode_cd (n := 1) contDiffAt_id).differentiableAt (by decide)
  have hh := ((dd _).hasFDerivAt.comp_hasDerivAt 0 hd).tendsto_slope
  simp only [Function.comp_def, zero_smul, add_zero] at hh
  have hc : Continuous (fun t : ℝ => pull (mat (paintSec ((J, J⁻¹), g, p, p + t • d, d))) J) := by
    refine (mat.continuous.comp (paintSec_cd.continuous.comp ?_)).pull continuous_const
    fun_prop
  have ht := hc.tendsto 0
  simp only [zero_smul, add_zero] at ht
  refine tendsto_nhds_unique_of_eventuallyEq (ht.mono_left nhdsWithin_le_nhds) hh ?_
  filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
  rw [slope_def_module, sub_zero, zero_smul, add_zero,
    ← paint_spec hJ hg, ← paint_spec hJ hg, ← sub_pull, ← map_sub,
    paintSec_spec (d := d) _ _ (add_sub_cancel_left _ _), map_smul, smul_pull, inv_smul_smul₀ ne]

end

/-- Verifying speaker vacuum in Cartesian coordinates. -/
theorem speak_E [GeometryAPI] [CurvatureAPI] {S : Speaker} {g : Fabric} {f : V 4 → V 4} {z : V 4}
    (hf : ContDiffAt ℝ 3 f z) (hJ : (jacmat f z).det ≠ 0)
    (hg : ContDiffAt ℝ 2 g (f z)) (hs : Sliced (met g (f z)))
    (he : met S.phys =ᶠ[𝓝 z] Coord.pullback f (met g)) :
    S.E z = 0 ↔ Coord.ricci (met g) (f z) = 0 := by
  have c : ContDiffAt ℝ 2 S.phys z := by
    have jm := hf.jacmat (r := 2) (by decide)
    have cc : ContDiffAt ℝ 2 (Coord.pullback f (met g)) z := (jm.matrix_transpose.matrix_mul
      (mat.contDiff.contDiffAt.comp z (hg.comp z (hf.of_le (by decide))))).matrix_mul jm
    refine (ten.contDiff.contDiffAt.comp z cc).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    rw [Function.comp_apply, ← hy, met, ten_mat]
  have d : (met S.phys z).det ≠ 0 := he.eq_of_nhds ▸ pull_det_ne hs.det_ne hJ
  rw [Speaker.E, ein_zero c d, zero_smul]
  change Coord.ricci (met S.phys) z = 0 ↔ _
  rw [Coord.ricci_congr he,
    (show Coord.IsMetricAt 2 (met g) (f z) from mat_isMetricAt hg hs.det_ne).ricci_pullback hf hJ,
    Coord.pullback, ← pull_eq_iff hJ (g := Coord.ricci (met g) (f z)), zero_pull]

/-! ## Gluing across the rim -/

section

def rimCut (z : V 3) : ℝ := Real.smoothTransition (2000 * (0.124 ^ 2 - rad z ^ 2))

theorem rimCut_zero {z : V 3} (hz : 0.124 ≤ rad z) : rimCut z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem rimCut_one {z : V 3} (hz : rad z ≤ 0.121) : rimCut z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [rad_nonneg z])

theorem rimCut_cd : ContDiff ℝ ∞ rimCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_sq_rad))

/-- Insert on each side, fading out toward the rim. -/
def layOn (F : Bool → Fabric) (x : V 4) : T :=
  if x = 0 then 0 else
    let b := (exists_side x).choose
    rimCut (sp (getAt b x)) • F b (getAt b x)

variable {x : V 4} {b : Bool}

theorem layOn_origin (F : Bool → Fabric) : layOn F 0 = 0 :=
  ite_eq_left rfl

theorem rimCut_rim (hx : x ≠ 0) (hq : |x 0| ≤ rad (sp x)) (b : Bool) :
    rimCut (sp (getAt b x)) = 0 := by
  simpa [getAt, taus] using rimCut_zero (near_rim hx hq b).2.1

theorem layOn_broad (F : Bool → Fabric) (hq : |x 0| ≤ rad (sp x)) :
    layOn F x = 0 := by
  unfold layOn
  split_ifs with h
  · rfl
  · simp only [rimCut_rim h hq, zero_smul]

theorem layOn_local (hx : x ≠ 0) (hb : side b x) :
    ∀ᶠ y in 𝓝 x, ∀ F : Bool → Fabric,
      layOn F y = rimCut (sp (getAt b y)) • F b (getAt b y) := by
  by_cases h : x 0 = 0
  · have hs : sp x ≠ 0 := by
      intro H
      apply hx
      rw [← tx_sp x, H, h]
      simp
    have he : |x 0| < rad (sp x) := by
      rw [h, abs_zero]
      exact lt_of_le_of_ne (rad_nonneg _) (Ne.symm (rad_eq_zero.not.mpr hs))
    filter_upwards [eventually_ne_nhds hx,
      (isOpen_lt (continuous_apply _).abs (continuous_rad.comp continuous_sp)).mem_nhds he]
      with y hy hq F
    rw [layOn_broad F hq.le, rimCut_rim hy hq.le, zero_smul]
  · have ho : ¬side (!b) x := by
      cases b
      · exact fun h' => h (le_antisymm hb h')
      · exact fun h' => h (le_antisymm h' hb)
    filter_upwards [eventually_ne_nhds hx, (isClosed_side _).isOpen_compl.mem_nhds ho]
      with y hy ho F
    have hh : (exists_side y).choose = b := by
      by_contra ne
      exact ho ((Bool.eq_not_of_ne ne) ▸ (exists_side y).choose_spec)
    rw [layOn, ite_eq_right hy, hh]

theorem layOn_eq (hx : x ≠ 0) (hb : side b x) (F : Bool → Fabric) :
    layOn F x = rimCut (sp (getAt b x)) • F b (getAt b x) :=
  (layOn_local hx hb).self_of_nhds F

end

section

open Speaker (Delta)

def frames (b : Bool) (y : V 4) : Frame := (putJac b y, (putJac b y)⁻¹)

/-- Splice the two emitted metrics into an ambient metric. -/
def splice (g : Fabric) (p : Bool → Delta) : Fabric :=
  g + layOn fun b y =>
    paint (frames b y) (g (putAt b y)) ((p b).uncurry y) - g (putAt b y)

/-- Chord slope of a splice. -/
def spliceSlope (g : Fabric) (p q d : Bool → Delta) : Fabric :=
  layOn fun b y => paintSec (frames b y, g (putAt b y),
    (p b).uncurry y, (q b).uncurry y, (d b).uncurry y)

variable {x : V 4} {b : Bool} {p q d : Bool → Delta}

theorem splice_origin (g : Fabric) (p : Bool → Delta) : splice g p 0 = g 0 := by
  rw [splice, Pi.add_apply, layOn_origin, add_zero]

theorem splice_zero (g : Fabric) : splice g 0 = g := by
  ext x : 1
  have e (z : V 4) : (0 : Delta).uncurry z = 0 := rfl
  simp [splice, layOn, e, paint_zero]

theorem splice_wing (g : Fabric) (hb : side b x) (he : p b = q b) :
    splice g p x = splice g q x := by
  by_cases hz : x = 0
  · rw [hz, splice_origin, splice_origin]
  · simp only [splice, Pi.add_apply, layOn_eq hz hb, he]

theorem spliceSlope_spec (g : Fabric) {t : ℝ} (hx : x ≠ 0) (hb : side b x)
    (he : (q b).uncurry (getAt b x) - (p b).uncurry (getAt b x) =
      t • (d b).uncurry (getAt b x)) :
    splice g q x - splice g p x = t • spliceSlope g p q d x := by
  simp only [splice, spliceSlope, Pi.add_apply, layOn_eq hx hb]
  rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, paintSec_spec _ _ he, smul_comm]

theorem side.time (hb : side b x) (hx : x ≠ 0) : getAt b x 0 = logSize x := by
  simp [logSize_eq hx hb, getAt, taus]

theorem spliceSlope_slab (g : Fabric) {t U : ℝ} (hx : x ∈ lens U)
    (he : ∀ b (y : V 4), y 0 < U →
      (q b).uncurry y - (p b).uncurry y = t • (d b).uncurry y) :
    splice g q x - splice g p x = t • spliceSlope g p q d x := by
  obtain ⟨b, hb⟩ := exists_side x
  exact spliceSlope_spec g hx.1 hb (he b _ (by rw [hb.time hx.1]; exact hx.2))

end

/-! ## Continuity -/

open Speaker (Delta)

section
variable {ι : Type*} {l : Filter ι} {n : ℕ} {x : V 4} {b : Bool}

lemma small_cast (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma layOn_tends (hx : x ≠ 0) (hb : side b x)
    {F : ι → Bool → Fabric} {f : Bool → Fabric}
    (h : TendsCAt n l (fun i => F i b) (f b) (getAt b x)) :
    TendsCAt n l (fun i => layOn (F i)) (layOn f) x := by
  have hg := (contDiffAt_getAt (hb.mem_port hx)).of_le (small_cast n)
  have hf := ((rimCut_cd.comp contDiff_sp).of_le (small_cast n)).contDiffAt
    (x := getAt b x)
  refine (hg.tendsCAt.andThen (hf.tendsCAt.smul h)).congr ?_ ?_
  · exact (tendsto_snd.eventually (layOn_local hx hb)).mono fun _ e => (e _).symm
  · exact (layOn_local hx hb).mono fun _ e => (e _).symm

lemma cd_frames (n : ℕ) (b : Bool) (y : V 4) : ContDiffAt ℝ n (frames b) y :=
  let h := ((contDiff_putJac b).of_le (small_cast n)).contDiffAt (x := y)
  h.prodMk (h.matrix_inv (putJac_det _ _))

lemma put_tends (hx : x ≠ 0) (hb : side b x)
    {g : Fabric} {G : ι → Fabric} (hg : TendsCAt n l G g x) :
    TendsCAt n l (fun i => G i ∘ putAt b) (g ∘ putAt b) (getAt b x) := by
  refine ((contDiff_putAt b).of_le (small_cast n)).contDiffAt.tendsCAt.andThen ?_
  rwa [putAt_getAt (hb.mem_port hx)]

/-- Convergence of increments at points of given chamber time. -/
def AtTime (n : ℕ) (l : Filter ι) (P : ι → Bool → Delta) (p : Bool → Delta) (t : ℝ) : Prop :=
  ∀ b (y : V 4), y 0 = t →
    TendsCAt n l (fun i => (P i b).uncurry) (p b).uncurry y

variable {g : Fabric} {G : ι → Fabric} {p q d : Bool → Delta} {P Q D : ι → Bool → Delta}

theorem splice_tends (hx : x ≠ 0) (hg : TendsCAt n l G g x) (hp : AtTime n l P p (logSize x)) :
    TendsCAt n l (fun i => splice (G i) (P i)) (splice g p) x := by
  obtain ⟨b, hb⟩ := exists_side x
  have ht := put_tends hx hb hg
  have h := ht.prodMk (hp b _ (hb.time hx))
  exact hg.add (layOn_tends hx hb
    ((((cd_frames n b _).tendsCAt.prodMk h).post
      ((paint_cd.of_le (small_cast n)).contDiffAt)).sub ht))

theorem spliceSlope_tends (hx : x ≠ 0) (hg : TendsCAt n l G g x)
    (hp : AtTime n l P p (logSize x)) (hq : AtTime n l Q q (logSize x))
    (hd : AtTime n l D d (logSize x)) :
    TendsCAt n l (fun i => spliceSlope (G i) (P i) (Q i) (D i)) (spliceSlope g p q d) x := by
  obtain ⟨b, hb⟩ := exists_side x
  have e := hb.time hx
  have h := (put_tends hx hb hg).prodMk
    ((hp b _ e).prodMk ((hq b _ e).prodMk (hd b _ e)))
  exact layOn_tends hx hb (((cd_frames n b _).tendsCAt.prodMk h).post
    ((paintSec_cd.of_le (small_cast n)).contDiffAt))

end

theorem splice_dy (g : Fabric) (p : Bool → Delta) (k : ℤ) :
    splice g p ∘ dy k =
      splice (g ∘ dy k) (fun b => (p b).advance (shift k)) := by
  funext x
  by_cases hx : x = 0
  · subst x; simp [dy, splice_origin]
  obtain ⟨b, hb⟩ := exists_side x
  rw [Function.comp_apply, splice, splice, Pi.add_apply, Pi.add_apply,
    layOn_eq ((dy_eq_zero k).not.mpr hx) (hb.dy k), layOn_eq hx hb,
    getAt_dy (hb.mem_port hx), sp_add, sp_tx, add_zero, frames, putJac_shift, putAt_dy]
  rw [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  rfl

/-! ## The chamber of a sound metric -/

section

open scoped _root_.Matrix

variable {b : Bool} {g : Fabric} {y : V 4}

theorem put_side (hy : rad (sp y) ≤ 0.125) : side b (putAt b y) :=
  side_into.mpr (by simpa using hy)

theorem put_size (b : Bool) (hy : rad (sp y) ≤ 0.125) :
    logSize (putAt b y) = y 0 := by
  rw [← (put_side hy).time (putAt_ne _ _), getAt_putAt]

theorem put_lens {U : ℝ} (b : Bool) (hy : rad (sp y) ≤ 0.125) (ht : y 0 < U) :
    putAt b y ∈ lens U :=
  ⟨putAt_ne _ _, by rwa [put_size _ hy]⟩

lemma grad_radial (hs : sp y ≠ 0) :
    grad (fun x : V 4 => rad (sp x)) y = (rad (sp y))⁻¹ • tx 0 (sp y) := by
  refine ext_dot fun v => ?_
  rw [dotProduct_comm, show v ⬝ᵥ grad (fun x => rad (sp x)) y =
    fderiv ℝ (rad ∘ spCLM 3) y v by rw [fderiv_apply_eq_sum_pd]; rfl]
  change spCLM 3 y ≠ 0 at hs
  rw [fderiv_comp y (differentiableAt_rad hs) (spCLM 3).differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, fderiv_rad hs,
    dir, smul_dotProduct, smul_dotProduct]
  conv_rhs => rw [dotProduct, Fin.sum_univ_succ, tx_zero, zero_mul, zero_add]
  rfl

/-- Slicing and strict inflow in outward chamber coordinates. -/
theorem Tempered.flow (h : Tempered g (putAt b y)) (hs : Sliced (met g (putAt b y)))
    (hy : rad (sp y) ≤ 0.125) :
    Sliced (gout b g y) ∧ (0.112 ≤ rad (sp y) →
      (Cone.ofSlice (gout b g y)).temporal (-grad (fun x => rad (sp x)) y)) := by
  let c := ori .i (PRS.face b g) (taus y)
  let e : V 4 := Pi.single 0 1
  have hc : c.Good :=
    ((sliced_face b g (place_ne .i (taus y))).mpr hs).good.pull (frame_det _ _)
  obtain ⟨he, hr⟩ := h b (taus y) rfl (by simpa using hy)
  rw [sp_taus] at hr
  let d := (c.pull tausMat).reverse
  have hd : d.Good := (hc.pull tausMat_det).reverse
  have dg : gout b g y = d.g := gout_eq ..
  have transport {v} (hv : c.temporal v) : d.temporal (-taus v) := by
    have := (c.pull_temporal tausMat_det).mpr hv
    rw [show tausMatᵀ = tausMat by simp [tausMat], tausMat_mulVec] at this
    unfold d
    rw [Cone.reverse_temporal, neg_neg]; exact this
  have ht : d.temporal e := by
    have : -taus e = e := by
      ext i
      cases i using Fin.cases <;> simp [e, taus, sp]
    rw [← this]; exact transport he
  rw [dg, hd.slice_eq ht]
  refine ⟨hd.sliced ht, fun hy => ?_⟩
  have hr0 : 0 < rad (sp y) := by linarith
  rw [grad_radial (rad_pos_iff.mp hr0), ← smul_neg]
  exact (show d.temporal _ by simpa using transport (hr hy)).smul (inv_pos.mpr hr0)

variable {n : ℕ∞ω} {U : ℝ}

theorem Sound.gout_slice (h : Sound n g (lens U))
    (b : Bool) (ht : y 0 < U) (hy : rad (sp y) ≤ 0.125) :
    Sliced (gout b g y) :=
  let hx := put_lens b hy ht
  ((h.tempered _ hx).flow (h.sliced _ hx) hy).1

theorem splice_put (g : Fabric) (p : Bool → Delta) (b : Bool) (hy : rad (sp y) ≤ 0.121) :
    splice g p (putAt b y) = paint (frames b y) (g (putAt b y)) ((p b).uncurry y) := by
  rw [splice, Pi.add_apply, layOn_eq (putAt_ne b y) (put_side (hy.trans (by norm_num))),
    getAt_putAt, rimCut_one hy, one_smul, add_sub_cancel]

theorem phys_put (h : Sound n g (lens U)) (p : Bool → Delta)
    (d : VField) (b : Bool) (ht : y 0 < U) (hy : rad (sp y) ≤ 0.121) :
    Coord.pullback (putAt b) (met (splice g p)) y =
      met (((lensSpeaker b g d).plus (p b)).phys) y := by
  have e : ((lensSpeaker b g d).plus (p b)).u.uncurry y =
      outU b g y + (p b).uncurry y :=
    congrArg (· + (p b).uncurry y) (lensSpeaker_u_eq b g d hy).eq_of_nhds
  rw [pull_putAt, gout, met, met, Speaker.phys, e, mat_phys,
    splice_put _ _ _ hy, frames,
    paint_spec (putJac_det b y) (h.gout_slice b ht (hy.trans (by norm_num)))]
  rfl

theorem spliceSlope_put (h : Sound n g (lens U)) (p d : Bool → Delta)
    (v : VField) (b : Bool) (ht : y 0 < U) (hy : rad (sp y) ≤ 0.121) :
    Coord.pullback (putAt b) (met (spliceSlope g p p d)) y =
      Real.exp (Speaker.sigma y) • fderiv ℝ decode
        (((lensSpeaker b g v).plus (p b)).u.uncurry y) ((d b).uncurry y) := by
  have hz : rad (sp y) ≤ 0.125 := hy.trans (by norm_num)
  have e : ((lensSpeaker b g v).plus (p b)).u.uncurry y =
      outU b g y + (p b).uncurry y :=
    congrArg (· + (p b).uncurry y) (lensSpeaker_u_eq b g v hy).eq_of_nhds
  rw [pull_putAt, gout, met, spliceSlope, layOn_eq (putAt_ne _ _) (put_side hz), getAt_putAt,
    rimCut_one hy, one_smul, frames,
    paintSec_pull (putJac_det b y) (h.gout_slice b ht hz), e]
  rfl

theorem splice_rim (g : Fabric) (p : Bool → Delta) {x : V 4} (hx : x ∈ lens U)
    (hb : side b x) (hy : 0.12 < rad (sp (getAt b x)))
    (hs : Speaker.Supported (Iio U) (p b)) :
    splice g p =ᶠ[𝓝 x] g := by
  have ht : getAt b x 0 < U := by rw [hb.time hx.1]; exact hx.2
  have ho : sp (getAt b x) ∈ Ha.outer 0.12 := by
    have : rad (sp (getAt b x)) ≤ 0.125 := by simpa [getAt] using hb.rad_le hx.1
    rwa [Ha.mem_outer,
      (Ha.eventuallyEq_torRad (this.trans_lt (by norm_num))).eq_of_nhds]
  have c := (contDiffAt_getAt (hb.mem_port hx.1)).continuousAt
  filter_upwards [layOn_local hx.1 hb,
    (continuousAt_pi.mp c 0).eventually (gt_mem_nhds ht),
    (continuous_sp.continuousAt.comp c).eventually ((Ha.tor_outer _).isOpen.eventually_mem ho)]
    with z hlay hz hzo
  have hz0 : (p b).uncurry (getAt b z) = 0 := hs _ hz _ hzo
  rw [splice, Pi.add_apply, hlay, hz0, paint_zero, sub_self, smul_zero, add_zero]

variable [GeometryAPI] [CurvatureAPI]

lemma E_put (h : Sound n g (lens U)) (p : Bool → Delta) (d : VField)
    (ht : y 0 < U) (hy : rad (sp y) < 0.121)
    (hg : ContDiffAt ℝ 2 (splice g p) (putAt b y)) (hs : Sliced (met (splice g p) (putAt b y))) :
    ((lensSpeaker b g d).plus (p b)).E y = 0 ↔ Coord.ricci (met (splice g p)) (putAt b y) = 0 := by
  refine speak_E ((contDiff_putAt b).contDiffAt.of_le (by decide))
    (jac_putAt_det _ _) hg hs ?_
  filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds ht),
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hy)]
    with z ht hz
  exact (phys_put h p d b ht hz.le).symm

theorem lensSpeaker_E (h : Sound 2 g (lens U)) (d : VField)
    (b : Bool) (ht : y 0 < U) (hy : rad (sp y) < 0.121) :
    (lensSpeaker b g d).E y = 0 := by
  have hx := put_lens b (hy.le.trans (by norm_num)) ht
  have := E_put (b := b) h 0 d ht hy
  rw [splice_zero, Pi.zero_apply, Speaker.plus_zero] at this
  exact (this (h.cd _ hx) (h.sliced _ hx)).mpr (h.vac _ hx)

theorem splice_vac (h : Sound n g (lens U)) {p : Bool → Delta} {k : ℕ} {d : VField}
    (he : ∀ b, (lensSpeaker b g d).Emits k (Iio U) (p b))
    {x : V 4} (hx : x ∈ lens U)
    (hc : ContDiffAt ℝ 2 (splice g p) x)
    (hs : Sliced (met (splice g p) x)) :
    Coord.ricci (met (splice g p)) x = 0 := by
  obtain ⟨b, hb⟩ := exists_side x
  have hp := hb.mem_port hx.1
  have e := putAt_getAt hp
  have ht : getAt b x 0 < U := by rw [hb.time hx.1]; exact hx.2
  rcases lt_or_ge (rad (sp (getAt b x))) 0.121 with hy | hy
  · have ev := E_put (b := b) h p d ht hy
    rw [e] at ev
    exact (ev hc hs).mp ((he b).vac.ein _ ht hy)
  refine (Coord.ricci_congr ?_).trans (h.vac x hx)
  exact (splice_rim g p hx hb (lt_of_lt_of_le (by norm_num) hy) (he b).supp).mono
    fun _ he => congrArg _ he

end

/-! ## Transmission -/

section
variable {g : Fabric} {d : VField} {k : ℕ} {U : ℝ}

theorem lensSpeaker_conv {ι : Type} {l : Filter ι} {G : ι → Fabric} {D : ι → VField}
    (b : Bool) (h : Sound ↑(k + 1 : ℕ) g (lens U))
    (hg : TendsCOn ↑(k + 1 : ℕ) l G g (lens U)) (hd : TendsCOn k l D d (lens U)) :
    Speaker.Converge k l (fun i => lensSpeaker b (G i) (D i)) (lensSpeaker b g d) (Iio U) := by
  rw [Nat.cast_add, Nat.cast_one] at hg
  have hy y : rad (sp (pressAt y)) ≤ 0.125 := (pressAt_range y).le.trans (by norm_num)
  have hk := small_cast k
  have hp := pressAt_cd.of_le hk
  constructor <;> intro y hz
  all_goals
    have ht : pressAt y 0 < U := (pressAt_time y).trans_lt hz
    have hx := put_lens b (hy y) ht
  · exact hp.contDiffAt.tendsCAt.andThen
      (tendsCAt_outU hk (h.gout_slice b ht (hy y)) ((hg _ hx).of_le le_self_add))
  · have gau := tendsCAt_gau hx.1 (h.sliced _ hx).det_ne (hd _ hx) (hg _ hx)
    exact hp.contDiffAt.tendsCAt.andThen (tendsCAt_outS hk (hd _ hx) gau.neg)

theorem lensSpeaker_gauge [CovAPI] (h : Sound 2 g (lens U)) (d : VField)
    (b : Bool) {y : V 4} (ht : y 0 < U) (hy : rad (sp y) < 0.121) :
    (lensSpeaker b g d).C y = 0 := by
  have hz : rad (sp y) ≤ 0.125 := hy.le.trans (by norm_num)
  have he : (lensSpeaker b g d).env y = House.outParam b d (-gau d g) 0 y := by
    rw [Speaker.env, House.outParam, params, params, WJ.j1_congr (lensSpeaker_p_eq b g d hy.le),
      lensStress, Pi.zero_apply, Pi.zero_apply, Matrix.mulVec_zero]
    rfl
  rw [Speaker.C, Speaker.state, he, WJ.j1_congr (lensSpeaker_u_eq b g d hy.le)]
  exact out_C_zero (h.gout_slice b ht hz) ((h.cd _ (put_lens b hz ht)).of_le (by decide)) d 0

theorem lensSpeaker_advance (b : Bool) (g : Fabric) (d : VField) (k : ℤ) :
    (lensSpeaker b g d).advance (shift k) = lensSpeaker b (g ∘ dy k) (d ∘ dy k) := by
  have e : gau (d ∘ dy k) (g ∘ dy k) = recenter k (gau d g) :=
    gau_dilate (zpow_pos (by norm_num : 0 < (2 : ℝ)) k) d g
  unfold Speaker.advance lensSpeaker Ground.advance
  refine congrArg₂ Speaker.mk (funext fun t => funext fun x => ?_) (funext fun t => funext fun x => ?_)
  · dsimp only
    rw [← Ground.tx_add_time, outU_dy]; rfl
  · dsimp only
    rw [← Ground.tx_add_time, outS_dy, map_neg, e]; rfl

theorem lensSpeaker_valid (b : Bool) (h : Sound ↑(k + 1 : ℕ) g (lens U))
    (hd : ∀ x ∈ lens U, ContDiffAt ℝ k d x) :
    (lensSpeaker b g d).Valid k (Iio U) := by
  have ht := lensSpeaker_conv (l := (atTop : Filter ℕ)) b h
    (fun x hx => (h.cd x hx).tendsCAt) (fun x hx => (hd x hx).tendsCAt)
  refine ⟨fun _ ht' _ => (ht.u _ ht').contDiffAt,
    fun _ ht' _ => (ht.p _ ht').contDiffAt,
    fun t _ x n => congrArg (outU b g ∘ tx t) (press_spec.per x n),
    fun t _ x n => congrArg (outS b d (-gau d g) ∘ tx t) (press_spec.per x n), ?_, ?_⟩
  · intro z hz
    rw [lensSpeaker_u, Function.comp_apply]
    exact good_encode (h.gout_slice b (by simpa using hz)
      ((pressAt_range _).le.trans (by norm_num)))
  · intro z hz hr
    have hy : rad (sp z) ≤ 0.125 := hr.trans_le (by norm_num)
    have hx := put_lens b hy hz
    have flow := (h.tempered _ hx).flow (h.sliced _ hx) hy
    rw [Ha.met, (lensSpeaker_u_eq b g d (hr.trans_le (by norm_num))).eq_of_nhds,
      outU, decode_encode_sliced flow.1]
    exact flow.2 (by rw [hr]; norm_num)

theorem lensSpeaker_vac [CovAPI] [GeometryAPI] [CurvatureAPI] (b : Bool) (h : Sound 2 g (lens U)) (d) :
    (lensSpeaker b g d).Vac (Iio U) :=
  ⟨fun _ ht => lensSpeaker_E h d b ht, fun _ ht => lensSpeaker_gauge h d b ht⟩

theorem lensSpeaker_global (b : Bool) {ι : Type} {l : Filter ι}
    {G : ι → Fabric} {D : ι → VField} (h : Sound ↑(k + 1 : ℕ) g X)
    (hg : TendsCOn ↑(k + 1 : ℕ) l G g X) (hd : TendsCOn k l D d X) :
    Speaker.Converge k l (fun i => lensSpeaker b (G i) (D i)) (lensSpeaker b g d) univ :=
  let conv (U) := lensSpeaker_conv (U := U) b (h.mono lens_subset_X)
    (fun x hx => hg x hx.1) (fun x hx => hd x hx.1)
  ⟨fun z _ => (conv (z 0 + 1)).u z (lt_add_one (z 0)),
    fun z _ => (conv (z 0 + 1)).p z (lt_add_one (z 0))⟩

theorem lensSpeaker_periodic (b : Bool) {p : ℕ} (hg : Echo p g) (hd : Echo p d) :
    (lensSpeaker b g d).Periodic (shift p) := by
  have e := lensSpeaker_advance b g d p
  rw [show g ∘ dy p = g from funext hg, show d ∘ dy p = d from funext hd] at e
  exact ⟨fun t => congrArg (fun S => S.u t) e, fun t => congrArg (fun S => S.p t) e⟩

end

public theorem transmission [CovAPI] [GeometryAPI] [CurvatureAPI] : TransmissionAPI := by
  constructor
  intro b g d k p hk hg hd eg ed
  have h (U : ℝ) := lensSpeaker_valid b (U := U) (hg.mono lens_subset_X)
    (fun x hx => hd x hx.1)
  have hk' : (2 : ℕ∞ω) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast show 2 ≤ k + 1 by omega
  have v (U : ℝ) := lensSpeaker_vac b (U := U)
    ((hg.of_le hk').mono lens_subset_X) d
  exact ⟨lensSpeaker_periodic b eg ed,
    ⟨fun t _ => (h (t + 1)).cd t (lt_add_one t), fun t _ => (h (t + 1)).pcd t (lt_add_one t),
     fun t _ => (h (t + 1)).per t (lt_add_one t), fun t _ => (h (t + 1)).pper t (lt_add_one t),
     fun z _ => (h (z 0 + 1)).good z (lt_add_one (z 0)),
     fun z _ => (h (z 0 + 1)).inflow z (lt_add_one (z 0))⟩,
    ⟨fun z _ => (v (z 0 + 1)).ein z (lt_add_one (z 0)),
     fun z _ => (v (z 0 + 1)).gauge z (lt_add_one (z 0))⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Rect.transmission

end

open _root_.Set _root_.Filter Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Speaker (Album Chords Delta)
open G (Pair Label)
open scoped Bow

section

/-!
# Moving a smooth profile on a scheduled track

For gauge settings in this version of PRS VI.D. Unlike the geometry, this profile
is free; in particular it can be blended directly on strips in log-radius.
The old profile agrees *exactly* with the station profile in the deep tail;
do the same for the new ones. This lets us use only fixed-strip blends, with
arbitrarily smooth output even though the station *motion* is only continuous
through some finite order.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d D : V 4 → E}

/-- Smooth profile on punctured spacetime, anchored in the deep tail. -/
structure Profile (d D : V 4 → E) : Prop where
  cd : ∀ x ∈ X, ContDiffAt ℝ ∞ d x
  tail : d =ᶠ[𝓝[≠] 0] D

namespace Profile

variable {x : V 4} {p : ℕ}

def ratio (p : ℕ) (x : V 4) : ℝ := ell x / Cyl.shift p

lemma ratio_cd (hx : x ∈ X) : ContDiffAt ℝ ∞ (ratio p) x :=
  (contDiffAt_ell hx).div_const _

lemma ratio_dy (hx : x ∈ X) (hp : 0 < p) (k : ℤ) :
    ratio p (dy (k * p) x) = ratio p x + k := by
  have hp' : Cyl.shift p ≠ 0 := (shift_pos (by exact_mod_cast hp)).ne'
  rw [ratio, ratio, ell_dy hx, shift_mul, add_div, mul_div_cancel_right₀ _ hp']

def fade (t : ℝ) := Real.smoothTransition (3 * t - 1)

lemma fade_cd : ContDiff ℝ ∞ fade :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Blend successive samples on integer strips of a real coordinate. -/
def strip (t : ℝ) (f : ℤ → E) : E :=
  f ⌊t⌋ + fade (t - ⌊t⌋) • (f (⌊t⌋ + 1) - f ⌊t⌋)

lemma strip_eq {t : ℝ} {k : ℤ}
    (ht : t ∈ Ioo ((k : ℝ) - 1 / 3) ((k : ℝ) + 1)) (f : ℤ → E) :
    strip t f = f k + fade (t - k) • (f (k + 1) - f k) := by
  rcases le_or_gt (k : ℝ) t with h | h
  · rw [strip, Int.floor_eq_iff.mpr ⟨h, ht.2⟩]
  have hf : ⌊t⌋ = k - 1 := by
    rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact ⟨by linarith only [ht.1], h⟩
  have ha : fade (t - (k - 1)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [ht.1])
  have hb : fade (t - k) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith only [h])
  rw [strip, hf, sub_add_cancel, Int.cast_sub, Int.cast_one, ha, hb, one_smul, zero_smul,
    add_sub_cancel, add_zero]

lemma strip_add (t : ℝ) (k : ℤ) (f : ℤ → E) :
    strip (t + k) f = strip t (fun i => f (k + i)) := by
  rw [strip, strip, Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub,
    add_comm ⌊t⌋ k, add_assoc]

def blend (p : ℕ) (f : ℤ → V 4 → E) (x : V 4) : E :=
  strip (ratio p x) (fun k => f k x)

variable {ι : Type*} {L : Filter ι} {n : ℕ∞ω}

lemma blend_tends (p : ℕ) (hx : x ∈ X) (hn : n ≤ ∞)
    {f : ι → ℤ → V 4 → E} {F : ℤ → V 4 → E}
    (h : ∀ k, TendsCAt n L (fun i => f i k) (F k) x) :
    TendsCAt n L (fun i => blend p (f i)) (blend p F) x := by
  let k := ⌊ratio p x⌋
  have hr : ratio p x ∈ Ioo ((k : ℝ) - 1 / 3) ((k : ℝ) + 1) :=
    ⟨(sub_lt_self _ (by norm_num)).trans_le (Int.floor_le _), Int.lt_floor_add_one _⟩
  have hc := ratio_cd (p := p) hx
  have he := hc.continuousAt.tendsto.eventually (isOpen_Ioo.eventually_mem hr)
  have hd : ContDiffAt ℝ n (fun y => fade (ratio p y - k)) x :=
    (fade_cd.contDiffAt.comp x (hc.sub contDiffAt_const)).of_le hn
  apply ((h k).add (hd.tendsCAt.smul ((h (k + 1)).sub (h k)))).congr
  · filter_upwards [tendsto_snd.eventually he] with z hz
    exact (strip_eq hz (fun k => f z.1 k z.2)).symm
  · filter_upwards [he] with y hy using (strip_eq hy (fun k => F k y)).symm

lemma blend_const (p : ℕ) (d : V 4 → E) : blend p (fun _ => d) = d := by
  funext x
  simp only [blend, strip, sub_self, smul_zero, add_zero]

lemma blend_cd (p : ℕ) (hx : x ∈ X) {F : ℤ → V 4 → E}
    (hc : ∀ k, ContDiffAt ℝ ∞ (F k) x) :
    ContDiffAt ℝ ∞ (blend p F) x :=
  (blend_tends (L := pure ()) (f := fun _ => F) p hx le_rfl
    (fun k => (hc k).tendsCAt)).contDiffAt

lemma blend_dy (hp : 0 < p) (hx : x ∈ X) {F : ℤ → V 4 → E}
    (he : ∀ k, Echo p (F k)) (k : ℤ) :
    blend p F (dy (k * p) x) = blend p (fun j => F (k + j)) x := by
  rw [blend, ratio_dy hx hp, strip_add, blend]
  exact congrArg _ (funext fun j => (he _).int_mul k x)

lemma ratio_tail (hp : 0 < p) : Tendsto (ratio p) (𝓝[≠] 0) atBot := by
  have h : Tendsto (rad (n := 4)) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [rad_zero, X] using (continuous_rad.tendsto (0 : V 4)).mono_left
        (nhdsWithin_le_nhds (s := X))
    · filter_upwards [self_mem_nhdsWithin] with y hy using rad_pos_iff.mpr hy
  exact (Real.tendsto_log_nhdsGT_zero.comp h).atBot_div_const (shift_pos (by exact_mod_cast hp))

lemma blend_tail (hp : 0 < p) {F : ℤ → V 4 → E}
    (he : ∀ᶠ k in atBot, F k = D) :
    blend p F =ᶠ[𝓝[≠] 0] D := by
  obtain ⟨k, hk⟩ := eventually_atBot.1 he
  filter_upwards [(ratio_tail hp).eventually (eventually_lt_atBot (k : ℝ))] with y hy
  have hl : ⌊ratio p y⌋ < k := Int.floor_lt.mpr hy
  rw [blend, strip, hk _ hl.le, hk _ (Int.add_one_le_iff.mpr hl), sub_self, smul_zero, add_zero]

end Profile

variable {ι : Type*} {L : Filter ι}

/-! ## Translation facts -/

lemma tendsto_dy_down {k : ι → ℤ} (hk : Tendsto k L atBot) {x : V 4} (hx : x ∈ X) :
    Tendsto (fun z : ι × V 4 => dy (k z.1) z.2) (L ×ˢ 𝓝 x) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · rw [← zero_smul ℝ x]
    exact ((tendsto_pow_down hk).comp tendsto_fst).smul tendsto_snd
  · filter_upwards [tendsto_snd.eventually (isOpen_X.eventually_mem hx)] with z hz
    exact (dy_eq_zero _).not.mpr hz

variable {s : ℕ → ℤ → unitInterval}

lemma Schedule.shift_tendsto (hs : Schedule s) {k : ℕ → ℤ} {a : unitInterval}
    (h : Tendsto (fun i => s i (k i)) atTop (𝓝 a)) (j : ℤ) :
    Tendsto (fun i => s i (k i + j)) atTop (𝓝 a) := by
  induction j using Int.induction_on with
  | zero => simpa only [add_zero]
  | succ j ih =>
    refine ih.congr_dist ((hs.step fun i => k i + j).congr' ?_)
    exact .of_forall fun i => by beta_reduce; rw [add_assoc, dist_comm]
  | pred j ih =>
    refine ih.congr_dist ((hs.step fun i => k i + (-(j : ℤ) - 1)).congr' ?_)
    exact .of_forall fun i => by beta_reduce; rw [add_assoc, sub_add_cancel]

namespace Profile

variable {n : ℕ∞ω} {p : ℕ}

/-- Recenter a profile at ever smaller scales. -/
lemma recedes (hd : Profile d D) (hp : 0 < p)
    (hc : ∀ x ∈ X, ContDiffAt ℝ n D x) (he : Echo p D)
    {k : ι → ℤ} (hk : Tendsto k L atBot) :
    TendsCOn n L (fun i => d ∘ dy (k i * p)) D X := by
  intro x hx
  refine (hc x hx).tendsCAt.congr ?_ .rfl
  filter_upwards [(tendsto_dy_down (tendsto_down_mul hp hk) hx).eventually hd.tail]
    with z hz
  exact (he.int_mul _ _).symm.trans hz.symm

/-- Follow a prescribed schedule, including after any reindex on which
it is still a schedule. -/
lemma advance {W : unitInterval → V 4 → E}
    (hd : Profile d (W 0)) (hp : 0 < p)
    (hn : n ≤ ∞)
    (hc : ∀ a, ∀ x ∈ X, ContDiffAt ℝ ∞ (W a) x)
    (ht : ∀ a, TendsCOn n (𝓝 a) W (W a) X)
    (he : ∀ a, Echo p (W a))
    (hs : Schedule s) :
    ∃ f : ℕ → V 4 → E,
      (∀ i, Profile (f i) (W 1)) ∧
      TendsCOn n atTop f d X ∧
      ∀ j : ℕ → ℕ, Schedule (s ∘ j) →
        ∀ k : ℕ → ℤ, Tendsto k atTop atBot →
        ∀ a, Tendsto (fun i => s (j i) (k i)) atTop (𝓝 a) →
        TendsCOn n atTop (fun i => f (j i) ∘ dy (k i * p)) (W a) X := by
  let F (i : ℕ) (k : ℤ) := W (s i k)
  refine ⟨fun i x => (d x - W 0 x) + blend p (F i) x, ?_, ?_, ?_⟩
  · intro i
    constructor
    · exact fun x hx => ((hd.cd x hx).sub (hc _ x hx)).add (blend_cd p hx (fun _ => hc _ x hx))
    · have h : ∀ᶠ k in atBot, F i k = W 1 := (hs.tail i).mono fun _ hk => congrArg W hk
      filter_upwards [hd.tail, blend_tail hp h] with x h₁ h₂
      rw [h₁, h₂, sub_self, zero_add]
  · intro x hx
    have h : TendsCAt n atTop (fun i => blend p (F i)) (W 0) x := by
      rw [← blend_const p (W 0)]
      exact blend_tends p hx hn fun k => (ht 0 x hx).reindex (hs.fixed k)
    have hc' := ((hd.cd x hx).sub (hc 0 x hx)).of_le hn
    exact (hc'.tendsCAt.add h).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => sub_add_cancel _ _)
  · intro j hj k hk a ha x hx
    let F' (i : ℕ) (r : ℤ) := F (j i) (k i + r)
    have h : TendsCAt n atTop (fun i => blend p (F' i)) (W a) x := by
      rw [← blend_const p (W a)]
      exact blend_tends p hx hn fun r => (ht a x hx).reindex (hj.shift_tendsto ha r)
    refine h.congr ?_ .rfl
    filter_upwards [(tendsto_dy_down (tendsto_down_mul hp hk) hx).eventually hd.tail,
      tendsto_snd.eventually (isOpen_X.eventually_mem hx)] with z hz hz'
    rw [Function.comp_apply, hz, sub_self, zero_add]
    exact (blend_dy hp hz' (F := F (j z.1)) (fun _ => he _) _).symm

end Profile

/-! ## Asymptotic notation, sampling on periods -/

variable {n : ℕ∞ω}

lemma tends_zero_select {α : Type*} [Finite α] {f : α → ι → Fabric}
    {x : V 4} (h : ∀ a, TendsCAt n L (f a) 0 x) (r : ι → α) :
    TendsCAt n L (fun i => f (r i) i) 0 x where
  contDiffAt := contDiffAt_const
  eventually_contDiffAt hk hk' :=
    (eventually_all.mpr fun a => (h a).eventually_contDiffAt hk hk').mono
      fun z hz => hz (r z.1)
  tendsto_jet k hk := by
    intro s hs
    have hm (a : α) : ∀ᶠ z in L ×ˢ 𝓝 x,
        iteratedFDeriv ℝ k (f a z.1) z.2 ∈ s :=
      (h a).tendsto_jet k hk hs
    exact (eventually_all.mpr hm).mono fun z hz => hz (r z.1)

variable {g A : Fabric} {p : ℕ}

lemma Asym.on_period (h : Asym n g A) (hp : 0 < p)
    (he : Echo p A) (hc : ∀ x ∈ X, ContDiffAt ℝ n A x)
    {k : ι → ℤ} (hk : Tendsto k L atBot) :
    TendsCOn n L (fun i => g ∘ dy (k i * p)) A X := by
  intro x hx
  apply (((h x hx).reindex (tendsto_down_mul hp hk)).add
    (hc x hx).tendsCAt).congr
  · exact .of_forall fun z => by
      rw [Function.comp_apply, Pi.sub_apply, he.int_mul, sub_add_cancel, Function.comp_apply]
  · exact .of_forall fun _ => zero_add _

lemma asym_of_period (hp : 0 < p) (he : Echo p A)
    (h : TendsCOn n atBot (fun k => g ∘ dy (k * p)) A X) :
    Asym n g A := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq : Tendsto (fun k : ℤ => k / p) atBot atBot := tendsto_atBot.mpr fun b =>
    (eventually_lt_atBot _).mono fun _ hk => ((Int.ediv_lt_iff_lt_mul hp').mpr hk).le
  have hq' : TendsCOn n atBot (fun k => (g - A) ∘ dy (k / p * p)) 0 X := by
    intro x hx
    have hx' := (h x hx).reindex hq
    refine (hx'.sub hx'.contDiffAt.tendsCAt).congr ?_ (.of_forall fun _ => sub_self _)
    exact .of_forall fun z => by rw [Function.comp_apply, Function.comp_apply, Pi.sub_apply,
      he.int_mul]
  intro x hx
  let R := Ico (0 : ℤ) (p : ℤ)
  let r (k : ℤ) : R :=
    ⟨k % p, Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩
  let f (a : R) (k : ℤ) := ((g - A) ∘ dy (k / p * p)) ∘ dy a
  have hf (a : R) : TendsCAt n atBot (f a) 0 x :=
    (contDiff_dy a).contDiffAt.tendsCAt.andThen (hq' _ ((dy_eq_zero _).not.mpr hx))
  refine (tends_zero_select hf r).congr (.of_forall fun z => ?_) .rfl
  change (g - A) (dy _ (dy (z.1 % p) _)) = _
  rw [← dy_add, add_comm, Int.emod_add_ediv_mul]
  rfl

end

/-! # Backgrounds -/

/-- Background metric and profile for the gauge choice. -/
structure Bed where
  g : Fabric
  d : V 4 → V 4

def Bed.speaker (A : Bed) (b : Bool) : Speaker := lensSpeaker b A.g A.d
def model (b : Bool) (a : Lantern) : Speaker := lensSpeaker b a.g a.T

/-- The metric of a stage background needs one extra derivative
(compared with the emission disks) for the gauge calibration. -/
structure Bed.Ready (A : Bed) (k : ℕ) (T : ℝ) (a : Lantern) : Prop where
  sound : Sound ↑(k + 1 : ℕ) A.g (lens T)
  asym : Asym ↑(k + 1 : ℕ) A.g a.g
  profile : Profile A.d a.T

variable {L H p k m : ℕ} {T U R : ℝ} {a : Lantern} {A : Bed}

lemma Bed.Ready.of_le (h : A.Ready k T a) (hm : m ≤ k) : A.Ready m T a :=
  let r := Nat.cast_le (α := ℕ∞ω) |>.mpr (Nat.succ_le_succ hm)
  ⟨h.sound.of_le r, h.asym.of_le r, h.profile⟩

lemma Bed.Ready.mono (h : A.Ready k T a) (hu : U ≤ T) : A.Ready k U a :=
  ⟨h.sound.mono (lens_mono hu), h.asym, h.profile⟩

lemma Bed.Ready.tune (h : A.Ready k T a) (β : ℝ) : A.Ready k T (a.tune β) :=
  ⟨h.sound, h.asym, h.profile⟩

lemma ticks_pos (h : Light k p a) : 0 < p := Nat.lt_of_lt_of_le (by decide) h.ticks

lemma Bed.Ready.deep (h : A.Ready k T a) (ha : Light (k + 1) p a)
    {ι : Type*} {l : Filter ι} {j : ι → ℤ} (hj : Tendsto j l atBot) :
    TendsCOn ↑(k + 1 : ℕ) l (fun i => A.g ∘ dy (j i * p)) a.g X :=
  h.asym.on_period (ticks_pos ha) ha.echo ha.sound.cd hj

section

lemma speaker_deep {ι : Type} {l : Filter ι} (ha : Light (k + 1) p a)
    {B : ι → Bed} {j : ι → ℤ}
    (hg : TendsCOn ↑(k + 1 : ℕ) l (fun i => (B i).g ∘ dy (j i * p)) a.g X)
    (hd : TendsCOn k l (fun i => (B i).d ∘ dy (j i * p)) a.T X)
    (b : Bool) :
    Speaker.Converge k l (fun i => ((B i).speaker b).advance (j i * shift p))
      (model b a) univ := by
  simp only [← shift_mul, Bed.speaker, lensSpeaker_advance]
  exact lensSpeaker_global b ha.sound hg hd

lemma Bed.Ready.speaker_asym (h : A.Ready k T a) (ha : Light (k + 1) p a) (b : Bool) :
    (A.speaker b).Asym k (shift p) (model b a) :=
  speaker_deep ha (h.deep ha tendsto_id)
    (h.profile.recedes (ticks_pos ha) (fun x hx => (ha.cd x hx).of_le (small_cast _))
      ha.period tendsto_id) b

variable [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI]

lemma Bed.Ready.baseline (h : A.Ready k T a) (hk : 4 ≤ k) (b : Bool) :
    (A.speaker b).Baseline k T :=
  ⟨lensSpeaker_valid b h.sound (fun x hx => (h.profile.cd x hx.1).of_le (small_cast _)),
    lensSpeaker_vac b (h.sound.of_le (by exact_mod_cast show 2 ≤ k + 1 by omega)) _⟩

lemma model_station (ha : Light (k + 1) p a) (hk : 4 ≤ k) (b : Bool) :
    (model b a).Station k (shift p) a.rate := by
  let := transmission
  obtain ⟨hp, hv, -⟩ := TransmissionAPI.station b hk ha.sound
    (fun x hx => (ha.cd x hx).of_le (small_cast _)) ha.echo ha.period
  exact ⟨ha.period_ge_one, ha.pos, hp, hv, (ha.emit b).of_le k.le_succ⟩

end

/-! ## Moving the background -/

/-- The two ingredients in a trip:
* Prepared for speaker response, including a schedule witnessing that the
  speaker data track the stationary arc.
* Fixed- and moving-window convergence of the Cartesian metric.
-/
structure Trip (k p : ℕ) (T : ℝ) (w : unitInterval → Lantern) (A : Bed) (B : ℕ → Bed) : Prop where
  ticks : 0 < p
  score (b : Bool) : Speaker.Score k (shift p) (model b ∘ w) (fun t => (w t).rate)
  swap (b : Bool) : ∃ s, Speaker.Swap k (shift p) T (model b ∘ w) (A.speaker b)
    (fun i => (B i).speaker b) s
  fixed : TendsCOn k atTop (fun i => (B i).g) A.g (lens T)
  depth : Depth p k (fun g => Warm g X) (fun i => (B i).g)

lemma order_next (k : ℕ) : (k : ℕ∞ω) ≤ ↑(k + 1 : ℕ) := Nat.cast_le.mpr k.le_succ

section

variable [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI]

lemma Bed.Ready.stationary (h : A.Ready k T a) (ha : Light (k + 1) p a) (hk : 4 ≤ k) :
    Trip k p T (fun _ => a) A (fun _ => A) :=
  ⟨ticks_pos ha, fun b => (model_station ha hk b).score,
    fun b => (h.baseline hk b).swap (h.speaker_asym ha b),
    fun x hx => ((h.sound.cd x hx).of_le (order_next k)).tendsCAt,
    fun _ _ _ hj => ⟨id, _, strictMono_id, (h.deep ha hj).of_le (order_next k), ha.sound.warm⟩⟩

/-- Advance through quality `m` with through-`k` comparison; here
`D` is the starting background quality. Quality counts derivatives
after the expense of one derivative for speaker calibration. -/
lemma Bed.Ready.advance [SwapAPI] {D : ℕ} {w : unitInterval → Lantern}
    (h : A.Ready D T (w 0)) (hm : Lantern.Motion H w)
    (hw : ∀ t, Light H p (w t)) (hs : Stops L H p (fun t => (w t).g))
    (hu : U < T) (hk : 4 ≤ k) (hkD : k + (L + 256) ≤ D) (hD : D + 1 ≤ H)
    (hkm : k ≤ m) (hmH : m + (L + 256) + 1 ≤ H) :
    ∃ B : ℕ → Bed, (∀ i, (B i).Ready m U (w 1)) ∧ Trip k p U w A B := by
  have hp := ticks_pos (hw 0)
  obtain ⟨g, hsound, hasym, hconv, s, hsched, htracks⟩ :=
    SwapAPI.advance hs hp (D + 1) (((Nat.le_add_left ..).trans hkD).trans D.le_succ)
      hD T _ h.sound h.asym U hu
  have cast_step {x y z : ℕ} (h : x + y + 1 ≤ z) :
      (↑(x + 1 : ℕ) : ℕ∞ω) ≤ ↑(z - y : ℕ) :=
    Nat.cast_le.mpr (Nat.le_sub_of_add_le (by rw [add_right_comm]; exact h))
  have h₁ := cast_step hmH
  have h₂ := cast_step (Nat.succ_le_succ hkD)
  have hkH : k + 1 ≤ H := (Nat.succ_le_succ ((Nat.le_add_right ..).trans hkD)).trans hD
  have hplus := Nat.cast_le (α := ℕ∞ω) |>.mpr hkH
  have hlow := (order_next k).trans hplus
  obtain ⟨d, hd, dc, dt⟩ := h.profile.advance hp (small_cast k) (W := fun t => (w t).T)
    (fun t => (hw t).cd) (fun t => (hm.T t).of_le hlow) (fun t => (hw t).period) hsched
  let B (i) : Bed := ⟨g i, d i⟩
  have hB (i) : (B i).Ready m U (w 1) :=
    ⟨(hsound i).of_le h₁, (hasym i).of_le h₁, hd i⟩
  have hk' (t) := (hw t).mono hkH
  have r := (order_next k).trans h₂
  refine ⟨B, hB, hp, ?_, fun b => ?_,
    hconv.of_le r, (htracks.of_le r).depth (fun t => (hw t).sound.warm)⟩
  · exact fun b => ⟨fun t => model_station (hk' t) hk b,
      fun t => lensSpeaker_global b (hk' t).sound ((hm.g t).of_le hplus)
        ((hm.T t).of_le hlow), hm.rate⟩
  have old := (h.of_le ((Nat.le_add_right ..).trans hkD)).mono hu.le
  exact ⟨s, old.baseline hk b, old.speaker_asym (hk' 0) b,
    fun i => ((hB i).of_le hkm).baseline hk b,
    fun i => ((hB i).of_le hkm).speaker_asym (hk' 1) b,
    lensSpeaker_conv b old.sound (hconv.of_le h₂) (dc.mono lens_subset_X),
    hsched.fixed, hsched.tail, hsched.step,
    fun j hj k' hk'' t ht => speaker_deep (hk' t)
      ((htracks j hj k' hk'' t ht).of_le h₂)
      (dt j (hsched.comp_tendsto hj) k' hk'' t ht) b⟩

end

/-! # Stages

A stage consists of a background and two disks of emissions with slopes.
We index each disk on the one-side labels; this maintains literally
the wing condition throughout. Index both sets of slopes on the full
rectangle of label chords, to use them directly in splicing.
-/

def Bow.single (b : Bool) : Chords Label Bow :=
  ⟨fun c => c.p b, fun c => c.q b, Bow.t,
    (continuous_apply b).comp Bow.continuous_p, (continuous_apply b).comp Bow.continuous_q,
    Bow.continuous_t, fun _ hc => congrFun (Bow.end_eq hc).symm b,
    Bow.dense.mono fun _ hc => ne_of_gt hc⟩

structure Band where
  d : Label → Delta
  v : Bow → Delta

/-- The data on one disk; includes distinction of tangent labels through
the first `n` coordinates on this side, on *any* ancient slab. -/
structure Band.Fit (D : Band) (b : Bool) (n k : ℕ) (T β : ℝ) (S : Speaker) : Prop where
  album : S.Album k T β (Bow.single b) D.d D.v
  separates : ∀ (c : Bow), c.t = 0 → ∀ t, EqOn (D.v c) 0 (Iio t) →
    ∀ i < n, (c.v b i : ℝ) = 0

lemma Band.Fit.wrap {D : Band} {b : Bool} {n : ℕ} {β : ℝ} {S : Speaker}
    (h : D.Fit b n k T β S) (hu : U ≤ T) (hm : m ≤ k) : D.Fit b n m U β S :=
  ⟨(h.album.of_le hm).mono hu, h.separates⟩

structure Stage where
  bed : Bed
  band : Bool → Band

namespace Stage

def delta (P : Stage) (q : Pair) (b : Bool) := (P.band b).d (q b)
def slope (P : Stage) (c : Bow) (b : Bool) := (P.band b).v c

/-- What a stage shows to the diagonal theorem (Cartesian families, no
gauge/chamber data). -/
def display (P : Stage) : Display :=
  Sum.elim
    (fun q => splice P.bed.g (P.delta q))
    (fun c => spliceSlope P.bed.g (P.delta c.p) (P.delta c.q) (P.slope c))

/-- Stage invariant. `n` is the number of label coordinates we can
distinguish (in the tangent sense), `k` the quality, `T` the current
lens (`R` is used below for a smaller lens where archiving takes place).
With `Light` reference `a`, the stage is asymptotic to `a`. Cf. PRS VI.E.1. -/
structure Live (P : Stage) (n k : ℕ) (T : ℝ) (a : Lantern) : Prop where
  ready : P.bed.Ready k T a
  fit (b : Bool) : (P.band b).Fit b n k T a.rate (P.bed.speaker b)
  warm (q : Pair) : Warm (P.display.scene q) (lens T)

variable {P : Stage} {n : ℕ}

lemma Live.wrap (h : P.Live n k T a) (hu : U ≤ T) (hm : m ≤ k) :
    P.Live n m U a :=
  ⟨(h.ready.of_le hm).mono hu, fun b => (h.fit b).wrap hu hm,
    fun q => (h.warm q).mono (lens_mono hu)⟩

lemma Live.rules (h : P.Live n k T a) : P.display.FrameRules T := by
  refine ⟨fun _ _ _ _ b hb he => splice_wing _ hb (congrArg (P.band b).d he), ?_, ?_⟩
  · intro x hx b hb hy r s
    have hr (q) : P.display.scene q x = P.bed.g x :=
      (splice_rim P.bed.g (P.delta q) hx hb (by simpa [getAt] using hy)
        ((h.fit b).album.disk.emits (q b)).supp).eq_of_nhds
    rw [hr, hr]
  · intro x hx c
    refine spliceSlope_slab _ hx fun b y hy => ?_
    exact congrFun ((h.fit b).album.slope c hy) (sp y)

lemma display_tends {ι : Type} {l : Filter ι} {Q : ι → Stage}
    (hg : TendsCOn k l (fun i => (Q i).bed.g) P.bed.g (lens T))
    (hd : ∀ b (q : Label) (y : ι → Label), Tendsto y l (𝓝 q) →
      TendsCOn k l (fun i => (((Q i).band b).d (y i)).uncurry)
        ((P.band b).d q).uncurry {z | z 0 < T})
    (hv : ∀ b (c : Bow) (y : ι → Bow), Tendsto y l (𝓝 c) →
      TendsCOn k l (fun i => (((Q i).band b).v (y i)).uncurry)
        ((P.band b).v c).uncurry {z | z 0 < T})
    {a : Ticket} {v : ι → Ticket} (ht : Tendsto v l (𝓝 a)) :
    TendsCOn k l (fun i => (Q i).display (v i)) (P.display a) (lens T) := by
  intro x hx
  have dy {q : Pair} {y : ι → Pair} (hy : Tendsto y l (𝓝 q)) :
      AtTime k l (fun i => (Q i).delta (y i)) (P.delta q) (logSize x) :=
    fun b z hz => hd b _ _ (tendsto_pi_nhds.mp hy b) z (hz.trans_lt hx.2)
  cases a with
  | inl q =>
    let r : Ticket → Pair := Sum.elim id (fun _ => q)
    have hc : Continuous r := continuous_id.sumElim continuous_const
    refine (splice_tends hx.1 (hg x hx) (dy (hc.continuousAt.tendsto.comp ht))).congr ?_ .rfl
    filter_upwards [(ht.comp tendsto_fst).eventually
      (isOpen_range_inl.eventually_mem (mem_range_self _))] with z hz
    obtain ⟨q', e⟩ := hz
    rw [Function.comp_apply, ← show Sum.inl q' = v z.1 from e]
    rfl
  | inr c =>
    let r : Ticket → Bow := Sum.elim (fun _ => c) id
    have hc : Continuous r := continuous_const.sumElim continuous_id
    have hy : Tendsto (r ∘ v) l (𝓝 c) := hc.continuousAt.tendsto.comp ht
    have vy : AtTime k l (fun i => (Q i).slope (r (v i))) (P.slope c) (logSize x) :=
      fun b z hz => hv b _ _ hy z (hz.trans_lt hx.2)
    refine (spliceSlope_tends hx.1 (hg x hx) (dy ((Bow.continuous_p.tendsto c).comp hy))
      (dy ((Bow.continuous_q.tendsto c).comp hy)) vy).congr ?_ .rfl
    filter_upwards [(ht.comp tendsto_fst).eventually
      (isOpen_range_inr.eventually_mem (mem_range_self _))] with z hz
    obtain ⟨c', e⟩ := hz
    simp only [Function.comp_apply, ← show Sum.inr c' = v z.1 from e]
    rfl

lemma Live.cont (h : P.Live n k T a) : P.display.Cont k T :=
  fun _ => display_tends
    (fun x hx => ((h.ready.sound.cd x hx).of_le (order_next k)).tendsCAt)
    (fun b _ _ ht => ((h.fit b).album.disk.cont _).reindex ht)
    (fun b _ _ ht => ((h.fit b).album.cont _).reindex ht)
    tendsto_id

lemma Live.sound [EAlg.GeometryAPI] [CurvatureAPI] (h : P.Live n k T a)
    (hk : 2 ≤ k) (q : Pair) : Sound k (P.display.scene q) (lens T) := by
  have hc x hx := (h.cont (.inl q) x hx).contDiffAt
  exact ⟨⟨hc, fun x hx => (h.warm q x hx).1,
    fun x hx => splice_vac h.ready.sound
      (fun b => (h.fit b).album.disk.emits (q b)) hx
      ((hc x hx).of_le (by exact_mod_cast hk)) (h.warm q x hx).1⟩,
    fun x hx => (h.warm q x hx).2⟩

/-! ## Deep behavior -/

variable {ι : Type*} {l : Filter ι}

lemma disk_fades {Y : Type} [TopologicalSpace Y] {S : Speaker} {d : Y → Delta} {β : ℝ}
    (h : S.Disk k T β d) (hβ : 0 < β) (y : ι → Y)
    {t : ι → ℝ} (ht : Tendsto t l atBot) :
    TendsCOn k l (fun i => ((d (y i)).advance (t i)).uncurry) 0 univ := by
  simp only [Ground.advance_uncurry]
  intro z _
  let τ (w : ι × V 4) := (w.2 + tx (t w.1) 0 : V 4) 0
  have hτ : Tendsto τ (l ×ˢ 𝓝 z) atBot :=
    (((continuous_apply _).tendsto z).comp tendsto_snd).add_atBot (ht.comp tendsto_fst)
  obtain ⟨a, B, hr⟩ := h.rate
  have hz : Tendsto (fun w => B * Real.exp (β * τ w)) (l ×ˢ 𝓝 z) (𝓝 0) :=
    mul_zero B ▸ ((Real.tendsto_exp_atBot.comp (hτ.const_mul_atBot hβ)).const_mul B)
  refine ⟨contDiffAt_const, fun hk _ => ?_, fun i hi => ?_⟩
  · filter_upwards [hτ.eventually (eventually_lt_atBot T)] with w hw
    exact (((h.cont _ _ hw).contDiffAt).of_le hk).comp w.2
      (contDiffAt_id.add contDiffAt_const)
  · rw [iteratedFDeriv_zero, Pi.zero_apply]
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hτ.eventually (eventually_le_atBot a)] with w hw
    exact jnorm_le_iff.mp ((jnorm_comp_add_right k _ _ _).trans_le (hr _ _ hw)) i
      (Nat.cast_le.mp hi)

lemma scene_deep {Q : ι → Stage} {g : Fabric} {q : ι → Pair} {j : ι → ℤ}
    (hg : TendsCOn k l (fun i => (Q i).bed.g ∘ dy (j i * p)) g X)
    (hd : ∀ b, TendsCOn k l (fun i =>
      (((Q i).delta (q i) b).advance (j i * shift p)).uncurry) 0 univ) :
    TendsCOn k l (fun i => (Q i).display.scene (q i) ∘ dy (j i * p)) g X := by
  change TendsCOn _ _ (fun i => splice _ _ ∘ _) _ _
  simp only [splice_dy, shift_mul]
  rw [← splice_zero g]
  exact fun x hx => splice_tends hx (hg x hx) (fun b y _ => hd b y trivial)

/-- Each stage has the indicated ancient model, uniformly
in the label on both sides. -/
lemma Live.deep (h : P.Live n k T a) (ha : Light (k + 1) p a)
    {j : ι → ℤ} (hj : Tendsto j l atBot) (q : ι → Pair) :
    TendsCOn k l (fun i => P.display.scene (q i) ∘ dy (j i * p)) a.g X :=
  scene_deep ((h.ready.deep ha hj).of_le (order_next k)) (fun b =>
    disk_fades (h.fit b).album.disk ha.pos _
      ((tendsto_intCast_atBot_iff.2 hj).atBot_mul_const (zero_lt_one.trans_le ha.period_ge_one)))

lemma Live.asym (h : P.Live n k T a) (ha : Light (k + 1) p a) (q : Pair) :
    Asym k (P.display.scene q) a.g :=
  asym_of_period (ticks_pos ha) ha.echo (h.deep ha tendsto_id _)

lemma Live.floor (h : P.Live n k T a) (ha : Light (k + 1) p a)
    (hr : R < T) (hm : m ≤ k) :
    ∃ c > 0, P.display.Meets (fun g => Holds m c g (cap R ∩ X)) :=
  holds_family (ticks_pos ha) isCompact_cap
    (fun q => (((h.cont _).reindex (continuous_inl.tendsto q)).mono
      (cap_sub_lens hr)).of_le (Nat.cast_le.mpr hm))
    (fun q x hx => (h.warm q x (cap_sub_lens hr hx)).1)
    (fun _ _ _ _ hj => ⟨id, _, strictMono_id,
      (h.deep ha hj _).of_le (Nat.cast_le.mpr hm), ha.sound.warm.good⟩)

/-- Resolution by filling from *any* of the displayed geometries. -/
lemma Live.resolve [EAlg.GeometryAPI] [CurvatureAPI] [SwapAPI]
    (h : P.Live n k T a) (ha : Light (k + 1) p a) (hf : Fills L H a.g)
    (hr : R < T) (hk : k ≤ H) (hm : m + (L + 256) ≤ k) :
    P.display.Meets (CanResolve R m) := by
  intro q goal hp hq K hK hs ε hε
  have hk' : L + 256 ≤ k := (Nat.le_add_left ..).trans hm
  have hk'' : 2 ≤ k := (show 2 ≤ 256 from by decide).trans ((Nat.le_add_left ..).trans hk')
  obtain ⟨U, hu, hu'⟩ := exists_between hr
  obtain ⟨f, hf, ht, hd⟩ := SwapAPI.resolve hf k hk' hk T _
    (h.sound hk'' q) (h.asym ha q) U hu'
  have hl := Nat.le_sub_of_add_le hm
  have ht' := (ht.of_le (Nat.cast_le.mpr hl)).mono (cap_sub_lens hu)
  have ht_goal := hp Nat.zero_lt_one (hd.depth.of_le hl) ht' hq
  have ht_close := eventually_near ht' (fun x hx => (ht' x hx).contDiffAt.tendsCAt)
    hK (hs.trans lens_sub_cap) hε
  obtain ⟨i, hi, hnear⟩ := (ht_goal.and ht_close).exists
  exact ⟨_, (hf i).mono (cap_subset_filled hu), hi, hnear⟩

end Stage

/-! ## Moving a stage

After a trip and two applications of speaker response (one in each
chamber), we obtain candidates for the next stage. These candidates
converge as needed for a move, including persistence of warmth *down
the entire lens*.
-/

/-- The candidates on *one* side of a stage after speaker response. -/
def Band.Candidates (D : Band) (b : Bool) (n m j : ℕ) (P T β : ℝ)
    (S : ℕ → Speaker) : Prop :=
  ∃ F : ℕ → Band, Speaker.Follow j P T D.d (fun i => (F i).d) ∧
    Speaker.Follow j P T D.v (fun i => (F i).v) ∧
    ∀ᶠ i in atTop, (F i).Fit b n m T β (S i)

/-- A move starting at one stage, targeting a specified set of stages. -/
def Reach (R : ℝ) (m : ℕ) (P : Stage) (goal : Stage → Prop) : Prop :=
  ∀ req, Persistent m R req → P.display.Meets req →
    ∀ K, IsCompact K → K ⊆ lens R → ∀ ε > 0,
      ∃ Q, goal Q ∧ Q.display.Meets req ∧
        ∀ a, Near m K ε (Q.display a) (P.display a)

variable {P : Stage} {Q : ℕ → Stage} {n j : ℕ} {S : ℝ}
  {goal goal' : Stage → Prop}

lemma Reach.lower (h : Reach R m P goal) (hk : k ≤ m) :
    Reach R k P goal := by
  intro req hp hreq K hK hs ε hε
  obtain ⟨P', hP', hr, hn⟩ := h req (hp.raise hk) hreq K hK hs ε hε
  exact ⟨P', hP', hr, fun a => (hn a).mono hk Subset.rfl le_rfl⟩

lemma Reach.mono (h : Reach R m P goal) (h' : ∀ B, goal B → goal' B) :
    Reach R m P goal' := by
  intro req hp hreq K hK hs ε hε
  obtain ⟨B, hB, hr⟩ := h req hp hreq K hK hs ε hε
  exact ⟨B, h' B hB, hr⟩

lemma Reach.trans (h : Reach R m P goal) (h' : ∀ B, goal B → Reach R m B goal') :
    Reach R m P goal' := by
  intro req hp hreq K hK hs ε hε
  obtain ⟨B, hB, hr, hn⟩ := h req hp hreq K hK hs _ (half_pos hε)
  obtain ⟨C, hC, hr', hn'⟩ := h' B hB req hp hr K hK hs _ (half_pos hε)
  exact ⟨C, hC, hr', fun a => (hn' a).triangle (hn a) (add_halves _).le⟩

/-- Move criterion. -/
lemma Stage.Live.reach (h : P.Live n j U a)
    (hp : 0 < p) (hr : R ≤ S) (hs : S < U)
    (ht : Approaches j (lens U) (fun i => (Q i).display) P.display)
    (hd : ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ q : ℕ → Pair,
      Depth p j (fun g => Warm g X) (fun i => (Q (s i)).display.scene (q i)))
    (he : ∀ᶠ i in atTop, (Q i).display.Meets (fun g => Warm g (lens S)) → goal (Q i)) :
    Reach R j P goal := by
  intro req ps hreq K hK hsub ε hε
  have hl := hr.trans_lt hs
  have hev : ∀ᶠ i in atTop, (Q i).display.Meets (fun g => Warm g (lens S) ∧ req g) := by
    refine uniformly fun s ht' q v hv => ?_
    have d := hd s ht' v
    have t := ht s ht' _ _ ((continuous_inl.tendsto q).comp hv)
    have sub := cap_sub_lens hs
    have hw := d.warm hp isCompact_cap (t.mono sub) ((h.warm q).mono sub)
    exact (hw.mono fun _ h => h.mono lens_sub_cap).and
      (ps hp (d.mono (fun _ hw => hw.good)) (t.mono (cap_sub_lens hl)) (hreq q))
  have hn := ht.eventually_near h.cont hK (hsub.trans (lens_mono hl.le)) hε
  obtain ⟨i, ⟨hg, hi⟩, hn⟩ := ((he.and hev).and hn).exists
  exact ⟨_, hg (fun q => (hi q).1), fun q => (hi q).2, hn⟩

/-- Moving after a trip. Assumes candidates on both sides at quality
`m`, through-`j` comparison; old liveliness needed only through `j`.
We may want to retain more quality (`H`) on the background itself. -/
lemma Trip.reach {w : unitInterval → Lantern} {B : ℕ → Bed} {n' : ℕ}
    (trip : Trip k p T w P.bed B)
    (h : P.Live n j T a)
    (hb : ∀ i, (B i).Ready H T (w 1))
    (hj : j ≤ k) (hm : m ≤ H) (hr : R ≤ S) (hs : S < U) (hu : U ≤ T)
    (hc : ∀ b, (P.band b).Candidates b n' m j (shift p) U (w 1).rate (fun i => (B i).speaker b)) :
    Reach R j P (fun C => C.Live n' m S (w 1) ∧ C.bed.Ready H S (w 1)) := by
  choose F hd hv he using hc
  let Q (i) : Stage := ⟨B i, fun b => F b i⟩
  refine (h.wrap hu le_rfl).reach (Q := Q) trip.ticks hr hs ?_ ?_ ?_
  · intro s ht q v ht'
    exact Stage.display_tends
      (((trip.fixed.reindex ht).of_le (Nat.cast_le.mpr hj)).mono (lens_mono hu))
      (fun b _ _ => (hd b).fixed s ht _ _)
      (fun b _ _ => (hv b).fixed s ht _ _) ht'
  · intro s ht q r ht' u hu'
    obtain ⟨φ, g, hφ, hg, hw⟩ := trip.depth.of_le hj _ (ht.comp ht') u hu'
    refine ⟨φ, g, hφ, Stage.scene_deep hg (fun b => ?_), hw⟩
    exact (hd b).moving _ ((ht.comp ht').comp hφ.tendsto_atTop) _ _ (hu'.comp hφ.tendsto_atTop)
  · filter_upwards [eventually_all.mpr he] with i hi hw
    have hr' := (hb i).mono (hs.le.trans hu)
    exact ⟨⟨hr'.of_le hm, fun b => (hi b).wrap hs.le le_rfl, hw⟩, hr'⟩

/-! ## Starting a stage -/

lemma Bed.Ready.silent [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI]
    (h : A.Ready k T a) (hk : 4 ≤ k) :
    ∃ P : Stage, P.Live 0 k T a ∧ ∀ q, P.display.scene q = A.g := by
  let P : Stage := ⟨A, fun _ => ⟨0, 0⟩⟩
  have eq (q) : P.display.scene q = A.g := splice_zero A.g
  exact ⟨P, ⟨h, fun b => ⟨(h.baseline hk b).album_zero, fun _ _ _ _ _ hi =>
    (Nat.not_lt_zero _ hi).elim⟩, fun q => (eq q).symm ▸ h.sound.warm⟩, eq⟩

theorem start_stage [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI] [SwapAPI]
    {g : unitInterval → Fabric}
    (hp : 0 < p) (hs : Stops L H p g) (hg : ∀ t, Sound H (g t) X) (e : g 1 = a.g)
    (hc : ∀ x ∈ X, ContDiffAt ℝ ∞ a.T x)
    (hk : 4 ≤ k) (hh : k + (L + 256) + 1 ≤ H) (hr : R < T)
    {req : Fabric → Prop} (ps : Persistent k R req) (hreq : req (g 0)) :
    ∃ P : Stage, P.Live 0 k T a ∧ P.display.Meets req := by
  have h0 : Asym H (g 0) (g 0) := by
    rw [Asym, sub_self]
    exact fun _ _ => contDiffAt_const.tendsCAt
  have hl : k + 1 + (L + 256) ≤ H := by rw [add_right_comm]; exact hh
  obtain ⟨g', sd, asym, ht, s, _, track⟩ := SwapAPI.advance hs hp H
    ((Nat.le_add_left ..).trans hl) le_rfl (T + 1) _ ((hg 0).mono lens_subset_X) h0 T (lt_add_one _)
  have r := Nat.cast_le (α := ℕ∞ω) |>.mpr (Nat.le_sub_of_add_le hl)
  have r' := (order_next _).trans r
  obtain ⟨i, hi⟩ := (ps hp ((track.of_le r').depth fun t => (hg t).warm.good)
    ((ht.of_le r').mono (cap_sub_lens hr)) hreq).exists
  rw [e] at asym
  have h : (Bed.mk (g' i) a.T).Ready k T a :=
    ⟨(sd i).of_le r, (asym i).of_le r, hc, .rfl⟩
  obtain ⟨P, hP, e⟩ := h.silent hk
  exact ⟨P, hP, fun q => by rw [e]; exact hi⟩

/-! # Prescribing the two updates

First transfer at an unchanged set of labels; then, because of a rank
increase in each chamber, thicken the disks along one new axis.
-/

section

open Cold (Mic)
open Speaker (Pitch Notes hear)

lemma uniform_adjust {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] [CompactSpace Z]
    {f : Z → V m} {v : Z → ℝ} (hv : Continuous v) (e : V m) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    TendstoUniformly (fun i z => f z + (v z * r i) • e) f atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun _ hε => uniformly fun s hs a y hy => ?_
  have h := ((((hv.tendsto a).comp hy).mul (hr.comp hs)).smul_const e).norm
  rw [mul_zero, zero_smul, norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
  rw [dist_comm, dist_self_add_left]
  exact hi

lemma label_coord (n : ℕ) : Continuous (fun x : Label => (x n : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply n)

lemma adjust {b : Bool} {f : Label → V m} {g : Bow → V m}
    (h : Notes (Bow.single b) f g) (n : ℕ) (r : ℝ) (e : V m) :
    Notes (Bow.single b) (fun x => f x + ((x n : ℝ) * r) • e)
      (fun c => g c + ((c.v b n : ℝ) * r) • e) := by
  have hv := (Bow.coord b n).comp Bow.continuous_v
  refine ⟨h.cont.add (((label_coord n).mul continuous_const).smul continuous_const),
    h.cont'.add ((hv.mul continuous_const).smul continuous_const), fun c => ?_⟩
  rw [add_sub_add_comm, h.slope, smul_add, ← sub_smul, ← sub_mul, smul_smul]
  simp only [Bow.single, c.leads b n, add_sub_cancel_left, mul_assoc]

variable {B : ℕ → Bed} {w : unitInterval → Lantern} {b : Bool} {D : Band}
variable [Pitch]

/-- Response applied with a small prescribed adjustment on the seam.
The criterion asks that on tangent chords the *adjusted* readings
distinguish velocities through `n`. -/
lemma Trip.candidates (trip : Trip H p T w A B)
    (ha : (A.speaker b).Album k T (w 0).rate (Bow.single b) D.d D.v)
    (hk : 1000000 ≤ k) (hH : k ≤ H) (hu : U < T)
    (mic : Mic ((model b (w 0)).Fast (shift p) (w 0).rate) m)
    (hr : (model b (w 0)).rank (shift p) (w 0).rate = m)
    (l : ℕ) (e : V m)
    (sep : ∀ᶠ j : ℤ in atBot, ∀ r > (0 : ℝ), ∀ c : Bow, c.t = 0 →
      hear mic (j * shift p) (D.v c) + ((c.v b l : ℝ) * r) • e = 0 →
      ∀ i < n, (c.v b i : ℝ) = 0) :
    D.Candidates b n (H - 10000) (k - 10000) (shift p) U (w 1).rate (fun i => (B i).speaker b) := by
  obtain ⟨s, hs⟩ := trip.swap b
  have res := Pitch.respond (W := model b ∘ w) (β := fun t => (w t).rate)
    mic hk hH hu (trip.score b) hs ha hr
  have dst := Pitch.distinct mic hk (((trip.score b).station 0).of_le hH)
    (hs.old.of_le hH) (hs.oldAsym.of_le hH) ha hr
  obtain ⟨j, hsep, hres, hn, -⟩ := (sep.and (res.and dst)).exists
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨d, v, hd, hv, he⟩ := hres _ _ (fun i => adjust hn l (r i) e)
    (uniform_adjust (label_coord l) _ ht)
    (uniform_adjust ((Bow.coord b l).comp Bow.continuous_v) _ ht)
  exact ⟨fun i => ⟨d i, v i⟩, hd, hv, he.mono fun i hi => ⟨hi.1,
    fun c hc t heq => hsep _ (hr i) c hc (hi.2.2.2.2 c hc t heq)⟩⟩

variable [Cold.API]

lemma microphone {S : Speaker} {P β : ℝ} (h : S.Station k P β) (hk : 1000000 ≤ k) :
    Nonempty (Mic (S.Fast P β) (S.rank P β)) :=
  Cold.API.exists_mic (Pitch.fd h hk) rfl

/-- Transfer the old coordinates: on an early seam,
simply require equality on the fast mic. -/
lemma Trip.transfer (trip : Trip k p T w A B)
    (h : D.Fit b n k T (w 0).rate (A.speaker b))
    (hk : 1000000 ≤ k) (hu : U < T) :
    D.Candidates b n (k - 10000) (k - 10000) (shift p) U (w 1).rate (fun i => (B i).speaker b) := by
  have hs : (model b (w 0)).Station k (shift p) (w 0).rate := (trip.score b).station 0
  obtain ⟨mic⟩ := microphone hs hk
  refine trip.candidates h.album hk le_rfl hu mic rfl n 0 ?_
  obtain ⟨_, sw⟩ := trip.swap b
  refine (Pitch.distinct mic hk hs sw.old sw.oldAsym h.album rfl).mono
    fun _ hj _ _ c hc hhear => h.separates c hc T (hj.2 c hc ?_)
  rwa [smul_zero, add_zero] at hhear

-- Isolate the Fin.val defeq before substituting potentially
-- computationally expensive rank expressions.

omit [Pitch] [Cold.API] in
lemma old_ne {m n : ℕ} (h : m < n) (i : Fin m) :
    Fin.castLE h.le i ≠ ⟨m, h⟩ :=
  Fin.ne_of_val_ne i.isLt.ne

/-- Thicken with a new coordinate. We can also restore regularity,
since this is done after preparing a higher-regularity background. -/
lemma Trip.thicken (trip : Trip H p T w A B)
    {β : ℝ} (hs : (model b (w 0)).Station k (shift p) β)
    (hβ : (w 0).rate ≤ β)
    (hr : (model b (w 0)).rank (shift p) β < (model b (w 0)).rank (shift p) (w 0).rate)
    (h : D.Fit b n k T β (A.speaker b))
    (hk : 1000000 ≤ k) (hH : k ≤ H) (hu : U < T) :
    D.Candidates b (n + 1) (H - 10000) (k - 10000) (shift p) U (w 1).rate (fun i => (B i).speaker b) := by
  have hp : 0 < shift p := zero_lt_one.trans_le hs.period_ge
  obtain ⟨small⟩ := microphone hs hk
  have big : (model b (w 0)).Station k (shift p) (w 0).rate :=
    ((trip.score b).station 0).of_le hH
  obtain ⟨mic, ext⟩ := Cold.API.extend_mic small hr.le (Cold.fast_anti _ _ hp.le hβ)
    (Pitch.fd big hk) rfl
  let ix := Fin.mk _ hr
  refine trip.candidates (h.album.slower hβ) hk hH hu mic rfl n (Pi.single ix 1) ?_
  obtain ⟨_, sw⟩ := trip.swap b
  have early : Tendsto (fun j : ℤ => j * shift p) atBot atBot :=
    (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const hp
  filter_upwards [Pitch.distinct small hk hs (sw.old.of_le hH) (sw.oldAsym.of_le hH)
      h.album rfl, early.eventually (eventually_lt_atBot T)]
    with j hj ht r hpos c hc he
  -- Forgetting new axes reduces exactly to the old mic. Hence not
  -- just old velocity coordinates, but the emission slope itself
  -- must vanish.
  have vanishes : EqOn (D.v c) 0 (Iio T) := by
    apply hj.2 c hc
    funext i
    have hne : Fin.castLE hr.le i ≠ ix := old_ne hr i
    have hi := congrFun he (Fin.castLE hr.le i)
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero, hear, ext] at hi
    exact hi
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
  · -- Thus even the large mic read zero before adjustment.
    rw [Speaker.hear_congr mic vanishes isOpen_Iio ht, Speaker.hear_zero, zero_add] at he
    have hx := congrFun he ix
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hx
    exact (mul_eq_zero.mp hx).resolve_right hpos.ne'
  · exact h.separates c hc T vanishes i hi

end

/-! ## Combining the updates

Derivatives ledger:

* A swap uses `L + 256` of the available quality, both for the low
  comparison and for the high updated quality. And one derivative
  on the background goes into gauge calibration.
* Each update of the disks uses `10000` of available quality.
  Quality must still be at least a million to invoke speaker response.

Thus with arc height `H`, the new stage can have
`stageOrder L H = H - 1 - (L + 256) - 10000`. This uses a
**high asymptotic background** from transfer, even though at this
operation we did not yet improve the disks' regularity. At the next
operation (thickening), the background need no longer change; we
can thus ask speaker response for regularity dictated by its high
norm, still only requiring low-order comparison.
-/

def swapOrder (L D : ℕ) := D - (L + 256)
def bedOrder (L H : ℕ) := swapOrder L (H - 1)
def stageOrder (L H : ℕ) := bedOrder L H - 10000
def lowOrder (L D : ℕ) := swapOrder L D - 10000 - 10000

variable {D : ℕ}

lemma swap_le : swapOrder L D ≤ D := Nat.sub_le ..

lemma low_le : lowOrder L D ≤ swapOrder L D :=
  (Nat.sub_le ..).trans (Nat.sub_le ..)

lemma stage_le : stageOrder L H ≤ bedOrder L H := Nat.sub_le ..

lemma swap_mono : Monotone (swapOrder L) :=
  fun _ _ h => Nat.sub_le_sub_right h _

lemma swap_sufficient (h : 0 < swapOrder L D) : swapOrder L D + (L + 256) ≤ D :=
  (Nat.sub_add_cancel (Nat.lt_of_sub_pos h).le).le

lemma bed_sufficient (h : 0 < bedOrder L H) : bedOrder L H + (L + 256) + 1 ≤ H :=
  have h' : 1 < H := Nat.lt_of_sub_pos (h.trans_le swap_le)
  (Nat.succ_le_succ (swap_sufficient h)).trans (Nat.sub_add_cancel h'.le).le

lemma bed_next (h : 0 < bedOrder L H) : bedOrder L H + 1 ≤ H :=
  (Nat.succ_le_succ (Nat.le_add_right ..)).trans (bed_sufficient h)

lemma low_sufficient (h : 0 < lowOrder L D) : lowOrder L D + (L + 256) ≤ D :=
  (Nat.add_le_add_right low_le _).trans (swap_sufficient (h.trans_le low_le))

lemma stage_sufficient (h : 0 < stageOrder L H) : stageOrder L H + (L + 256) + 1 ≤ H :=
  (Nat.succ_le_succ (Nat.add_le_add_right stage_le _)).trans (bed_sufficient (h.trans_le stage_le))

lemma stage_next (h : 0 < stageOrder L H) : stageOrder L H + 1 ≤ H :=
  (Nat.succ_le_succ stage_le).trans (bed_next (h.trans_le stage_le))

lemma stage_mono : Monotone (stageOrder L) :=
  fun _ _ h => Nat.sub_le_sub_right (swap_mono (Nat.sub_le_sub_right h _)) _

lemma low_mono : Monotone (lowOrder L) :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.sub_le_sub_right (swap_mono h) _) _

lemma stage_large (L : ℕ) : Tendsto (stageOrder L) atTop atTop :=
  (tendsto_sub_atTop_nat 10000).comp
    ((tendsto_sub_atTop_nat (L + 256)).comp (tendsto_sub_atTop_nat 1))

lemma low_large (L : ℕ) : Tendsto (lowOrder L) atTop atTop :=
  (tendsto_sub_atTop_nat 10000).comp
    ((tendsto_sub_atTop_nat 10000).comp (tendsto_sub_atTop_nat (L + 256)))

lemma low_le_self : lowOrder L D ≤ D := low_le.trans swap_le

lemma four_le_minimum : 4 ≤ (1000000 : ℕ) := by decide

section

variable [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI] [Speaker.Pitch] [Cold.API]

lemma Stage.Live.thicken
    (h : P.Live n k T a)
    {β : ℝ} (hb : P.bed.Ready m T a)
    (hk : 1000000 ≤ k) (hkm : k ≤ m) (hh : m + 1 ≤ H)
    (ha : Light H p a) (hrise : Rise H p a β)
    (hr : R ≤ U) (hu : U < T) :
    Reach R (k - 10000) P (fun C => C.Live (n + 1) (m - 10000) U (a.tune β)) := by
  obtain ⟨S, hs, ht⟩ := exists_between hu
  have hk' := four_le_minimum.trans hk
  have hb' := hb.tune β
  have trip := hb'.stationary (hrise.low.mono hh) (hk'.trans hkm)
  have hd : k - 10000 ≤ k := Nat.sub_le ..
  have sta := model_station (ha.mono ((Nat.succ_le_succ hkm).trans hh)) hk'
  have result := trip.reach (h.wrap le_rfl hd) (fun _ => hb') (hd.trans hkm)
    (Nat.sub_le ..) hr hs ht.le
    (fun b => trip.thicken (sta b) hrise.rate (hrise.rank b) (h.fit b) hk hkm ht)
  exact result.mono fun _ => And.left

/-- Transfer and thicken. From any stage at quality `D`, we
can reach stages at the endpoint (after lowering rate), distinguishing
one more coordinate in each chamber, through the new quality dictated by
height `H`. Comparison through `lowOrder L D`. -/
theorem Stage.Live.progress [SwapAPI]
    {w : unitInterval → Lantern} {β : ℝ}
    (h : P.Live n D T (w 0))
    (hm : Lantern.Motion H w) (hw : ∀ t, Light H p (w t))
    (hrise : Rise H p (w 1) β)
    (hs : Stops L H p (fun t => (w t).g))
    (hk : 1000000 ≤ lowOrder L D) (hD : D + 1 ≤ H)
    (hr : R ≤ U) (hu : U < T) :
    Reach R (lowOrder L D) P
      (fun C => C.Live (n + 1) (stageOrder L H) U ((w 1).tune β)) := by
  have hk' := hk.trans low_le
  have hkm : swapOrder L D ≤ bedOrder L H := swap_mono (Nat.le_sub_of_add_le hD)
  have hk0 : 0 < swapOrder L D := lt_of_lt_of_le (by decide) hk'
  have hm0 := hk0.trans_le hkm
  -- Successive lenses: swap on S, speaker transfer on V, stage on W.
  obtain ⟨S, huS, hS⟩ := exists_between hu
  obtain ⟨V, huV, hV⟩ := exists_between huS
  obtain ⟨W, huW, hW⟩ := exists_between huV
  obtain ⟨B, hb, trip⟩ := h.ready.advance hm hw hs hS (four_le_minimum.trans hk')
    (swap_sufficient hk0) hD hkm (bed_sufficient hm0)
  have hj : lowOrder L D ≤ swapOrder L D - 10000 := Nat.sub_le ..
  have hlow : swapOrder L D - 10000 ≤ swapOrder L D := Nat.sub_le ..
  have hmid := hlow.trans hkm
  have transfer := trip.reach (h.wrap hS.le (hlow.trans swap_le)) hb hlow hmid
    (hr.trans huW.le) hW hV.le
    (fun b => trip.transfer ((h.fit b).wrap hS.le swap_le) hk' hV)
  exact (transfer.lower hj).trans fun _ hc =>
    hc.1.thicken hc.2 (hk.trans hj) hmid (bed_next hm0) (hw 1) hrise hr huW

end

/-! # Securing the archive -/

/-- Tangent test for stage `n`: an obstruction to pure gauge in a
chamber truncated at `R - n`, on the *physical* tensors. This is
stable under smooth convergence on compacta. -/
def sounding (R : ℝ) (n : ℕ) (b : Bool) (g v : Fabric) : Prop :=
  G.Probe.LinProbe (R - n) (Coord.pullback (putAt b) (met g)) (Coord.pullback (putAt b) (met v))

lemma sounding_stable [G.Probe.API] (R : ℝ) : Stable (sounding R) R := by
  intro n b g v F D h hg hv
  have t {F : ℕ → Fabric} {g : Fabric} (hg : TendsCOn 3 atTop F g (lens R)) :
      TendsCOn 3 atTop (fun i => Coord.pullback (putAt b) (met (F i)))
        (Coord.pullback (putAt b) (met g)) (G.Probe.dom (R - n)) := by
    intro y hy
    refine (tends_met hg _ ?_).coord_pullback
      ((contDiff_putAt b).of_le (by decide)).contDiffAt.tendsCAt
    exact put_lens b (hy.2.le.trans (by norm_num)) (hy.1.trans_le (sub_le_self _ (Nat.cast_nonneg _)))
  exact G.Probe.API.isOpen h (t hg) (t hv)

section

variable [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI] [Speaker.Detect] [G.Probe.API]

/-- Securing these tests on tangent chords by `Speaker.Detect`.
Ancient distinction lets us apply the theorem on the truncated chamber. -/
lemma Stage.Live.passes (h : P.Live n k R a) (ha : Light (k + 1) p a)
    (hk : 1000000 ≤ k) :
    P.display.Passes (sounding R) n := by
  intro b c hc
  obtain ⟨ht, i, hi, ne⟩ := Bow.tested hc
  have hk' := four_le_minimum.trans hk
  have h' := h.wrap (sub_le_self _ (Nat.cast_nonneg n)) le_rfl
  have pr := Speaker.Detect.probe hk (model_station ha hk' b)
    (h'.ready.baseline hk' b) (h'.ready.speaker_asym ha b)
    (h'.fit b).album (y := c) ht (fun van => ne ((h'.fit b).separates c ht _ van i hi))
  refine G.Probe.API.congr pr (fun y hy => ?_) (fun y hy => ?_)
  · exact (phys_put h'.ready.sound (P.delta c.p) P.bed.d b hy.1 hy.2.le).symm
  · have eq : P.display.slope c =
        spliceSlope P.bed.g (P.delta c.p) (P.delta c.p) (P.slope c) :=
      congrArg (fun q => spliceSlope _ (P.delta c.p) (P.delta q) (P.slope c)) (Bow.end_eq ht)
    rw [eq]
    exact (spliceSlope_put h'.ready.sound (P.delta c.p) (P.slope c) P.bed.d b hy.1 hy.2.le).symm

lemma Stage.Live.achieves [SwapAPI] (h : P.Live n D T a) (ha : Light H p a)
    (hf : Fills L H a.g) (hw : Outward.Exact.Bog.SeamWitness a.g)
    (hk : 1000000 ≤ lowOrder L D) (hD : D + 1 ≤ H) (hr : R < T) :
    Achievement R (sounding R) n (lowOrder L D) P.display := by
  have ha' := ha.mono hD
  have h' := h.wrap hr.le le_rfl
  refine ⟨h'.rules, (h.wrap hr.le low_le_self).cont,
    h'.passes ha' (hk.trans low_le_self), ?_, h.floor ha' hr low_le_self,
    h.resolve ha' hf hr ((Nat.le_succ _).trans hD) (low_sufficient ((by decide : 0 < 1000000).trans_le hk))⟩
  -- Robust witness for the singular obstruction.
  intro q
  have hc : 1 ≤ D := ((by decide : 1 ≤ 1000000).trans hk).trans low_le_self
  refine ⟨p, a.g, ticks_pos ha', ha'.sound.of_le (by exact_mod_cast Nat.succ_le_succ hc),
    (h.deep ha' tendsto_id (fun _ => q)).of_le (by exact_mod_cast hc), ?_⟩
  have w := hw 0
  rw [Render.scroll_zero] at w
  obtain ⟨x, r, hr, hs, g⟩ := w
  exact ⟨x, r, hr, fun _ hy => rad_pos_iff.mp (lt_trans (by norm_num) (hs hy).2.1), g⟩

end

variable {deck : Fabric}

section
variable [G.Probe.API] [Obstruct.API]

lemma Panorama.spec {Y : Type} [TopologicalSpace Y] {r : Screen deck}
    {g : Y → Fabric} {α : Pair → Y} {W : Set Y} {f : Display}
    (h : Panorama r (sounding r.R) g α W f) :
    (G.Raw.mk (fun y => met (g y)) W α).Spec r.T := by
  constructor
  · intro j
    obtain ⟨n, hn, c, hc, hf⟩ := h.view.floor j
    exact ⟨c⁻¹, fun y z hz he => jets_of_reserve hc he (hf y z (r.rad_mem hz he)) hn⟩
  · intro p q b y hy hx
    change met (g (α p)) _ = met (g (α q)) _
    have hr : 0.12 < rad (sp (outof b (putAt b y))) := by
      rw [putAt, outof_into, sp_taus]
      exact lt_of_le_of_lt (by norm_num) hy.1
    rw [h.eq p, h.eq q, met, met,
      h.rules.rim _ (r.rad_mem hx (putAt_ne _ _)) b (put_side hy.2.le) hr p q]
  · intro ι l ne p q v t i j hp hq hv ht he
    obtain ⟨d, hd, pass⟩ := h.secant hp hq hv ht he
    refine ⟨met d, fun z hz hx => hd z (r.rad_mem hx hz), ?_⟩
    intro b n hn s
    obtain ⟨k, hk, hi⟩ := ((pass b n hn).and (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (r.R - s)))).exists
    exact G.Probe.API.larger hk (sub_le_comm.mp hi)
  · intro p
    change ¬ Obstruct.Removable (met (g (α p)))
    rw [h.eq p]
    exact not_removable (fun n => h.black n p)

lemma fuel (e : ∀ R, Nonempty (Exhibition deck R (sounding R))) : G.Fuel (met deck) := by
  intro T s t ε hs hst ht hε
  obtain ⟨r, rfl, rfl, rfl, rfl⟩ := screen deck hs hst ht hε
  obtain ⟨e⟩ := e r.R
  obtain ⟨Y, top, cmp, mtr, _, _, _, _, h⟩ := e.panorama r (sounding_stable r.R)
  exact ⟨Y, top, cmp, mtr, _, h.ready, h.view.near _, h.spec⟩

end

/-! # Following the spine -/

section

variable [House.CovAPI] [EAlg.GeometryAPI] [CurvatureAPI] [SwapAPI]
  [Speaker.Pitch] [Cold.API] [Speaker.Detect] [G.Probe.API]

set_option maxRecDepth 4000 in
lemma exhibit (s : Spine L k deck) (hk : 1000000 ≤ lowOrder L (stageOrder L k))
    (R : ℝ) : Nonempty (Exhibition deck R (sounding R)) := by
  -- Stage quality from previous arc, compare two updates lower.
  let h (n : ℕ) : ℕ := Nat.casesOn (motive := fun _ => ℕ) n k s.H
  have edge (n) : h n ≤ s.H n := by
    cases n with
    | zero => exact s.large 0
    | succ n => exact s.mono (Nat.le_succ n)
  let D (n) := stageOrder L (h n)
  let c (n) := lowOrder L (D n)
  have mono : Monotone c :=
    monotone_nat_of_le_succ fun n => low_mono (stage_mono (edge n))
  have enough (n) : 1000000 ≤ c n := hk.trans (@mono 0 n (Nat.zero_le n))
  have high (n) : 4 ≤ D n := (four_le_minimum.trans (enough n)).trans low_le_self
  have pos (n) : 0 < D n := lt_of_lt_of_le (by decide) (high n)
  have steps (n) : D n + 1 ≤ s.H n := (stage_next (pos n)).trans (edge n)
  have lights (n) : ∃ p, Light (s.H n) p (s.node n) := by
    obtain ⟨p, w, e, _, _, hw, _⟩ := s.step n
    exact ⟨p, e ▸ hw 0⟩
  refine ⟨c, (fun n f => ∃ T > R, ∃ P, Stage.Live P n (D n) T (s.node n) ∧ f = P.display),
    mono, ?_, fun n => le_trans (by decide) (enough n), ?_, ?_, ?_⟩
  · exact (tendsto_add_atTop_iff_nat 1).mp
      (((low_large L).comp (stage_large L)).comp s.tends)
  · intro req hp hr
    obtain ⟨p, g, e₀, e₁, arc⟩ := s.start
    obtain ⟨_, lit⟩ := lights 0
    rw [← e₀] at hr
    obtain ⟨P, hP, hr'⟩ := start_stage arc.pos arc.stops arc.sound e₁ lit.cd (high 0)
      (stage_sufficient (pos 0)) (lt_add_one R) (hp.raise low_le_self) hr
    exact ⟨_, ⟨_, lt_add_one R, P, hP, rfl⟩, hr'⟩
  · rintro n _ ⟨T, hT, P, hP, rfl⟩ req hp hr K hK hs ε hε
    obtain ⟨U, hu, ht⟩ := exists_between hT
    obtain ⟨p, w, e₀, e₁, hm, hw, rise, arc⟩ := s.step n
    rw [← e₀] at hP
    obtain ⟨Q, hQ, hr', close⟩ := hP.progress hm hw rise arc.stops
      (enough n) (steps n) hu.le ht req hp hr K hK hs ε hε
    rw [e₁] at hQ
    exact ⟨_, ⟨_, hu, Q, hQ, rfl⟩, hr', close⟩
  · rintro n _ ⟨T, hT, P, hP, rfl⟩
    obtain ⟨_, lit⟩ := lights n
    exact hP.achieves lit (s.fills n) (s.witness n) (enough n) (steps n) hT

set_option maxRecDepth 4000 in
/-- Produces the local rectangle family and its regular resolutions.
See the Global argument for grafting it into an exterior and reading
radiation. -/
public theorem charge [SpineAPI] [Obstruct.API] : G.Charge := by
  obtain ⟨L, spine⟩ := SpineAPI.spines
  obtain ⟨k, ⟨deck, anchor, ⟨s⟩⟩, hk⟩ := (spine.and
    (((low_large L).comp (stage_large L)).eventually (eventually_ge_atTop 1000000))).exists
  exact ⟨met deck, anchor, fuel (exhibit s hk)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Rect.charge

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect
