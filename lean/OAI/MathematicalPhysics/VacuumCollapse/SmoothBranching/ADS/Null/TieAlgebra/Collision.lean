module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra.Leg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Second order vanishings at beat collisions

ADS Xflat, Single-ray response.

On the beat plane the normalized residuals can be obtained
algebraically. Here we give the main estimates behind this
calculation, needed in particular to show that division by the
response denominator is affordable down to fine caps, even with
jet estimates (frequency derivatives, deformations in geometry).

* `transverse_size`: coercivity in transverse beat directions.
* `sheet_gain`: coupling to the wave sector. Move to a nearby null
  root and use transversality there.
* `Collision.second`: upgrade to smooth quadratic vanishing at a
  collision, also for a second pairing involving the elliptic
  inverse sector. The algebraic tie identity away from collision
  gives the latter estimate by division.
* `Query.Region.denom`: lower bound on the denominator.
* `Query.exact_cone`: combines with the exact residual calculation.

We work with ultrafilter estimates; for the upgrade to smooth
vanishing we use ordinary smooth division as in `Basis`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith Ultra.Grow

open Ultra RM Action Matrix _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open WGeo.Ray

/-! ## Utilities -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

namespace To

omit [NormedSpace ℝ E] in
theorem ne {x : Hy E} {x₀ : E} (hx : To x x₀) (hne : x₀ ≠ 0) : Ev (x ≠ 0) :=
  hx.eventually (eventually_ne_nhds hne)

theorem bound {x : Hy ℝ} {x₀ : ℝ} (hx : To x x₀) : x ≲ 1 := by ugrow [hx.norm_bound]

theorem size {x : Hy ℝ} {x₀ : ℝ} (hx : To x x₀) (hne : x₀ ≠ 0) : x ≐ 1 := by
  ugrow [hx.norm_size hne]

theorem positive {x : Hy ℝ} {x₀ : ℝ} (hx : To x x₀) (h : 0 < x₀) : Ev (0 < x) :=
  hx.eventually (lt_mem_nhds h)

theorem soft {x : Hy E} {x₀ : E} (hx : To x x₀) {f : E → F} (hf : SoftAt f x₀) :
    To (f x) (f x₀) := hx.post hf.cont

theorem fst' {x : Hy (E × F)} {x₀ : E × F} (hx : To x x₀) :
    To x.1 x₀.1 := hx.lin lin_fst

theorem snd' {x : Hy (E × F)} {x₀ : E × F} (hx : To x x₀) :
    To x.2 x₀.2 := hx.lin lin_snd

end To

namespace SoftAt

variable {x : E} {f g : E → F}

theorem id : SoftAt (fun x => x) x := .of_global contDiff_id

theorem const (c : F) : SoftAt (fun _ => c) x := .of_global contDiff_const

theorem fst {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F × G} (h : SoftAt f x) : SoftAt (fun y => (f y).1) x :=
  h.lin lin_fst

theorem snd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F × G} (h : SoftAt f x) : SoftAt (fun y => (f y).2) x :=
  h.lin lin_snd

theorem add (hf : SoftAt f x) (hg : SoftAt g x) : SoftAt (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y hf hg using hf.add hg

theorem sub (hf : SoftAt f x) (hg : SoftAt g x) : SoftAt (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y hf hg using hf.sub hg

theorem neg (hf : SoftAt f x) : SoftAt (fun y => -f y) x := by
  filter_upwards [hf] with y hf using hf.neg

theorem smul {r : E → ℝ} (hr : SoftAt r x) (hf : SoftAt f x) :
    SoftAt (fun y => r y • f y) x := hr.bil hf bil_smul

theorem mul {r t : E → ℝ} (hr : SoftAt r x) (ht : SoftAt t x) :
    SoftAt (fun y => r y * t y) x := hr.smul ht

theorem inv {r : E → ℝ} (hr : SoftAt r x) (hne : r x ≠ 0) :
    SoftAt (fun y => (r y)⁻¹) x := by
  filter_upwards [hr, hr.cont.eventually_ne hne] with y hr hn using hr.inv hn

theorem radius {n : ℕ} {z : E → V n} (hz : SoftAt z x) (hne : z x ≠ 0) :
    SoftAt (fun y => rad (z y)) x := by
  filter_upwards [hz, hz.cont.eventually_ne hne] with y hz hn using (contDiffAt_rad hn).comp y hz

/-! ## Symbol smoothness -/

theorem lift {n : E → V 4} {v : E → V 3} (hn : SoftAt n x) (hv : SoftAt v x) :
    SoftAt (fun y => beatLift (n y) (v y)) x :=
  ((hv.bil (hn.lin lin_space) bil_dot).neg.pair hv).lin lin_vecT

variable {e : E → Mat 4 4} {n ζ : E → V 4}

theorem metric (he : SoftAt e x) : SoftAt (fun y => solderMetric (e y)) x :=
  he.post smooth_metric

theorem metricInv (he : SoftAt e x) (he1 : e x = 1) :
    SoftAt (fun y => (solderMetric (e y))⁻¹) x := by
  filter_upwards [he.metric, he.cont.eventually (he1.symm ▸ reg)] with y hg hr
    using hg.matrix_inv hr.det_ne

theorem quad (he : SoftAt e x) (hz : SoftAt ζ x) (he1 : e x = 1) :
    SoftAt (fun y => quadraticForm (e y) (ζ y)) x :=
  hz.bil ((he.metricInv he1).bil hz bil_mv) bil_dot

theorem coeff (he : SoftAt e x) (hz : SoftAt ζ x)
    (he1 : e x = 1) (hne : space (ζ x) ≠ 0) :
    SoftAt (fun y => C (e y) (ζ y)) x := by
  let c (y : E) (i : WaveIx) : ℂ := complement (e y) (ζ y) i.1
  have h₀ : SoftAt (fun y => (solderMetric (e y))⁻¹ 0 0) x :=
    (he.metricInv he1).mono fun _ h => h.matrix_elem _ _
  have h (i) : SoftAt (fun y => c y i) x :=
    (((const i.1.val).mul h₀).mul
      ((hz.lin lin_time).sub ((he.cov (s := -i.1) (hz.lin lin_space) he1 hne).lin lin_time))
      ).post Complex.ofRealCLM.contDiff
  have hc : SoftAt c x := by
    filter_upwards [eventually_all.mpr h] with _ h using contDiffAt_pi.mpr h
  exact hc.lin (.mk (fun x y => (diagonal_add x y).symm) (fun _ _ => by rw [diagonal_smul]))

end SoftAt

def Nondeg (e : Mat 4 4) (n : V 4) := space (solderMetric e *ᵥ n) ≠ 0

namespace SoftAt

variable {x : E} {e : E → Mat 4 4} {n ζ : E → V 4}

theorem scale (he : SoftAt e x) (hn : SoftAt n x) (hne : Nondeg (e x) (n x)) :
    SoftAt (fun y => readScale (e y) (n y)) x :=
  (((he.metric.bil hn bil_mv).lin lin_space).radius hne).inv (rad_pos_iff.mpr hne).ne'

theorem reading [Pencil.API] (he : SoftAt e x) (hn : SoftAt n x)
    (hne : Nondeg (e x) (n x)) :
    SoftAt (fun y => readLow (e y) (n y)) x :=
  (he.scale hn hne).smul ((he.pair (hn.pair hn)).post Pencil.API.probe_smooth)

end SoftAt

theorem nondeg {e : Mat 4 4} (hg : RootReg (solderMetric e)) (s : Sense)
    {u : V 3} (hu : u ≠ 0) : Nondeg e (rootRay (solderMetric e) s u) := by
  apply rad_pos_iff.mp
  rw [radial_rootRay hg]
  exact mul_pos (abs_pos.mpr (inv_ne_zero (hg.base.time_ne s hu))) (rad_pos_iff.mpr hu)

/-- Quantities for which we'll establish a quadratic gain. -/
def triple [KitSym] (q : S3) (e : Mat 4 4) (ζ n : V 4) :=
  (quadraticForm e ζ, coupling q e ζ n, pairing q e ζ n)

def payload [KitSym] (y : SymArg × V 4) :=
  triple (sph.toSph y.1.1) y.1.2.1 y.1.2.2 y.2

theorem payload_soft [KitSym] [KitSymOK] [Pencil.API] (q : S3)
    {ζ n : V 4} (hz : ζ ≠ 0) (hn : Nondeg 1 n) :
    SoftAt payload ((q.1, 1, ζ), n) := by
  let x : SymArg × V 4 := ((q.1, 1, ζ), n)
  have h := SoftAt.id (x := x)
  have j := ((h.fst.comp (ambient_soft KitSymOK.conn q hz)).lin lin_dag).bil
    (h.fst.snd.fst.reading h.snd hn) bil_mv
  have p := ((h.fst.comp (ambient_soft KitSymOK.u q hz)).lin lin_dag).bil j bil_mv
  have a := (j.lin lin_star).bil ((h.fst.comp (ambient_soft KitSymOK.e q hz)).bil j bil_mv) bil_dot
  exact (h.fst.snd.fst.quad h.fst.snd.snd rfl).pair (p.pair a)

/-! ## Coercivity in beat coordinates -/

theorem beat_add (n : V 4) (u v : V 3) :
    beatLift n (u + v) = beatLift n u + beatLift n v := by
  rw [beatLift, add_dotProduct, neg_add, vecT_add]; rfl

theorem beat_smul (n : V 4) (a : ℝ) (u : V 3) :
    beatLift n (a • u) = a • beatLift n u := by
  rw [beatLift, smul_dotProduct, smul_eq_mul, ← mul_neg, vecT_smul]; rfl

theorem lift_ne (n : V 4) {u : V 3} (hu : u ≠ 0) : beatLift n u ≠ 0 :=
  fun he => hu ((beatLift_space n u).symm.trans (congrArg space he))

theorem quadratic_smul (e : Mat 4 4) (a : ℝ) (ζ : V 4) :
    quadraticForm e (a • ζ) = a ^ 2 * quadraticForm e ζ := by
  rw [quadraticForm, raised, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, sq, ← mul_assoc]
  rfl

def pole (s : Sense) (e : Mat 4 4) (w : V 3) := rootRay (solderMetric e) s w

def transverse (s : Sense) (e : Mat 4 4) (w v : V 3) :=
  quadraticForm e (beatLift (pole s e w) v)

theorem transverse_id (s : Sense) {w v : V 3} (hp : v ⬝ᵥ w = 0) :
    transverse s 1 w v = rad v ^ 2 := by
  have h : beatLift (pole s 1 w) v = vecT 0 v := by
    rw [beatLift, pole, metric_unity, space_rootRay_eta, dotProduct_smul, dir,
      dotProduct_smul, hp, smul_zero, smul_zero, neg_zero]
  rw [transverse, h, quadraticForm, raised, metric_unity, eta_inv, eta_vecT, dot_vecT,
    zero_mul, zero_add, space_vecT, rad_sq]

section
variable {e : Mat 4 4} (hg : RootReg (solderMetric e)) (s : Sense)
    {w : V 3} (hw : w ≠ 0)
include hg

theorem ray_annihilate (w : V 3) :
    rootCov (solderMetric e) s w ⬝ᵥ pole s e w = 0 := by
  rw [pole, rootRay_eq, dotProduct_smul, hg.null, smul_zero]

include hw

theorem beat_pole :
    beatLift (pole s e w) w = rootCov (solderMetric e) s w := by
  have h := beatLift_add (hg.base.time_rootRay s hw) (rootCov (solderMetric e) s w)
  rw [← pole, ray_annihilate hg, zero_smul, add_zero, space_rootCov] at h
  exact h

theorem transverse_parallel (c : ℝ) (v : V 3) :
    transverse s e w (c • w + v) = transverse s e w v := by
  let d := beatLift (pole s e w) v
  have hz : d ⬝ᵥ raised e (rootCov (solderMetric e) s w) = 0 := by
    have h : d ⬝ᵥ pole s e w = 0 := beatLift_dot (hg.base.time_rootRay s hw) v
    rw [pole, rootRay_eq, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hg.base.time_ne s hw))
  have hz' : rootCov (solderMetric e) s w ⬝ᵥ raised e d = 0 :=
    (swap_pair hg.inv_symm _ d).trans hz
  rw [transverse, beat_add, beat_smul, beat_pole hg s hw]
  have hd := hg.null s w
  unfold raised at hz hz'
  unfold rootVec at hd
  rw [quadraticForm, raised, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hd, hz, hz',
    smul_zero, zero_add, smul_zero, zero_add, zero_add]
  rfl

end

theorem pole_to (s : Sense) {e : Hy (Mat 4 4)} {w : Hy (V 3)} {w₀ : V 3}
    (he : To e 1) (hw : To w w₀) (hw₀ : w₀ ≠ 0) : To (pole s e w) (pole s 1 w₀) :=
  (he.pair hw).soft (SoftAt.id.fst.ray SoftAt.id.snd rfl hw₀)

theorem transverse_coercive (s : Sense) {e : Hy (Mat 4 4)} {w v : Hy (V 3)} {w₀ : V 3}
    (he : To e 1) (hw : To w w₀) (hw₀ : w₀ ≠ 0) (hp : Ev (v ⬝ᵥ w = 0)) :
    Ev (transverse s e w v ∈ Set.Icc (rad v ^ 2 * (1 / 2)) (rad v ^ 2 * 2)) := by
  have hs (e : Mat 4 4) (w v : V 3) :
      transverse s e w v = rad v ^ 2 * transverse s e w (dir v) := by
    rw [transverse, transverse, ← quadratic_smul, ← beat_smul, rad_smul_dir]
  by_cases hv : Ev (v = 0)
  · filter_upwards [hv] with i hv
    rw [hs, hv]; simp
  have hrad : Ev (rad (dir v) = 1) := (ev_not.mpr hv).mono rad_dir
  obtain ⟨u, -, hu⟩ := unit_limit hrad
  have hp' : u ⬝ᵥ w₀ = 0 := by
    refine tendsto_nhds_unique (hu.bil hw bil_dot) ((To.const 0).of_ev ?_)
    filter_upwards [hp] with i h
    rw [dir, smul_dotProduct, h, smul_zero]
  have hu' : rad u = 1 := tendsto_nhds_unique (hu.post continuous_rad.continuousAt)
    ((To.const 1).of_ev hrad)
  have ht : To (transverse s e w (dir v)) (transverse s 1 w₀ u) :=
    (he.pair ((pole_to s he hw hw₀).pair hu)).soft
      (SoftAt.id.fst.quad (SoftAt.id.snd.fst.lift SoftAt.id.snd.snd) rfl)
  rw [transverse_id _ hp', hu', one_pow] at ht
  have hr : Ev (transverse s e w (dir v) ∈ Set.Icc (1 / 2) 2) :=
    ht.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hr] with i hr
  rw [hs]
  exact ⟨mul_le_mul_of_nonneg_left hr.1 (sq_nonneg _), mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩

theorem rad_size {n : ℕ} (x : Hy (V n)) : rad x ≐ ‖x‖ := by
  have hu : Ev (rad x ≤ Real.sqrt n * ‖x‖) := .of_forall (rad_le x)
  have hl : Ev (‖x‖ ≤ rad x) := .of_forall (norm_le_rad x)
  ugrow [hl, hu]

theorem transverse_size (s : Sense) {e : Hy (Mat 4 4)} {w v : Hy (V 3)} {w₀ : V 3}
    (he : To e 1) (hw : To w w₀) (hw₀ : w₀ ≠ 0) (hp : Ev (v ⬝ᵥ w = 0)) (c : Hy ℝ) :
    Ev (0 ≤ transverse s e w (c • w + v)) ∧ transverse s e w (c • w + v) ≐ ‖v‖ ^ 2 := by
  have hr := transverse_coercive s he hw hw₀ hp
  have hl : Ev (rad v ^ 2 * (1 / 2) ≤ transverse s e w v) := hr.mono And.left
  have hu : Ev (transverse s e w v ≤ rad v ^ 2 * 2) := hr.mono And.right
  have h : Ev (transverse s e w (c • w + v) = transverse s e w v) := by
    filter_upwards [he.ev reg, hw.ne hw₀] with i hg hw using transverse_parallel hg s hw c v
  exact ⟨by ugrow [h, hl], by ugrow [h, hl, hu, rad_size v]⟩

def other (s : Sense) (c : ℝ) := if 0 < c then s else -s

theorem other_pole (s : Sense) (e : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (w : V 3) :
    pole (other s c) e (c • w) = pole s e w := by
  unfold pole other
  split_ifs with h
  · exact rootRay_smul _ _ h _
  rw [← neg_neg c, neg_smul, rootRay_neg]
  exact rootRay_smul _ _ (neg_pos.mpr ((not_lt.mp h).lt_of_ne hc)) _

theorem other_near (s : Sense) {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ a in 𝓝 c, other s a = other s c := by
  rcases lt_or_gt_of_ne hc with hc|hc
  · filter_upwards [gt_mem_nhds hc] with a ha
    rw [other, other, ite_eq_right hc.not_gt, ite_eq_right (not_lt_of_ge (le_of_lt ha))]
  · filter_upwards [lt_mem_nhds hc] with a ha
    rw [other, other, ite_eq_left hc, ite_eq_left ha]

theorem beat_aligned {e : Mat 4 4} (hg : RootReg (solderMetric e))
    {s : Sense} {c : ℝ} (hc : c ≠ 0) {w : V 3} (hw : w ≠ 0) :
    beatLift (pole s e w) (c • w) = rootCov (solderMetric e) (other s c) (c • w) := by
  rw [← other_pole s e hc]
  exact beat_pole hg _ (smul_ne_zero hc hw)

/-! ## Cancellation -/

theorem cancel_beat [Primitive] [KitSym] [Pencil.API] [KitPencil]
    [PencilCompact] [DispersionAPI] {e : Mat 4 4} (he : Sane e)
    (q : S3) {s : Sense} {w : V 3} (hw : w ≠ 0) {v : V 3} (hv : v ≠ 0)
    (ha : transverse s e w v = 0 → ∃ c : ℝ, v = c • w) :
    Cancellation q e (beatLift (pole s e w) v) (pole s e w) := by
  by_cases h : transverse s e w v = 0
  · obtain ⟨c, rfl⟩ := ha h
    have hc : c ≠ 0 := by rintro rfl; exact hv (zero_smul ..)
    have hp : coupling q e (beatLift (pole s e w) (c • w)) (pole s e w) = 0 := by
      rw [beat_aligned he.reg hc hw, ← other_pole s e hc]
      exact he.coupling_root_zero q _ hv
    rw [Cancellation, hp, mulVec_zero, dotProduct_zero, ← transverse, h, zero_smul]
  exact he.cancel_off q (lift_ne _ hv) h (he.reg.rootRay_null s w)
    (beatLift_dot (he.reg.base.time_rootRay s hw) v)

/-! ## Moving a beat covector to a nearby sheet -/

theorem rootDiff_soft (s : Sense) {ζ : V 4} (hz : space ζ ≠ 0) :
    SoftAt (fun x => rootDiff x.1 s x.2) ((1 : Mat 4 4), ζ) :=
  (SoftAt.id.snd.lin lin_time).sub
    ((SoftAt.id.fst.cov (SoftAt.id.snd.lin lin_space) rfl hz).lin lin_time)

theorem diff_other (s : Sense) {w : V 3} (hw : w ≠ 0) :
    rootDiff 1 (-s) (rootCov (solderMetric 1) s w) ≠ 0 := by
  simp only [rootDiff, metric_unity, space_rootCov]
  simp only [rootCov, vecT_zero, hroot_eta, Sense.val_neg]
  rw [neg_mul, neg_neg, ← neg_add', ← two_mul]
  exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero
    (mul_ne_zero (val_ne s) (rad_pos_iff.mpr hw).ne'))

theorem gap_bound (s : Sense) {e : Hy (Mat 4 4)} {ζ : Hy (V 4)} {w : V 3}
    (he : To e 1) (hz : To ζ (rootCov (solderMetric 1) s w)) (hw : w ≠ 0) :
    ‖ζ - rootCov (solderMetric e) s (space ζ)‖ ≲ quadraticForm e ζ := by
  have hn : space (rootCov (solderMetric 1) s w) ≠ 0 := by rwa [space_rootCov]
  have hd := ((he.pair hz).soft (rootDiff_soft (-s) hn)).size (diff_other s hw)
  have ht : To ((solderMetric e)⁻¹ 0 0) ((solderMetric 1)⁻¹ 0 0) :=
    he.post ((SoftAt.id.metricInv (x := 1) rfl).at_point.matrix_elem 0 0).continuousAt
  have hf : Ev (quadraticForm e ζ =
      (solderMetric e)⁻¹ 0 0 * rootDiff e s ζ * rootDiff e (-s) ζ) :=
    (he.ev reg).mono fun h => factor h s ζ
  have hr : rootDiff e s ζ ≲ quadraticForm e ζ := by
    ugrow [hf, hd, ht.size reg.self_of_nhds.timelike.ne]
  have hc : Ev (ζ - rootCov (solderMetric e) s (space ζ) = rootDiff e s ζ • clock) := by
    refine .of_forall (vec_ext (by simp [rootDiff, clock]) ?_)
    simp [space_sub, space_rootCov, space_smul, clock]
  vgrow [hc, hr]

/-! ## Quadratic coupling -/

omit [NormedSpace ℝ E] in
theorem via_diff {x y : Hy E} {a : Hy ℝ} (hy : ‖y‖ ≲ a) (hd : ‖x - y‖ ≲ a) : ‖x‖ ≲ a := by
  vgrow [show Ev (x = x - y + y) from .of_forall (sub_add_cancel x y).symm, hy, hd]

section Couple

variable [KitSym] [KitSymOK] [Pencil.API]
variable {q : Hy (V 4)} {q₀ : S3} {e : Hy (Mat 4 4)}
variable {ζ : Hy (V 4)} {ζ₀ : V 4}

theorem probeWave_bound (hq : To q q₀.1) (he : To e 1)
    (hz : To ζ ζ₀) (hz₀ : ζ₀ ≠ 0) (v : Hy (V 4)) :
    ‖probeWave (sph.toSph q) e ζ v v‖ ≲ ‖v‖ ^ 2 := by
  obtain ⟨u, hu, ev⟩ := split_vector (show ‖v‖ ≲ ‖v‖ by ugrow [])
  obtain ⟨u₀, hu⟩ := To.of_bound hu
  have hw := (he.pair (hu.pair hu)).post Pencil.API.probe_smooth.continuous.continuousAt
  have h := hq.pair (he.pair hz)
  have hc := (h.soft (ambient_soft KitSymOK.conn q₀ hz₀)).lin lin_dag
  have ha := (h.soft (ambient_soft KitSymOK.u q₀ hz₀)).lin lin_dag
  have hb : ‖probeWave (sph.toSph q) e ζ u u‖ ≲ 1 :=
    (ha.bil (hc.bil hw bil_mv) bil_mv).norm_bound
  have heq : Ev (probeWave (sph.toSph q) e ζ v v =
      ‖v‖ ^ 2 • probeWave (sph.toSph q) e ζ u u) := by
    filter_upwards [ev] with i hv
    have hg := probeWave_bil (sph.toSph q) e ζ
    rw [sq, ← smul_smul, ← hg.smul_right, ← hg.smul_left, ← hv]
  vgrow [hb, heq]

variable [Primitive] [KitPencil] [PencilCompact]

theorem sheet_gain (s : Sense) (hq : To q q₀.1) (he : To e 1) (hs : Ev (Sane e))
    {w : V 3} (hw : w ≠ 0) (hz : To ζ (rootCov (solderMetric 1) s w))
    {n : Hy (V 4)} {n₀ : V 4} (hn : To n n₀) (hn₀ : Nondeg 1 n₀)
    {a : Hy ℝ} (hr : ‖n - pole s e (space ζ)‖ ≲ a)
    (hg : quadraticForm e ζ ≲ a ^ 2) :
    ‖coupling (sph.toSph q) e ζ n‖ ≲ a ^ 2 := by
  let z : Hy (V 4) := rootCov (solderMetric e) s (space ζ)
  have hv := hz.lin lin_space
  rw [space_rootCov] at hv
  have hz' : To z (rootCov (solderMetric 1) s w) :=
    (he.pair hv).soft (SoftAt.id.fst.cov SoftAt.id.snd rfl hw)
  have nz := cov_ne (solderMetric 1) s hw
  let v : Hy (V 4) := n - pole s e (space ζ)
  change ‖v‖ ≲ a at hr
  have heq : Ev (coupling (sph.toSph q) e z n =
      readScale e n • probeWave (sph.toSph q) e z v v) := by
    filter_upwards [hs, hv.ne hw] with i h hne using h.coupling_root _ s hne n
  have hb : ‖coupling (sph.toSph q) e z n‖ ≲ a ^ 2 := by
    have hc := ((he.pair hn).soft (SoftAt.id.fst.scale SoftAt.id.snd hn₀)).bound
    vgrow [probeWave_bound hq he hz' nz v, hr, heq, hc]
  have hd : ‖coupling (sph.toSph q) e ζ n - coupling (sph.toSph q) e z n‖ ≲ a ^ 2 := by
    apply ((payload_soft q₀ nz hn₀).snd.fst.lip ((hq.pair (he.pair hz)).pair hn)
      ((hq.pair (he.pair hz')).pair hn)).trans
    have hgap : ‖ζ - z‖ ≲ a ^ 2 := (gap_bound s he hz hw).trans hg
    simpa using hgap
  exact via_diff hb hd

end Couple

/-! ## Collision charts -/

namespace Collision

abbrev Base := V 4 × Mat 4 4 × V 3 × ℝ
abbrev Data := Base × V 3
abbrev Chart := Data × ℝ

/-- Beat on a given ray near a multiple of its defining frequency.
Here the displacement is `v`, and all other parameters are in `x`. -/
def family [KitSym] (s : Sense) (xv : Data) :=
  let w := xv.1.2.2.1
  let c := xv.1.2.2.2
  let e := xv.1.2.1
  let n := pole s e w
  triple (sph.toSph xv.1.1) e (beatLift n (c • w + xv.2)) n

def zoom [KitSym] (s : Sense) (z : Chart) :=
  family s (z.1.1, z.2 • z.1.2)

variable {q : Hy (V 4)} {e : Hy (Mat 4 4)} {w : Hy (V 3)} {c : Hy ℝ}
variable {q₀ : S3} {w₀ : V 3} {c₀ : ℝ}
variable {v : Hy (V 3)}

structure Close (q : Hy (V 4)) (e : Hy (Mat 4 4)) (w : Hy (V 3)) (c : Hy ℝ)
    (q₀ : S3) (w₀ : V 3) (c₀ : ℝ) : Prop where
  hq : To q q₀.1
  he : To e 1
  hw : To w w₀
  hc : To c c₀
  nw : w₀ ≠ 0
  nc : c₀ ≠ 0

namespace Close
variable (h : Close q e w c q₀ w₀ c₀) (s : Sense)
include h

theorem base : To (q, e, w, c) (q₀.1, 1, w₀, c₀) :=
  h.hq.pair (h.he.pair (h.hw.pair h.hc))

theorem center : To (c • w) (c₀ • w₀) := h.hc.smul h.hw

theorem ne : c₀ • w₀ ≠ 0 := smul_ne_zero h.nc h.nw

theorem shift (hv : To v 0) : To (c • w + v) (c₀ • w₀) := by
  simpa using h.center.add hv

theorem ray : To (pole s e w) (pole s 1 w₀) := pole_to s h.he h.hw h.nw

theorem cov (hv : To v 0) :
    To (beatLift (pole s e w) (c • w + v))
      (rootCov (solderMetric 1) (other s c₀) (c₀ • w₀)) := by
  rw [← beat_aligned reg.self_of_nhds h.nc h.nw]
  exact ((h.ray s).pair (h.shift hv)).soft (SoftAt.id.fst.lift SoftAt.id.snd)

theorem ray_gap (hv : To v 0) :
    ‖pole s e w - pole (other s c₀) e (c • w + v)‖ ≲ ‖v‖ := by
  let r := other s c₀
  have he : Ev (pole r e (c • w) = pole s e w) := by
    filter_upwards [h.hc.ev (other_near s h.nc), h.hc.ne h.nc] with i hi hc
    exact (congrArg (fun t => pole t e (c • w)) hi.symm).trans (other_pole s e hc w)
  have hg : SoftAt (fun x => pole r x.1 x.2) (1, c₀ • w₀) :=
    .ray SoftAt.id.fst SoftAt.id.snd rfl h.ne
  refine (hg.lip (h.he.pair h.center) (h.he.pair (h.shift hv))).congr ?_ ?_
  · filter_upwards [he] with i he
    rw [he]
  · exact .of_forall (by intro; simp)

end Close

variable [KitSym] [KitSymOK] [Pencil.API]

theorem family_soft (s : Sense) (q₀ : S3) (nw : w₀ ≠ 0) (nc : c₀ ≠ 0) :
    SoftAt (family s) ((q₀.1, 1, w₀, c₀), 0) := by
  let x : Data := ((q₀.1, 1, w₀, c₀), 0)
  have hz : beatLift (pole s 1 w₀) (c₀ • w₀ + 0) ≠ 0 := by
    rw [add_zero]
    exact lift_ne _ (smul_ne_zero nc nw)
  have hp := payload_soft q₀ hz (nondeg reg.self_of_nhds s nw)
  have h := SoftAt.id (x := x)
  have hn := h.fst.snd.fst.ray (s := s) h.fst.snd.snd.fst rfl nw
  have hb := hn.lift ((h.fst.snd.snd.snd.smul h.fst.snd.snd.fst).add h.snd)
  exact ((h.fst.fst.pair (h.fst.snd.fst.pair hb)).pair hn).comp hp

theorem zoom_soft (s : Sense) (q₀ : S3) (nw : w₀ ≠ 0) (nc : c₀ ≠ 0) (v₀ : V 3) :
    SoftAt (zoom s) (((q₀.1, 1, w₀, c₀), v₀), 0) := by
  apply (SoftAt.id.fst.fst.pair (SoftAt.id.snd.smul SoftAt.id.fst.snd)).comp
  rw [zero_smul]
  exact family_soft s q₀ nw nc

end Collision

theorem pairing_gain [KitSym] {q : Hy S3} {e : Hy (Mat 4 4)} {ζ n : Hy (V 4)} {a : Hy ℝ}
    (hc : ‖C e ζ‖ ≲ 1) (hb : quadraticForm e ζ ≐ a)
    (hp : ‖coupling q e ζ n‖ ≲ a) (hne : Ev (a ≠ 0)) (he : Ev (Cancellation q e ζ n)) :
    ‖triple q e ζ n‖ ≲ a := by
  let x : Hy (WaveIx → ℂ) := coupling q e ζ n
  change ‖x‖ ≲ a at hp
  change Ev (star x ⬝ᵥ (C e ζ *ᵥ x) = quadraticForm e ζ • pairing q e ζ n) at he
  change ‖(quadraticForm e ζ, x, pairing q e ζ n)‖ ≲ a
  vgrow [he, hb, hp, hc, lin_star.bound x, bil_mv.bound (C e ζ) x,
    bil_dot.bound (star x) (C e ζ *ᵥ x), hne]

/-! ## Projection utilities -/

def coeff {n : ℕ} (v w : V n) := (v ⬝ᵥ w) / (w ⬝ᵥ w)
def orth {n : ℕ} (v w : V n) := v - coeff v w • w

theorem self_dot_ne {n : ℕ} {w : V n} (hw : w ≠ 0) : w ⬝ᵥ w ≠ 0 := by
  rw [← rad_sq]; exact pow_ne_zero _ (rad_pos_iff.mpr hw).ne'

theorem orth_perp {n : ℕ} (v w : V n) : orth v w ⬝ᵥ w = 0 := by
  by_cases hw : w = 0
  · rw [hw, dotProduct_zero]
  rw [orth, coeff, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ (self_dot_ne hw),
    sub_self]

theorem coeff_bound {n : ℕ} {w : Hy (V n)} {w₀ : V n} (v : Hy (V n))
    (hw : To w w₀) (hn : w₀ ≠ 0) :
    coeff v w ≲ ‖v‖ := by
  have hd : w ⬝ᵥ w ≐ 1 := (hw.bil hw bil_dot).size (self_dot_ne hn)
  unfold coeff
  ugrow [hd, hw.norm_bound, bil_dot.bound v w]

theorem orth_bound {n : ℕ} {w : Hy (V n)} {w₀ : V n} (v : Hy (V n))
    (hw : To w w₀) (hn : w₀ ≠ 0) :
    ‖orth v w‖ ≲ ‖v‖ := by
  unfold orth
  vgrow [coeff_bound v hw hn, hw.norm_bound]

private theorem exists_perp (w : V 3) : ∃ v : V 3, v ≠ 0 ∧ v ⬝ᵥ w = 0 := by
  by_cases h : w 0 = 0
  · refine ⟨Pi.single 0 1, fun he => (one_ne_zero : (1 : ℝ) ≠ 0) ?_, ?_⟩
    · simpa using congrFun he 0
    · rw [single_dotProduct, h, mul_zero]
  refine ⟨Pi.single 1 (w 0) - Pi.single 0 (w 1), ?_, ?_⟩
  · intro he
    exact h (by simpa using congrFun he 1)
  · rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self]

private theorem small_perp (w : Hy (V 3)) {a : Hy ℝ} (ha : Ev (a ≠ 0)) :
    ∃ v : Hy (V 3), Ev (v ⬝ᵥ w = 0) ∧ Ev (v ≠ 0) ∧ ‖v‖ ≲ a := by
  have he : Ev (∃ v : V 3, v ⬝ᵥ w = 0 ∧ v ≠ 0 ∧ ‖v‖ = |a|) := by
    filter_upwards [ha] with i ha
    obtain ⟨v, hv, hp⟩ := exists_perp w
    have hn := norm_pos_iff.mpr hv
    refine ⟨(a / ‖v‖) • v, by rw [smul_dotProduct, hp, smul_zero],
      smul_ne_zero (div_ne_zero ha hn.ne') hv, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hn.ne']
  obtain ⟨v, hv⟩ := ev_exists.mp he
  have hn : Ev (‖v‖ = |a|) := hv.mono fun h => h.2.2
  exact ⟨v, hv.mono And.left, hv.mono (fun h => h.2.1), by ugrow [hn]⟩

/-! ## Collision gain -/

namespace Collision

variable [KitSym] [Primitive]
  [KitSymOK] [Pencil.API] [PencilCompact] [KitPencil]
  [DispersionAPI] [Pencil.KernelAPI] [KitFlux]

variable {q : Hy (V 4)} {e : Hy (Mat 4 4)} {w : Hy (V 3)} {c : Hy ℝ}
variable {q₀ : S3} {w₀ : V 3} {c₀ : ℝ}
variable {v : Hy (V 3)}

namespace Close

variable (h : Close q e w c q₀ w₀ c₀) (s : Sense)
include h

theorem puncture (hv : To v 0) (hp : Ev (v ⬝ᵥ w = 0)) (hn : Ev (v ≠ 0)) :
    ‖family s ((q, e, w, c), v)‖ ≲ ‖v‖ ^ 2 := by
  let n : Hy (V 4) := pole s e w
  let z : Hy (V 4) := beatLift n (c • w + v)
  let r := other s c₀
  have hz : To z (rootCov (solderMetric 1) r (c₀ • w₀)) := h.cov s hv
  have hb : quadraticForm e z ≐ ‖v‖ ^ 2 := (transverse_size s h.he h.hw h.nw hp c).2
  have hs := h.he.ev sane
  have hr : ‖n - pole r e (space z)‖ ≲ ‖v‖ := by
    simpa only [z, beatLift_space] using h.ray_gap s hv
  have gain := sheet_gain r h.hq h.he hs h.ne hz (h.ray s)
    (nondeg reg.self_of_nhds s h.nw) hr hb.1
  have hc := ((h.he.pair hz).soft (SoftAt.id.fst.coeff SoftAt.id.snd rfl (by
    rw [space_rootCov]; exact h.ne))).norm_bound
  have ha : Ev (‖v‖ ^ 2 ≠ 0) := hn.mono fun h => pow_ne_zero _ (norm_pos_iff.mpr h).ne'
  refine pairing_gain hc hb gain ha ?_
  have nz := hz.ne (cov_ne _ _ h.ne)
  have ng : Ev (quadraticForm e z ≠ 0) := by ugrow [ha, hb]
  filter_upwards [hs, nz, ng, h.hw.ne h.nw] with i h nz ng nw
  exact h.cancel_off _ nz ng (h.reg.rootRay_null s w)
    (beatLift_dot (h.reg.base.time_rootRay s nw) _)

theorem perp_gain (hp : Ev (v ⬝ᵥ w = 0)) {a : Hy ℝ}
    (ha : To a 0) (na : Ev (a ≠ 0)) (hv : ‖v‖ ≲ a) :
    ‖family s ((q, e, w, c), v)‖ ≲ a ^ 2 := by
  have tv : To v 0 := .of_strict (by ugrow [hv, ha.strict])
  by_cases h0 : Ev (v = 0)
  swap
  · exact (h.puncture s tv hp (ev_not.mpr h0)).trans (by ugrow [hv])
  -- If exactly aligned, compare with a tiny nonzero displacement.
  obtain ⟨u, hu, hn, hb⟩ := small_perp w (show Ev (a ^ 2 ≠ 0) from na.mono (pow_ne_zero _))
  have tu : To u 0 := .of_strict (by ugrow [hb, ha.strict])
  refine via_diff ((h.puncture s tu hu hn).trans (by ugrow [hb, ha.bound]))
    (((family_soft s q₀ h.nw h.nc).lip (h.base.pair tv) (h.base.pair tu)).trans ?_)
  simp
  vgrow [h0, hb]

theorem gain {a : Hy ℝ} (ha : To a 0) (na : Ev (a ≠ 0)) (hv : ‖v‖ ≲ a) :
    ‖family s ((q, e, w, c), v)‖ ≲ a ^ 2 := by
  let c' : Hy ℝ := c + coeff v w
  have ht : To (coeff v w) 0 := .of_strict (by ugrow [coeff_bound v h.hw h.nw, hv, ha.strict])
  have h' : Close q e w c' q₀ w₀ c₀ := {h with hc := by simpa using h.hc.add ht}
  refine (h'.perp_gain s (.of_forall (orth_perp v w)) ha na
    ((orth_bound v h.hw h.nw).trans hv)).congr (.of_forall ?_) (.of_forall rfl)
  intro
  simp only [family, c', add_smul, orth, add_assoc, add_sub_cancel]

end Close

/-- Quadratic gain in beat coordinates as one vanishes into the
collinear locus, smooth after factoring the squared scale. All
parameters can thus have smooth dependence; we will use this with
jointly moving frequency slots, not just transverse derivatives. -/
theorem second (s : Sense) (q₀ : S3) (nw : w₀ ≠ 0) (nc : c₀ ≠ 0) (v₀ : V 3) :
    Split.Second (zoom s) (((q₀.1, 1, w₀, c₀), v₀), 0) := by
  refine Split.second_of_bound rfl (zoom_soft s q₀ nw nc v₀) ?_
  intro x hx hn
  have h := hx.fst'.fst'
  exact Close.gain ⟨h.fst', h.snd'.fst', h.snd'.snd'.fst', h.snd'.snd'.snd', nw, nc⟩ s
    hx.snd' hn (by vgrow [hx.fst'.snd'.norm_bound])

end Collision

/-! ## Comparing gap coordinates -/

theorem coeff_sub {n : ℕ} (v w : V n) (hw : w ≠ 0) (t : ℝ) :
    coeff (v - t • w) w = coeff v w - t := by
  rw [coeff, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_div,
    mul_div_cancel_right₀ _ (self_dot_ne hw)]
  rfl

theorem orth_sub {n : ℕ} (v w : V n) (t : ℝ) : orth (v - t • w) w = orth v w := by
  by_cases hw : w = 0
  · rw [hw, smul_zero, sub_zero]
  rw [orth, coeff_sub _ _ hw, sub_smul, sub_sub_sub_cancel_right]
  rfl

theorem angle_space (ξ π : V 4) : space (angleVec ξ π) = orth (space ξ) (space π) := rfl

theorem angle_sub (ξ π : V 4) (hp : space π ≠ 0) (t : ℝ) :
    angleVec (ξ - t • π) π = angleVec ξ π := by
  change ξ - t • π - coeff (space ξ - t • space π) (space π) • π = _
  rw [coeff_sub _ _ hp, sub_smul, sub_sub_sub_cancel_right]
  rfl

theorem angle_bound {π : Hy (V 4)} {π₀ : V 4} (ξ : Hy (V 4))
    (hp : To π π₀) (hne : space π₀ ≠ 0) :
    ‖angleVec ξ π‖ ≲ ‖ξ‖ := by
  change ‖ξ - coeff (space ξ) (space π) • π‖ ≲ _
  vgrow [hp.norm_bound, lin_space.bound ξ, coeff_bound (space ξ) (hp.lin lin_space) hne]

theorem angle_size {π : Hy (V 4)} {π₀ : V 4} (ξ : Hy (V 4))
    (hp : To π π₀) (hne : space π₀ ≠ 0) :
    ‖angleVec ξ π‖ ≐ axisGap ξ π := by
  constructor
  · refine (angle_bound (orth ξ π) hp hne).congr ?_ (.of_forall rfl)
    filter_upwards [(hp.lin lin_space).ne hne] with i hi
    rw [orth, angle_sub _ _ hi]
  · have hn : π₀ ≠ 0 := fun h => hne (congrArg space h)
    refine (orth_bound (angleVec ξ π) hp hn).congr (.of_forall ?_) (.of_forall rfl)
    intro
    rw [angleVec, orth_sub]; rfl

theorem time_space_size (ξ : Hy (V 4)) {n : Hy (V 4)}
    (hn : Ev (n 0 = 1)) (hb : ‖n‖ ≲ 1) :
    ‖ξ‖ ≐ |ξ ⬝ᵥ n| + ‖space ξ‖ := by
  constructor
  · have he : Ev (ξ = vecT (ξ ⬝ᵥ n - space ξ ⬝ᵥ space n) (space ξ)) := by
      filter_upwards [hn] with i h
      rw [dot_split, h, mul_one, add_sub_cancel_right, vecT_space]
    vgrow [hb, he, lin_vecT.bound (ξ ⬝ᵥ n - space ξ ⬝ᵥ space n, space ξ),
      bil_dot.bound (space ξ) (space n), lin_space.bound n]
  · ugrow [hb, bil_dot.bound ξ n, lin_space.bound ξ]

/-! ## Inner regularization -/

theorem seed_zero {a : ℝ} (ha : 0 < a) {ξ π : V 4} (h : 2 * a ≤ axisGap ξ π) :
    seed a ξ π = 0 := by
  have hr : 2 ≤ rad (a⁻¹ • gapVec ξ π) := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr ha), le_inv_mul_iff₀ ha, mul_comm]
    exact h.trans (norm_le_rad _)
  rw [seed, ← rad_sq, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rarith [hr, sq_nonneg (rad (a⁻¹ • gapVec ξ π) - 2)]

theorem seed_nonneg (a : ℝ) (ξ π : V 4) : 0 ≤ seed a ξ π :=
  mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)

theorem seed_le (a : ℝ) (ξ π : V 4) : seed a ξ π ≤ a ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg _) (Real.smoothTransition.le_one _)

theorem seed_full {a : ℝ} (ha : 0 < a) {ξ π : V 4} (h : rad (gapVec ξ π) ≤ a) :
    seed a ξ π = a ^ 2 := by
  have hr : rad (a⁻¹ • gapVec ξ π) ≤ 1 := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]; exact h
  rw [seed, ← rad_sq, Real.smoothTransition.one_of_one_le, mul_one]
  rarith [pow_le_pow_left₀ (rad_nonneg _) hr 2]

theorem seed_size {a : Hy ℝ} (ha : Ev (0 < a)) (ξ π : Hy (V 4)) :
    seed a ξ π + axisGap ξ π ^ 2 ≐ (a + axisGap ξ π) ^ 2 := by
  have hp : Ev (0 ≤ seed a ξ π) := .of_forall (seed_nonneg ..)
  have hu : Ev (seed a ξ π ≤ a ^ 2) := .of_forall (seed_le ..)
  have hx : Ev (0 ≤ axisGap ξ π) := .of_forall (norm_nonneg _)
  by_cases h : Ev (rad (gapVec ξ π) ≤ a)
  · have he : Ev (seed a ξ π = a ^ 2) := by
      filter_upwards [ha, h] with i ha h using seed_full ha h
    ugrow [he, ha, hx]
  · have hl : Ev (a < rad (gapVec ξ π)) := (ev_not.mpr h).mono not_le.mp
    have hr : rad (gapVec ξ π) ≐ axisGap ξ π := rad_size _
    ugrow [hp, hu, hx, ha, hl, hr]

/-! ## The denominator and the exact identity -/

namespace Query

def gap (w : Query) := w.a + axisGap w.ξ w.π

theorem gap_pos (w : Query) (ha : 0 < w.a) : 0 < w.gap :=
  add_pos_of_pos_of_nonneg ha (norm_nonneg _)

structure Region (w : Hy Query) (s : Sense) (π₀ : V 4) : Prop where
  he : To w.e 1
  ha : Ev (0 < w.a)
  hp : To w.π π₀
  ne : space π₀ ≠ 0
  sheet : Ev (TieAlgebra.sheet w.π = s)

namespace Region
variable {w : Hy Query} {s : Sense} {π₀ : V 4} (h : Region w s π₀)
include h

theorem sp_ne : Ev (space w.π ≠ 0) := (h.hp.lin lin_space).ne h.ne

theorem time : Ev (w.n 0 = 1) := by
  filter_upwards [h.sp_ne, h.he.ev reg] with i hn hg using hg.base.time_rootRay _ hn

theorem ray : To w.n (pole s 1 (space π₀)) := by
  refine (pole_to s h.he (h.hp.lin lin_space) h.ne).of_ev ?_
  filter_upwards [h.sheet] with i hs
  rw [n, hs]; rfl

theorem coercive : Ev (0 ≤ w.B) ∧ w.B ≐ ‖space (angleVec w.ξ w.π)‖ ^ 2 := by
  let c : Hy ℝ := spCoeff w.ξ w.π
  let v : Hy (V 3) := space (angleVec w.ξ w.π)
  obtain ⟨hn, hr⟩ := transverse_size (v := v) s h.he (h.hp.lin lin_space)
    h.ne (.of_forall (orth_perp (space w.ξ) (space w.π))) c
  have he : Ev (w.B = transverse s w.e (space w.π) (c • space w.π + v)) := by
    filter_upwards [h.sheet] with i hs
    rw [B, b, n, hs]
    simp only [v, angleVec, space_sub, space_smul, c, add_sub_cancel]
    rfl
  change Ev (0 ≤ w.B) ∧ w.B ≐ ‖v‖ ^ 2
  exact ⟨by ugrow [hn, he], by ugrow [hr, he]⟩

theorem denom : w.D ≐ w.gap ^ 2 := by
  obtain ⟨hn, hb⟩ := h.coercive
  have ht : axisGap w.ξ w.π ≐ |w.r| + ‖space (angleVec w.ξ w.π)‖ :=
    (angle_size w.ξ h.hp h.ne).symm.trans (time_space_size _ h.time h.ray.norm_bound)
  have hr : w.B + w.r ^ 2 ≐ axisGap w.ξ w.π ^ 2 := by ugrow [ht, hn, hb]
  have hp : Ev (0 ≤ seed w.a w.ξ w.π) := .of_forall (seed_nonneg ..)
  unfold gap D Query.h
  ugrow [seed_size h.ha w.ξ w.π, hr, hn, hp]

theorem dne : Ev (w.D ≠ 0) := by
  have hp : Ev (0 < w.gap) := h.ha.mono (gap_pos _)
  ugrow [hp, h.denom]

theorem aligned : Ev (w.B = 0 → ∃ c : ℝ, space w.ξ = c • space w.π) := by
  refine ev_imp.mpr fun hb => ?_
  have he : Ev (‖space (angleVec w.ξ w.π)‖ = 0) := by ugrow [hb, h.coercive.2]
  filter_upwards [he] with i he
  rw [norm_eq_zero, angleVec, space_sub, space_smul, sub_eq_zero] at he
  exact ⟨_, he⟩

theorem exact_ev [Primitive] [KitSym] [KitSymOK] [Pencil.API] [Pencil.KernelAPI]
    [DispersionAPI] [PencilCompact] [KitPencil] [KitFlux]
    (hx : Ev (rad w.ξ = 1)) (hp : Ev (high w.π = 1)) :
    Ev (w.mismatch w.ξ w.ans = w.l • w.rayTerm + w.u • w.offTerm + w.error) := by
  filter_upwards [hx, hp, h.time, h.he.ev sane, h.sp_ne, h.dne, h.aligned]
    with i hx hp hn he hsp hd hal
  refine identity _ hn hp fun hl => ?_
  have hxi : space w.ξ ≠ 0 := fun hz => hl (low_zero hn hx hz).self_of_nhds
  exact ⟨hd, he.reducer _ (lift_ne w.n hxi), cancel_beat he _ hsp hxi hal⟩

end Region

end Query

/-! ## Cone -/

theorem root_onCone [Primitive] [KitSym] {e : Mat 4 4} (he : Sane e)
    (s : Sense) (u : V 3) : OnCone (rootCov (solderMetric e) s u) s := by
  rw [OnCone, space_rootCov, rootCov, vecT_zero, ← mul_neg, ← mul_add, neg_add_eq_sub,
    abs_mul, Sense.abs_val, one_mul, abs_sub_comm]
  exact (he.disp.root_close s u).trans (mul_le_mul_of_nonneg_right (by norm_num) (rad_nonneg u))

theorem Query.exact_cone [Primitive] [KitSym] [KitSymOK] [Pencil.API] [Pencil.KernelAPI]
    [DispersionAPI] [PencilCompact] [KitPencil] [KitFlux]
    {w : Hy Query} (he : To w.e 1) (ha : Ev (0 < w.a))
    (hx : Ev (rad w.ξ = 1)) (hp : Ev (rad w.π = 1)) {s : Hy Sense}
    (hc : Ev (OnCone w.π s)) :
    Ev (w.mismatch w.ξ w.ans = w.l • w.rayTerm + w.u • w.offTerm + w.error) := by
  obtain ⟨π₀, h₀, ht⟩ := To.of_compact (isCompact_rad_eq _) hp
  obtain ⟨s₀, hs⟩ := sense_std (sheet w.π)
  have hh : Ev (high w.π = 1) := by
    filter_upwards [hc, hp] with i hc hp using (hc.full hp).1
  have hn : space π₀ ≠ 0 := by
    intro hz
    have hr := ht.ev (high_zero h₀ (.inr hz))
    exact ev_const.mp (by
      filter_upwards [hr, hh] with i hr hh using one_ne_zero (hh.symm.trans hr))
  exact Region.exact_ev ⟨he, ha, ht, hn, hs⟩ hx hh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra
