module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Stride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.Short
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.PinLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.Angular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NSProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two actual orbits for the sharp gain profile (Ao1)

We accumulate reference log gains on the projective lifts of two horizon
generators (one staying near the sink in the past, another visiting the
source). Consider through-rays with the specified causal continuation. The
indices split into two runs determined by the target's depth. After trimming
boundedly many end blocks of each run, the phase along the ray stays near the
corresponding limiting pole on seam sections.

* First the horizon generator marked by the target angle stays near the
  pole, by angular dynamics.
* Thus the ray's position stays near the pole, by causal shadowing.
* Then the ray's phase stays near the lifted pole, or else even a short
  forward continuation would enter the strict post side.

Hence we can use the local gain comparison throughout the trimmed run.
At the source this is the sharp pin input; at the sink, contraction.

At the end: variant for the single-pole setting (crease comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

section
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar Graph
open Graph.HJ (seam)
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section Accounting

section

/-!
## Lifting to projective phase

A horizon generator lifts to the projective ray flow. We only have a gap
function (not an optical function across the horizon); we derive the ray
equation modulo a scalar, then integrate the scalar.
-/

/-! ### A normal multiplier -/

def radial (p : V 4) := tx 0 (angle (sp p))

lemma diff_radial {p : V 4} (hp : sp p ≠ 0) : DifferentiableAt ℝ radial p := by
  have hs : ContDiffAt ℝ 1 sp p := (txCLE 3).symm.contDiff.contDiffAt.snd
  have ha := (contDiffAt_angle hp).comp p hs
  have hd : ContDiffAt ℝ 1 radial p := (txCLE 3).contDiff.contDiffAt.comp p
    ((contDiffAt_const (c := (0:ℝ))).prodMk ha)
  exact hd.differentiableAt one_ne_zero

variable {o : ℝ} {h : RadGraph} {p : V 4}

/-- At a constrained minimum the differential is proportional to that of
the gap. Apply the free minimum principle after radial projection. -/
lemma normal (reg : h.Reg 2 (Iio o)) (ht : p 0 < o) (hp : h.gap p = 0)
    {L : V 4 → ℝ}
    (minimum : ∀ q : V 4, q 0 < o → h.gap q = 0 → L p ≤ L q) :
    ∃ c, ∀ w, fderiv ℝ L p w = c * fderiv ℝ h.gap p w := by
  by_cases dL : DifferentiableAt ℝ L p
  case neg =>
    rw [fderiv_zero_of_not_differentiableAt dL]
    exact ⟨0, fun _ => (zero_mul _).symm⟩
  have he := RadGraph.proj_eq hp
  have hm : IsLocalMin (L ∘ h.proj) p := by
    filter_upwards [((continuous_apply 0).tendsto p).eventually (gt_mem_nhds ht)] with q hq
    rw [Function.comp_apply, Function.comp_apply, he]
    exact minimum _ (by rwa [RadGraph.proj_zero]) (reg.gap_proj hq)
  have dgap := (reg.cd_gap_zero ht hp).differentiableAt (by decide)
  have dr := diff_radial (reg.sp_ne ht hp)
  have de : h.proj = id - h.gap • radial :=
    funext fun q => eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp (h.sub_proj q)).symm
  have dp := (hasFDerivAt_id p).sub (dgap.hasFDerivAt.smul dr.hasFDerivAt)
  rw [hp, zero_smul, zero_add, ← de] at dp
  have ld : HasFDerivAt L (fderiv ℝ L p) (h.proj p) := by
    rw [he]; exact dL.hasFDerivAt
  have e := hm.hasFDerivAt_eq_zero (ld.comp p dp)
  refine ⟨fderiv ℝ L p (radial p), fun w => ?_⟩
  have ew : fderiv ℝ L p (w - fderiv ℝ h.gap p w • radial p) = 0 := DFunLike.congr_fun e w
  rwa [map_sub, map_smul, smul_eq_mul, mul_comm, sub_eq_zero] at ew

def normalP (h : RadGraph) (p : V 4) := sp (grad h.gap p)

lemma normalP_angle (reg : h.Reg 2 (Iio o)) (ht : p 0 < o) (hp : h.gap p = 0) :
    normalP h p ⬝ᵥ angle (sp p) = 1 := by
  have hd := (reg.cd_gap_zero ht hp).differentiableAt (by decide)
  have hr := RadGraph.fderiv_gap_ray (reg.sp_ne ht hp) hd
  rwa [← grad_dot, dot_tx_zero] at hr

lemma normalP_ne (reg : h.Reg 2 (Iio o)) (ht : p 0 < o) (hp : h.gap p = 0) :
    normalP h p ≠ 0 := by
  intro hz
  have e := normalP_angle reg ht hp
  rw [hz, zero_dotProduct] at e
  exact zero_ne_one e

lemma normalP_cd (reg : h.Reg 2 (Iio o)) (ht : p 0 < o) (hp : h.gap p = 0) :
    ContDiffAt ℝ 1 (normalP h) p :=
  ((txCLE 3).symm.contDiff.contDiffAt.comp p
    ((reg.cd_gap_zero ht hp).grad (by decide))).snd

/-! ### Integrating factor -/

/-- If `P` solves the momentum equation with forcing `F` up to a
pointwise scalar, normalize it along time by a positive integrating
factor. `R` is an auxiliary continuous test for the scalar. -/
lemma factor {P F R : ℝ → V 3}
    (cd : ∀ t ∈ Iio o, ContDiffAt ℝ 1 P t)
    (cF : ContinuousOn F (Iio o)) (cR : ContinuousOn R (Iio o))
    (one : ∀ t ∈ Iio o, P t ⬝ᵥ R t = 1)
    (src : ∀ t ∈ Iio o, ∃ c : ℝ, HasDerivAt P (c • P t + F t) t) :
    ∃ σ : ℝ → ℝ, ∀ t ∈ Iio o, 0 < σ t ∧ HasDerivAt (σ • P) (σ t • F t) t := by
  let a := fun t => (deriv P t - F t) ⬝ᵥ R t
  have ca : ContinuousOn a (Iio o) := by
    have hd : ContinuousOn (deriv P) (Iio o) := by
      intro t ht
      exact (((cd t ht).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    exact (hd.sub cF).dotProduct cR
  obtain ⟨s, hs⟩ := exists_lt o
  let σ (t : ℝ) := Real.exp (-(∫ u in s..t, a u))
  refine ⟨σ, fun t ht => ⟨Real.exp_pos _, ?_⟩⟩
  have dσ : HasDerivAt σ (σ t * -a t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (ca.mono (ordConnected_Iio.uIcc_subset hs ht)).intervalIntegrable
      (ca.stronglyMeasurableAtFilter isOpen_Iio _ ht)
      (ca.continuousAt (Iio_mem_nhds ht))).neg.exp
  obtain ⟨c, dc⟩ := src t ht
  have ac : a t = c := by
    dsimp only [a]
    rw [dc.deriv, add_sub_cancel_right, smul_dotProduct, one t ht, smul_eq_mul, mul_one]
  rw [ac] at dσ
  have d := dσ.smul dc
  rwa [smul_add, smul_smul, mul_neg, neg_smul, add_right_comm, add_neg_cancel, zero_add] at d

/-! ### Tangency -/

variable {g : Met}

lemma unique_tangent {A : Mat 4 4} (s : Sliced A) {k v : V 4}
    (hne : sp k ≠ 0) (mono : (Cone.ofSlice A).mono k)
    (hv : (Cone.ofSlice A).causal v) (unit : v 0 = 1) (dot : k ⬝ᵥ v ≤ 0) :
    minSpeed A (Pi.single 0 1) k = 0 ∧ v = tang A (sp k) := by
  have nn := s.mono_iff_minSpeed.mp mono
  have lower := s.minSpeed_le k hv
  rw [unit, mul_one] at lower
  refine ⟨(lower.trans dot).antisymm nn, ?_⟩
  rw [tang_eq s hne, ← s.minVel_tx (k 0), tx_sp]
  rw [Cone.ofSlice_eq] at hv
  exact (s.speedData hne).eq_minVel hv (by simpa using unit) ((dot.trans nn).antisymm lower)

variable {x : V 3} {e : Phase}

lemma unit_lift : rad (lift h 0 x).2 = 1 := rad_angle _

/-- Every other ray velocity at a null conormal is transverse, pointing
to the post side. -/
lemma LiftNull.transverse (hn : LiftNull h g x)
    (hd : DifferentiableAt ℝ h.gap (h.pt (0, x)))
    (life : Lives g 0 e 0)
    (eq : e.1 = sp (h.pt (0, x))) (unit : rad e.2 = 1)
    (ne : e ≠ lift h 0 x) :
    ∃ d > (0:ℝ), HasDerivAt (fun t => h.gap (tx t (ray g 0 e t).1)) d 0 := by
  have ep : tx 0 e.1 = h.pt (0, x) := by rw [eq]; exact tx_sp (h.pt (0, x))
  rw [← ep] at hd
  have hg := hd.hasFDerivAt
  nth_rw 2 [← ray_self g 0 e] at hg
  have dd := hg.comp_hasDerivAt 0 life.base_deriv
  rw [ray_self] at dd
  refine ⟨_, ?_, dd⟩
  by_contra! hle
  obtain ⟨c, hc, hcov⟩ := hn
  unfold Bichar.cov at hcov
  rw [show (lift h 0 x).1 = e.1 from eq.symm, ← ep] at hcov
  have s := life.start.1.sliced
  have hy : (lift h 0 x).2 ≠ 0 := rad_pos_iff.mp (unit_lift.symm ▸ zero_lt_one)
  have w := wav_spec s hy
  have same := (unique_tangent s (w.sp_ne s) (w.mono s)
    (tang_causal s life.start.2) (tang_time _ _)
    ((hcov _).trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le hle))).2
  rw [sp_wav] at same
  have v := congrArg sp same
  rw [sp_tang, sp_tang, vel_eq_iff s life.start.2 hy, dir_eq unit, dir_eq unit_lift] at v
  exact ne (Prod.ext eq v)

lemma LiftNull.unique (hn : LiftNull h g x)
    (hd : DifferentiableAt ℝ h.gap (h.pt (0, x)))
    (life : Lives g 0 e 0)
    (eq : e.1 = sp (h.pt (0, x))) (unit : rad e.2 = 1)
    (hz : ∀ᶠ t in 𝓝 0, h.gap (tx t (ray g 0 e t).1) = 0) : e = lift h 0 x := by
  by_contra ne
  obtain ⟨_, pos, dd⟩ := hn.transverse hd life eq unit ne
  exact pos.ne' (dd.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq hz))

/-! ### Generator lift -/

variable {G : Horizon}

section
variable (r : ∀ p, Bichar.Regular g p) (b : G.Basic 2 (Iio o)) (n : G.Null g (Iio o))

lemma grad_mono (nu : G.Null g (Iio o)) (ht : p 0 < o) (hp : G.gap p = 0) :
    (Cone.ofSlice (g p)).mono (grad G.gap p) := fun _ hv => by
  rw [grad_dot]
  exact nu.outflow ht hp hv

include r b n

lemma attains {t : ℝ} (ht : t < o) (hx : rad x = 1) :
    let p := G.cyl (t, x)
    defect g G.gap p = 0 ∧
      HasDerivAt (fun s => G.cyl (s, x)) (tang (g p) (normalP G.toRadGraph p)) t := by
  have hk := b.deriv_cyl_time (by decide) ht hx
  have hp := b.gap_cyl ht hx
  have s := (r (G.cyl (t, x))).sliced
  have hu := unique_tangent s (normalP_ne b.reg ht hp) (grad_mono n ht hp)
    (n.causal ht hx) hk
  rw [grad_dot, b.deriv_gap_cyl (by decide) isOpen_Iio.uniqueDiffOn ht hx] at hu
  obtain ⟨zero, vel⟩ := hu le_rfl
  rw [s.minSpeed_sp] at zero
  exact ⟨zero, vel ▸ (b.diff_cyl (by decide) ht hx).hasDerivAt⟩

lemma momentum {t : ℝ} (ht : t < o) (hx : rad x = 1) :
    let p := G.cyl (t, x)
    let P := normalP G.toRadGraph
    ∃ c : ℝ, HasDerivAt (fun s => P (G.cyl (s, x))) (c • P p + force g p (P p)) t := by
  intro p P
  have hp : G.gap p = 0 := b.gap_cyl ht hx
  obtain ⟨zero, dz⟩ := attains r b n ht hx
  have low (q : V 4) (hq : q 0 < o) (hq' : G.gap q = 0) : 0 ≤ defect g G.gap q := by
    have s := (r q).sliced
    have m := s.mono_iff_minSpeed.mp (grad_mono n hq hq')
    rwa [s.minSpeed_sp] at m
  obtain ⟨c, dc⟩ := normal b.reg ht hp (fun q hq hq' => zero.trans_le (low q hq hq'))
  have grad_eq : grad (defect g G.gap) p = c • grad G.gap p :=
    funext fun i => dc (Pi.single i 1)
  have d := force_defect (r p) (b.reg.cd_gap_zero ht hp) (normalP_ne b.reg ht hp)
  rw [grad_eq, sp_smul, add_comm (force g p _)] at d
  change fderiv ℝ P p (tang (g p) (P p)) = c • P p + force g p (P p) at d
  refine ⟨c, ?_⟩
  rw [← d]
  have ht' := ((normalP_cd b.reg ht hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    t dz
  exact ht'

lemma raw (hx : rad x = 1) :
    ∃ c : ℝ → Phase, (rays g).Sol c (Iio o) ∧
      ∀ t ∈ Iio o, gen G x t = normed (c t) := by
  let z t := G.cyl (t, x)
  let X t := sp (z t)
  let P t := normalP G.toRadGraph (z t)
  have gap (t) (ht : t < o) : G.gap (z t) = 0 := b.gap_cyl ht hx
  have eq (t) : tx t (X t) = z t := tx_sp (z t)
  have ne (t) (ht : t < o) : P t ≠ 0 := normalP_ne b.reg ht (gap t ht)
  have cz (t) (ht : t < o) : ContDiffAt ℝ 1 z t :=
    ((b.cd_cyl ht hx).of_le (by decide)).comp t
      (f := fun s => (s, x)) (contDiffAt_id.prodMk contDiffAt_const)
  have cX (t) (ht : t < o) : ContinuousAt X t :=
    ((txCLE 3).symm.continuous.continuousAt.comp (cz t ht).continuousAt).snd
  have cd (t) (ht : t ∈ Iio o) : ContDiffAt ℝ 1 P t :=
    (normalP_cd b.reg ht (gap t ht)).comp t (cz t ht)
  have cR : ContinuousOn (fun t => angle (X t)) (Iio o) := by
    intro t ht
    have a : ContDiffAt ℝ 1 angle (X t) := contDiffAt_angle (b.reg.sp_ne ht (gap t ht))
    exact (a.continuousAt.comp (cX t ht)).continuousWithinAt
  have cF : ContinuousOn (fun t => force g (z t) (P t)) (Iio o) := by
    have eF : (fun t => force g (z t) (P t)) = fun t => (field g (t, X t, P t)).2 := by
      funext t
      simp only [field, eq]
    rw [eF]
    intro t ht
    have hdom : (t, X t, P t) ∈ domain g := ⟨r _, ne t ht⟩
    exact ((cd1_field hdom).continuousAt.comp (f := fun t => (t, X t, P t))
      (continuousAt_id.prodMk ((cX t ht).prodMk (cd t ht).continuousAt))).snd.continuousWithinAt
  obtain ⟨σ, hσ⟩ := factor cd cF cR
    (fun t ht => normalP_angle b.reg ht (gap t ht)) (fun _ ht => momentum r b n ht hx)
  refine ⟨fun t => rescale (σ t) (X t, P t), ?_, ?_⟩
  · intro t ht
    obtain ⟨pos, d⟩ := hσ t ht
    refine ⟨⟨r _, smul_ne_zero pos.ne' (ne t ht)⟩, ?_⟩
    rw [field_rescale pos]
    have dx := (attains r b n ht hx).2.sp
    rw [sp_tang] at dx
    simp only [field, eq]
    exact (dx.prodMk d).hasDerivWithinAt
  · intro t ht
    rw [normed_rescale (hσ t ht).1]
    change (X t, angle (P t)) = normed (X t, P t)
    rw [angle_eq_dir (ne t ht)]
    rfl

omit r b n in
lemma gen_base (t : ℝ) : tx t (gen G x t).1 = G.cyl (t, x) := tx_sp (G.cyl (t, x))

lemma gen_graph (pos : 0 < o) (hx : rad x = 1) :
    Track g {p | G.gap p = 0} (gen G x) (Iic 0) := by
  obtain ⟨c, sol, eq⟩ := raw r b n hx
  have sub : Iic 0 ⊆ Iio o := fun _ hs => lt_of_le_of_lt hs pos
  refine ⟨fun _ _ => rad_angle _, ?_, ?_, ?_⟩
  · intro s hs
    rw [gen_base]
    exact b.gap_cyl (sub hs) hx
  · intro s hs t ht
    rw [eq s (sub hs), lives_normed]
    exact (good g).lives_of_sol isPreconnected_Iio sol (sub hs) (sub ht)
  · intro s hs t ht
    rw [eq s (sub hs), pRay_normed, eq t (sub ht)]
    exact congrArg normed ((good g).eq_of_sol isPreconnected_Iio sol (sub hs) (sub ht))

end

end

variable {ge g g₀ : Met} {G : Horizon} {m : NSModel} {o T χ : ℝ}
  {v : ℝ × V 3 → V 3} {depth : V 3 → ℕ∞}

/-! ## Angular runs -/

inductive Side where
  | src
  | sink

def Side.pt (s : Side) (m : NSModel) :=
  match s with
  | .src => m.src
  | .sink => m.sink

def side (d : ℕ∞) (i : ℕ) : Side :=
  if (i : ℕ∞) < d then .sink else .src

/-- A homogeneous run `[a,b)` with respect to the depth cutoff. -/
def Run (s : Side) (d : ℕ∞) (a b : ℕ) : Prop :=
  ∀ i ∈ Ico a b, side d i = s

namespace Ready

variable (h : Ready ge g g₀ G m o T χ v depth)
include h

lemma pole_unit (s : Side) : rad (s.pt m) = 1 := by
  cases s
  · exact h.good.model.src_mem
  · exact h.good.model.sink_mem

/-- Recover the contraction part of `NS.stats_of_flow`, repeating its transfer
step. (Here we need both contraction and the already chosen depth.) -/
lemma dichotomy :
    NS.Dichotomy {x | rad x = 1} m.src m.sink m.radius
      (fun k x => G.flow (seam T k, x)) := by
  have hv := h.along.field
  have hK := isCompact_rad_eq (n := 3) 1
  have ht (k) : seam T k ∈ Iio o :=
    (HJ.seam_nonpos h.good.T_pos.le k).trans_lt hv.zero_mem
  have hc : TendsCOn 1 atTop
      (fun k x => (odeC v).flow (seam T (k + 1)) x (seam T k))
      (fun x => SphereField.φ m.B (T, x)) {x | rad x = 1} :=
    fun _ => NS.block_tends h.good.field h.along.tends
  rw [h.along.flow]
  refine h.good.model.transfer hK (fun k => hv.bijOn_flow hv.zero_mem (ht k)) ?_ ?_
    (hc.tendstoUniformlyOn hK) ?_
  · intro k x hx
    apply ContinuousAt.continuousWithinAt
    exact (hv.cd_φ (ht k) hx).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  · exact fun k _ hx => hv.flow_φ (ht (k + 1)) (ht k) hx
  · simpa only [one_div_mul_eq_div] using
      hc.eventually_dist_le hK le_rfl (show 0 < (1 : ℝ) / 4 by norm_num)

lemma stats :
    NS.Stats {x | rad x = 1} m.src m.sink m.radius
      (fun k x => G.flow (seam T k, x)) depth G.star := by
  rw [h.along.flow]
  exact h.along.stats

omit h in
lemma by_halving (P : ℝ → Prop) (start : P 2)
    (step : ∀ d > 0, P d → P (d / 2)) {ε} (hε : 0 < ε) : ∃ d < ε, P d := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1:ℝ)/2 < 1 by norm_num)
  refine ⟨_ * 2, (lt_div_iff₀ zero_lt_two).mp hk, ?_⟩
  clear hk
  induction k with
  | zero => rwa [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, mul_right_comm, mul_one_div]
    exact step _ (by positivity) ih

/-- On a run, apart from a bounded number of end seams, the target angle
is close to the corresponding pole. Uniform in label and run. -/
lemma angles (s : Side) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ x, rad x = 1 → ∀ a b, Run s (depth x) a b →
      ∀ i, a + D ≤ i → i + D ≤ b →
        dist (G.flow (seam T i, x)) (s.pt m) < ε := by
  let P (d : ℝ) := ∃ D : ℕ, ∀ x, rad x = 1 → ∀ a b, Run s (depth x) a b →
      ∀ i, a + D ≤ i → i + D ≤ b →
        dist (G.flow (seam T i, x)) (s.pt m) ≤ d
  suffices ∃ d < ε, P d by
    obtain ⟨d, hd, D, hD⟩ := this
    exact ⟨D, fun x hx a b hr i hi hib => (hD x hx a b hr i hi hib).trans_lt hd⟩
  refine by_halving P ?_ ?_ hε
  · refine ⟨0, fun x hx a b _ i _ _ => (dist_le_norm_add_norm ..).trans
      ((add_le_add (norm_le_rad _) (norm_le_rad _)).trans ?_)⟩
    have hi := (HJ.seam_nonpos h.good.T_pos.le i).trans_lt h.pos
    rw [h.basic.rad_flow hi hx, h.pole_unit, one_add_one_eq_two]
  rintro d hd ⟨D, hD⟩
  have δ : 0 < d / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.stats.threshold.and
    ((h.dichotomy.toSrc δ).and (h.dichotomy.toSink δ)))
  refine ⟨D + N + 2, fun x hx a b hr i hi hb => ?_⟩
  specialize hD x hx a b hr
  cases s with
  | src =>
    cases i with
    | zero => omega
    | succ j =>
      have hsrc := hr j ⟨by omega, by omega⟩
      have hn : N ≤ j := by omega
      have hlo : ¬ (j : ℕ∞) < depth x := by simpa [side] using hsrc
      have hlo' := lt_of_not_ge ((hN j hn).1 x hx |>.not.mp hlo)
      refine ((hN j hn).2.1 x hx hlo').trans ?_
      have hh := hD j (by omega) (by omega)
      simp only [Side.pt] at hh
      linarith only [hh]
  | sink =>
    have hsink := hr (i+1) ⟨by omega, by omega⟩
    have hn : N ≤ i := by omega
    have hlo : ((i+1 : ℕ) : ℕ∞) < depth x := by simpa [side] using hsink
    have hlo' := ((hN (i+1) (by omega)).1 x hx).mp hlo
    refine ((hN i hn).2.2 x hx hlo').trans ?_
    have hh := hD (i+1) (by omega) (by omega)
    simp only [Side.pt] at hh
    linarith only [hh]

/-- Comparison to counting visits to a small closed angular disk around
the limiting sink. It traps strictly forward on deep seams, and membership
there agrees with being before the depth, up to a bounded buffer. Thus
counting consecutive visits backwards starting at any fixed sufficiently
deep seam gives the depth up to bounded error. -/
public lemma sink_disk :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ D : ℕ, ∀ᶠ i : ℕ in atTop, ∀ x, rad x = 1 →
      let d (j : ℕ) := rad (G.flow (seam T j, x) - m.sink)
      (((i + D : ℕ) : ℕ∞) < depth x → d i < δ) ∧
      (d i ≤ δ → (i : ℕ∞) < depth x) ∧
      (d (i+1) ≤ δ → d i < δ) := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h.good.model.apart)] with δ hδ
  obtain ⟨D, hD⟩ := h.angles .sink (half_pos hδ.1)
  refine ⟨D, ?_⟩
  have sep (y : V 3) (hy : rad (y - m.sink) ≤ δ) : m.radius ≤ dist y m.src := by
    have hi : dist y m.sink ≤ δ := by rw [dist_eq_norm]; exact (norm_le_rad _).trans hy
    linarith only [hi, dist_triangle_left m.sink m.src y, hδ.2]
  have close (y : V 3) (hy : dist y m.sink < δ / 2) : rad (y - m.sink) < δ := by
    have hi : Real.sqrt (3 : ℕ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [dist_eq_norm] at hy
    refine (rad_le _).trans_lt ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_lt ?_)
    linarith only [hy]
  have pos : 0 < δ / 8 := by linarith only [hδ.1]
  filter_upwards [eventually_ge_atTop D, h.stats.threshold, h.dichotomy.toSink pos]
    with i hi test trap x hx
  refine ⟨?_, fun hy => (test x hx).mpr (sep _ hy), ?_⟩
  · intro lo
    have sink : Run .sink (depth x) 0 (i+D) :=
      fun j hj => ite_eq_left ((ENat.natCast_lt_natCast.mpr hj.2).trans lo)
    exact close _ (hD x hx 0 (i+D) sink i (by omega) le_rfl)
  · intro hy
    refine close _ ((trap x hx (sep _ hy)).trans_lt ?_)
    rw [dist_eq_norm]
    linarith only [(norm_le_rad _).trans hy, hδ.1]

end Ready

/-! ## Accumulating a profile from two runs -/

open Real in
lemma noise_mono : Monotone sigNoise := by
  intro i j h
  unfold sigNoise
  refine log_le_log (by positivity) (add_le_add_right ?_ 2)
  by_cases hi : 1 < i
  · have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
    exact max_le_max (log_le_log (log_pos hi') <|
      log_le_log (one_pos.trans hi') (Nat.cast_le.mpr h)) le_rfl
  · push Not at hi
    interval_cases i <;> simp

lemma le_noise {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    B ≤ B / sigNoise 0 * sigNoise n :=
  (div_mul_cancel₀ B (sigNoise_pos 0).ne').ge.trans <|
    mul_le_mul_of_nonneg_left (noise_mono (Nat.zero_le _))
      (div_nonneg hB (sigNoise_pos 0).le)

def cumul (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f i

lemma cumul_diff (f) (n) : cumul f (n+1) - cumul f n = f n := by
  rw [cumul, Finset.sum_range_succ, cumul, add_sub_cancel_left]

def pad (k : ℕ) (f : ℕ → ℝ) (i : ℕ) := if k ≤ i then f i else 0

lemma cumul_pad (k n : ℕ) (f) :
    cumul (pad k f) n = ∑ i ∈ Finset.Ico k n, f i := by
  unfold cumul pad
  rw [← Finset.sum_filter]
  congr 1
  ext; simp [and_comm]

/-- Compare on each run separately. -/
lemma profile_estimate (n : ℕ) (d : ℕ∞) (f : ℕ → ℝ) (ref : Side → ℕ → ℝ)
    (K : Side → ℝ)
    (h : ∀ s a b, Run s d a b → b ≤ n →
      ∑ i ∈ Finset.Ico a b, |f i - ref s i| ≤ K s * sigNoise n) :
    |cumul f n - profile (cumul (ref .src)) (cumul (ref .sink)) d n| ≤
      (K .sink + K .src) * sigNoise n := by
  let k := NS.count n d
  have kn : k ≤ n := NS.count_le ..
  have sink : Run .sink d 0 k := by
    intro i hi
    exact ite_eq_left (NS.lt_count.mp hi.2).2
  have src : Run .src d k n := by
    intro i hi
    exact ite_eq_right (fun hh => (not_lt.mpr hi.1) (NS.lt_count.mpr ⟨hi.2,hh⟩))
  have est s a b (hab : a ≤ b) (hr : Run s d a b) (hbn : b ≤ n) :
      |cumul f b - cumul f a - (cumul (ref s) b - cumul (ref s) a)| ≤
        K s * sigNoise n := by
    unfold cumul
    rw [← Finset.sum_Ico_eq_sub _ hab, ← Finset.sum_Ico_eq_sub _ hab,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (h s a b hr hbn)
  have fst := est _ _ _ (Nat.zero_le _) sink kn
  have zero q : cumul q 0 = 0 := by simp [cumul]
  rw [zero, zero, sub_zero, sub_zero] at fst
  have snd := est _ _ _ kn src le_rfl
  have clip_eq : clip d n = k := by rw [clip, min_comm]; rfl
  rw [add_mul, profile, clip_eq]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le ..).trans (add_le_add fst snd))
  abel

/-- Trim both ends of a run, at bounded cost, even on a short run. -/
lemma estimate_trimmed (f : ℕ → ℝ) {n b : ℕ} (hbn : b ≤ n) {B C : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i < n, f i ≤ B) (a D : ℕ)
    (mid : a + D ≤ b - D →
      ∑ i ∈ Finset.Ico (a+D) (b-D), f i ≤ C * sigNoise (b-D)) :
    ∑ i ∈ Finset.Ico a b, f i ≤ (2 * (D * B) / sigNoise 0 + |C|) * sigNoise n := by
  have short (i j k) (hj : j ≤ n) (hle : j - i ≤ k) :
      ∑ t ∈ Finset.Ico i j, f t ≤ k * B := by
    apply (Finset.sum_le_card_nsmul _ _ _ (fun t ht =>
      hb t ((Finset.mem_Ico.mp ht).2.trans_le hj))).trans
    rw [Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hB
  rw [add_mul]
  refine le_trans ?_ (add_le_add (le_noise (B := 2 * (D * B)) (by positivity) n) le_rfl)
  by_cases h : a + D ≤ b - D
  · have center := (mid h).trans
      (mul_le_mul (le_abs_self _) (noise_mono ((Nat.sub_le b D).trans hbn))
        (sigNoise_pos _).le (abs_nonneg _))
    have hh := h.trans (Nat.sub_le ..)
    have left := short a (a+D) D (hh.trans hbn) (by omega)
    have right := short (b-D) b D hbn (by omega)
    rw [← Finset.sum_Ico_consecutive f (Nat.le_add_right a D) hh,
      ← Finset.sum_Ico_consecutive f h (Nat.sub_le ..), two_mul,
      add_right_comm, add_assoc]
    exact add_le_add left (add_le_add center right)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (abs_nonneg _) (sigNoise_pos _).le)
    rw [two_mul, ← add_mul, ← Nat.cast_add]
    exact short _ _ _ hbn (by omega)

/-! ## Tracks on blocks -/

def span (T : ℝ) (a b : ℕ) : Set ℝ :=
  Icc (seam T b) (seam T a)

lemma seam_mem (hT : 0 < T) {a i b : ℕ} (lo : a ≤ i) (hi : i ≤ b) :
    seam T i ∈ span T a b :=
  ⟨HJ.seam_antitone hT.le hi, HJ.seam_antitone hT.le lo⟩

lemma span_sub (hT : 0 < T) {a b A B : ℕ} (lo : A ≤ a) (hi : b ≤ B) :
    span T a b ⊆ span T A B :=
  Icc_subset_Icc (HJ.seam_antitone hT.le hi) (HJ.seam_antitone hT.le lo)

lemma span_nonpos (hT : 0 < T) {a b : ℕ} : span T a b ⊆ Iic 0 :=
  fun _ ht => ht.2.trans (HJ.seam_nonpos hT.le a)

variable {S : Set (V 4)} {Z : ℝ → Phase} {I : Set ℝ}

lemma Track.restrict (h : Track g S Z I) {J : Set ℝ} (sub : J ⊆ I) : Track g S Z J where
  unit _ ht := h.unit _ (sub ht)
  mem _ ht := h.mem _ (sub ht)
  lives _ hs _ ht := h.lives _ (sub hs) _ (sub ht)
  follows _ hs _ ht := h.follows _ (sub hs) _ (sub ht)

/-- Map and gain of a block. -/
def step (g : Met) (T : ℝ) (i : ℕ) (e : Phase) :=
  pRay g (seam T (i+1)) e (seam T i)

def gain (g : Met) (T : ℝ) (i : ℕ) (e : Phase) :=
  cost g (seam T (i+1)) e (seam T i)

lemma Track.step_eq {a b i} (h : Track g S Z (span T a b)) (hT : 0 < T)
    (lo : a ≤ i) (hi : i < b) :
    step g T i (Z (seam T (i+1))) = Z (seam T i) :=
  h.follows _ (seam_mem hT (Nat.le_succ_of_le lo) hi) _ (seam_mem hT lo hi.le)

/-! ## Sink: gain matching from contraction -/

lemma prod_ball {α E : Type*} [PseudoMetricSpace E] {l : Filter α}
    {P : α × E → Prop} {x : E} (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ y, dist y x < ε → P (i,y) := by
  obtain ⟨A, hA, B, hB, good⟩ := mem_prod_iff.mp h
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp hB
  exact ⟨ε, hε, mem_of_superset hA (fun _ hi _ hy => good ⟨hi, sub hy⟩)⟩

lemma local_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E → F} {f₀ : E → F}
    {x : E} (h : TendsCAt 1 atTop f f₀ x) {L} (hL : ‖fderiv ℝ f₀ x‖ < L) :
    ∃ ε > 0, ∀ᶠ i in atTop, ∀ y z : E, dist y x < ε → dist z x < ε →
      dist (f i y) (f i z) ≤ L * dist y z := by
  have bd := (h.fderiv_right (m := 0) (by rw [zero_add])).tendsto.norm.eventually
    (gt_mem_nhds hL)
  obtain ⟨ε, hε, good⟩ := prod_ball ((h.eventually_contDiffAt le_rfl (by decide)).and bd)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [good] with i hi y z hy hz
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball x ε).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hi w hw).1.differentiableAt one_ne_zero)
    (fun w hw => le_of_lt (hi w hw).2) hz hy

lemma geometric (err d : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) {A L q : ℝ}
    (hL : 0 ≤ L) (hq : q < 1) (ha : 0 ≤ d a) (hb : d b ≤ A)
    (step : ∀ i ∈ Ico a b, d i ≤ q * d (i+1) ∧ err i ≤ L * d (i+1)) :
    ∑ i ∈ Finset.Ico a b, err i ≤ L / (1-q) * A := by
  have hp := sub_pos.mpr hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sub_le_self _ ha).trans hb)
    (div_nonneg hL hp.le))
  rw [← Finset.sum_Ico_sub d hab, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h, he⟩ := step i (Finset.mem_Ico.mp hi)
  apply he.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) hL

lemma match_sink {pole : Phase} {f : Phase → Phase} {u : Phase → ℝ}
    (hT : 0 < T)
    (hs : TendsCAt 1 atTop (step g T) f pole) (hf : ‖fderiv ℝ f pole‖ < 1)
    (hu : TendsCAt 1 atTop (gain g T) u pole)
    (hZ : Track g (pre G) Z (Iic 0))
    (lim : Tendsto (fun i => Z (seam T i)) atTop (𝓝 pole)) :
    Match g (pre G) T pole (fee g T Z) ∧ Tendsto (fee g T Z) atTop (𝓝 (u pole)) := by
  refine ⟨?_, hu.tendsto_apply (lim.comp (tendsto_add_atTop_nat 1))⟩
  obtain ⟨q, qlow, qhigh⟩ := exists_between hf
  obtain ⟨L, hl⟩ := exists_gt ‖fderiv ℝ u pole‖
  have hL := (norm_nonneg _).trans hl.le
  obtain ⟨r, hr, step_lip⟩ := local_lip hs qlow
  obtain ⟨s, hs', gain_lip⟩ := local_lip hu hl
  have hp := sub_pos.mpr qhigh
  let ε := min r s
  have hε : 0 < ε := lt_min hr hs'
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp lim ε hε).and (step_lip.and gain_lip))
  refine ⟨ε, hε, N, L / (1-q) * (ε+ε) / sigNoise 0, ?_⟩
  intro a b ha hab Y hY near
  have zh : Track g (pre G) Z (span T a b) := hZ.restrict (span_nonpos hT)
  refine le_trans ?_ (le_noise (by positivity) b)
  refine geometric _ (fun i => dist (Y (seam T i)) (Z (seam T i))) hab hL qhigh
    dist_nonneg ?_ ?_
  · refine (dist_triangle_right _ _ pole).trans (add_le_add (near b ⟨hab, le_rfl⟩).le
      (hN b (ha.trans hab)).1.le)
  · rintro i ⟨lo, hi⟩
    obtain ⟨stepBd, feeBd⟩ := (hN i (ha.trans lo)).2
    obtain ⟨yr, ys⟩ := lt_min_iff.mp (near (i+1) ⟨Nat.le_succ_of_le lo, hi⟩)
    obtain ⟨zr, zs⟩ := lt_min_iff.mp (hN (i+1) (Nat.le_succ_of_le (ha.trans lo))).1
    rw [← hY.step_eq hT lo hi, ← zh.step_eq hT lo hi, ← Real.dist_eq]
    exact ⟨stepBd _ _ yr zr, feeBd _ _ ys zs⟩

/-! ## Geometric convergence -/

def Side.phase (s : Side) (m : NSModel) :=
  lift m.r 0 (s.pt m)

namespace Ready

variable (h : Ready ge g g₀ G m o T χ v depth)
include h

lemma lift_null (s : Side) : LiftNull m.r g₀ (s.pt m) := by
  cases s
  · exact h.station.null_src
  · exact h.station.null_sink

lemma reg_zero : m.r.Reg 2 {0} where
  pos := by
    rintro _ x rfl hx
    exact h.station.radius_pos x hx
  cd _ hx := (h.tends _ hx).contDiffAt

lemma tends_r {α : Type*} {l : Filter α} {n : α → ℕ} (hn : Tendsto n l atTop)
    {X : α → V 3} {x} (hx : rad x = 1) (hX : Tendsto X l (𝓝 x)) (t : ℝ) :
    Tendsto (fun a => G.r (seam T (n a) + t, X a)) l (𝓝 (m.r.r (t,x))) := by
  have ht : Tendsto (fun _ => t) l (𝓝 t) := tendsto_const_nhds
  have tt := (h.tends t hx).tendsto.comp (hn.prodMk (ht.prodMk_nhds hX))
  exact tt

lemma tends_gap {α : Type*} {l : Filter α} {n : α → ℕ} (hn : Tendsto n l atTop)
    {X : α → V 3} {x} (hx : x ≠ 0) (hX : Tendsto X l (𝓝 x)) (t : ℝ) :
    Tendsto (fun a => G.gap (tx (seam T (n a) + t) (X a))) l (𝓝 (m.r.gap (tx t x))) := by
  simp only [RadGraph.gap_tx]
  exact ((continuous_rad.tendsto x).comp hX).sub (h.tends_r hn (rad_angle x)
    ((contDiffAt_angle (k := 0) hx).continuousAt.tendsto.comp hX) t)

lemma tends_pos (s : Side) :
    Tendsto (fun z : ℕ × V 3 => sp (G.pt (seam T z.1, z.2)))
      (atTop ×ˢ 𝓝 (s.pt m)) (𝓝 (s.phase m).1) := by
  simp only [Side.phase, lift, RadGraph.sp_pt]
  have xt : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 (s.pt m)) (𝓝 (s.pt m)) := tendsto_snd
  have rt := h.tends_r tendsto_fst (h.pole_unit _) xt 0
  simp only [add_zero] at rt
  exact rt.smul xt

lemma cyl_near (s : Side) {δ} (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ x, rad x = 1 → ∀ a b, Run s (depth x) a b →
      ∀ i, a + D ≤ i → i + D ≤ b →
        dist (sp (G.cyl (seam T i, x))) (s.phase m).1 < δ := by
  obtain ⟨ε, hp, hev⟩ := prod_ball (Metric.tendsto_nhds.mp (h.tends_pos s) δ hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨D, hD⟩ := h.angles s hp
  refine ⟨D + N, fun x hx a b hr i hi hb => ?_⟩
  exact hN i (by omega) _ (hD x hx a b hr i (by omega) (by omega))

end Ready

lemma uniform_in_dir {x : V 3} {P : ℕ × Phase → Prop}
    (h : ∀ p, rad p = 1 → ∀ᶠ z in atTop ×ˢ 𝓝 (x, p), P z) :
    ∃ δ > 0, ∀ᶠ i in atTop, ∀ e : Phase, rad e.2 = 1 → dist e.1 x < δ → P (i,e) := by
  suffices ∀ᶠ z in atTop ×ˢ 𝓝 x, ∀ p, rad p = 1 → P (z.1, (z.2,p)) by
    obtain ⟨δ, hp, hev⟩ := prod_ball this
    exact ⟨δ, hp, hev.mono (fun _ hi e he hu => hi e.1 hu e.2 he)⟩
  refine (isCompact_rad_eq 1).eventually_all ?_
  intro p hp
  exact (tendsto_fst.fst.prodMk (tendsto_fst.snd.prodMk_nhds tendsto_snd)).eventually (h p hp)

/-! ## Tracking in the chamber -/

variable {s t u : ℝ} {e : Phase}

lemma Tame.rays_eq (h : Tame ge g g₀ T) : rays ge = rays g := by
  have d : domain ge = domain g := by
    ext
    exact and_congr (iff_of_true (h.regular _) (h.regular_g _)) .rfl
  have f : field ge = field g := by
    funext ⟨s, e⟩
    exact field_conformal (Eventually.of_forall h.conformal)
  unfold rays
  rw [d, f]

lemma Tame.as_g (h : Tame ge g g₀ T) (tr : Track ge S Z I) : Track g S Z I where
  unit := tr.unit
  mem := tr.mem
  lives := by unfold Lives; rw [← h.rays_eq]; exact tr.lives
  follows := by unfold pRay ray; rw [← h.rays_eq]; exact tr.follows

lemma Tame.fee_eq (h : Tame ge g g₀ T) : fee ge T = fee g T := by
  unfold fee cost mult ray
  rw [h.rays_eq]

lemma through_track (h : Through ge S s e t) :
    Track ge S (pRay ge s e) (uIcc s t) where
  unit _ hu := (h.lives.sub hu).rad_pRay
  mem := h.mem
  lives _ hu _ hv := (h.lives.sub hu).p_iff.mpr (h.lives.sub hv)
  follows _ hu _ hv := (h.lives.sub hu).p_comp (h.lives.sub hv)

lemma Track.through (tr : Track ge S Z I) (conn : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    Through ge S s (Z s) t where
  lives := tr.lives _ hs _ ht
  mem u hu := by
    have hi := conn.uIcc_subset hs ht hu
    rw [← pRay_fst, tr.follows _ hs _ hi]
    exact tr.mem u hi

lemma causal [Lor.PathCalc] (h : Through ge S s e t) (le : s ≤ t) :
    (Lor.ofSlice ge).Causal S (tx s e.1) (tx t (ray ge s e t).1) := by
  nth_rw 1 [← ray_self ge s e]
  have sub : Icc s t ⊆ uIcc s t := Icc_subset_uIcc
  refine Lor.Causal.of_deriv (q := fun u => tx u (ray ge s e u).1) le
    (fun _ hu => (h.lives.sub (sub hu)).base_deriv.differentiableAt) (fun u hu => h.mem u (sub hu))
    ?_
  intro u hu
  have life := h.lives.sub (sub hu)
  rw [life.base_deriv.deriv]
  exact tang_causal life.finish.1.sliced life.finish.2

variable {k n : ℕ} {C : ℝ} {a : V 3}

lemma Transit.track (tr : Transit ge G T C k n a e) (hT : 0 < T) (hkn : k ≤ n) :
    Track ge (pre G) (pRay ge (seam T n) e) (span T k n) := by
  rw [span, ← uIcc_of_le (HJ.seam_antitone hT.le hkn)]
  exact through_track tr.through

lemma shadow_track [Lor.PathCalc] (shadow : Shadow ge G T) (hT : 0 < T)
    {δ} (hδ : 0 < δ) (C : ℝ) :
    ∃ D : ℕ, ∀ {k n i a e}, Transit ge G T C k n a e → k ≤ i → i + D ≤ n →
      dist (pRay ge (seam T n) e (seam T i)).1 (sp (G.cyl (seam T i, a))) ≤ δ := by
  obtain ⟨L, hL⟩ := shadow δ hδ C
  obtain ⟨D, hD⟩ := exists_nat_gt (L / T)
  refine ⟨D, ?_⟩
  intro k n i a e tr lo hi
  have left := HJ.seam_antitone hT.le ((Nat.le_add_right i D).trans hi)
  have right := HJ.seam_antitone hT.le lo
  have tot := tr.through.mono (show pre G ⊆ chamber (Iic 0) from fun _ hp => hp.1)
  have cut := tot.sub (Icc_subset_uIcc ⟨left, right⟩)
  have tail := causal (cut.changeStart tot) right
  rw [cut.lives.comp tot.lives] at tail
  obtain ⟨z, hz, hz0, g, sep⟩ := tr.exit
  have dt : L ≤ seam T i - seam T n := by
    have bigger := HJ.seam_antitone hT.le hi
    unfold seam at bigger ⊢
    rw [Nat.cast_add, add_mul] at bigger
    linarith only [bigger, (div_lt_iff₀ hT).mp hD]
  have est := hL _ _ z i a tr.angle_unit (causal cut left) dt rfl (tail.trans hz) hz0 g sep
  rw [pRay_fst]
  rwa [sp_tx] at est

lemma cost_add (h : Lives ge s e t) (hu : Lives ge s e u) :
    cost ge s e t + cost ge t (pRay ge s e t) u = cost ge s e u := by
  unfold cost
  rw [← h.mult_p_comp hu, Real.log_mul h.mult_pos.ne' (h.p_iff.mpr hu).mult_pos.ne', neg_add]

lemma Track.sum_fee (h : Track ge S Z (span T k n)) (hT : 0 < T) (lo : k ≤ n) :
    ∑ i ∈ Finset.Ico k n, fee ge T Z i = cost ge (seam T n) (Z (seam T n)) (seam T k) := by
  let f i := cost ge (seam T i) (Z (seam T i)) (seam T k)
  have hk := seam_mem hT le_rfl lo
  have zero : f k = 0 := by
    dsimp only [f]
    rw [cost, mult_self ge _ (h.lives _ hk _ hk).start.2,
      Real.log_one, neg_zero]
  refine Eq.trans ?_ ((Finset.sum_Ico_sub f lo).trans (by rw [zero, sub_zero]))
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨l, u⟩ := Finset.mem_Ico.mp hi
  have fst := seam_mem hT (Nat.le_succ_of_le l) u
  have snd := seam_mem hT l u.le
  have add := cost_add (h.lives _ fst _ snd) (h.lives _ fst _ hk)
  rw [h.follows _ fst _ snd] at add
  exact eq_sub_of_add_eq add

/-- Fixed-window estimates, separated here from the rest of the argument. -/
structure Window (ge g g₀ : Met) (T : ℝ) : Prop where
  base {t : ℝ} {e : Phase} : Lives g₀ 0 e t →
    Tendsto (fun w : ℕ × Phase => (ray ge (seam T w.1) w.2 (seam T w.1 + t)).1)
      (atTop ×ˢ 𝓝 e) (𝓝 (ray g₀ 0 e t).1)
  map {e : Phase} : Lives g₀ 0 e T →
    TendsCAt 1 atTop (step g T) (fun w => pRay g₀ 0 w T) e
  price {e : Phase} : Lives g₀ 0 e T →
    TendsCAt 1 atTop (gain g T) (fun w => cost g₀ 0 w T) e

lemma pad_zero (f) : pad 0 f = f := by funext i; simp [pad]

lemma Tame.fee_bounded [Flight.ShortAPI] (h : Tame ge g g₀ T)
    (sub : S ⊆ chamber (Iic 0)) :
    ∃ B ≥ 0, ∀ {k n i : ℕ} {Y}, Track ge S Y (span T k n) →
      i < n → |pad k (fee ge T Y) i| ≤ B := by
  obtain ⟨B, hb⟩ := Flight.ShortAPI.short (show Calm ge T from ⟨_,_,h⟩) T
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro k n i Y tr hi
  by_cases lo : k ≤ i
  · rw [pad, ite_eq_left lo, fee, cost, abs_neg]
    have through := tr.through ordConnected_Icc
      (seam_mem h.pos (Nat.le_succ_of_le lo) hi) (seam_mem h.pos lo hi.le)
    refine (hb _ _ _ ?_ (through.mono sub)).trans (le_abs_self _)
    rw [← HJ.seam_succ T i, sub_add_cancel_left, abs_neg, abs_of_pos h.pos]
  · rw [pad, ite_eq_right lo, abs_zero]
    exact abs_nonneg _

/-- Run comparison with a tracked source (also used for creases). -/
lemma Tame.compare [Flight.ShortAPI] (h : Tame ge g g₀ T)
    (sub : S ⊆ chamber (Iic 0))
    {k'} (track : Track ge S Z (Iic (seam T k')))
    {pole} (matched : Match g S T pole (fee ge T Z)) (k : ℕ) :
    ∃ ε > 0, ∀ A, ∃ K : ℝ, ∀ {n Y}, Track ge S Y (span T k n) →
      ∀ {l r}, r ≤ n →
      (∀ i, l + A ≤ i → i + A ≤ r → dist (Y (seam T i)) pole < ε) →
      ∑ i ∈ Finset.Ico l r,
        |pad k (fee ge T Y) i - pad k' (fee ge T Z) i| ≤ K * sigNoise n := by
  obtain ⟨ε, hε, N, M, mid⟩ := matched
  refine ⟨ε, hε, ?_⟩
  obtain ⟨B, hB, bounded⟩ := h.fee_bounded sub
  intro A
  let D := k + k' + N + A + 1
  refine ⟨2 * (D * (B+B)) / sigNoise 0 + |M|, ?_⟩
  intro n Y ty l r hi near
  refine estimate_trimmed _ hi (add_nonneg hB hB) ?_ l D ?_
  · have tz : Track ge S Z (span T k' n) := track.restrict Icc_subset_Iic_self
    exact fun _ ilt => (abs_sub ..).trans (add_le_add (bounded ty ilt) (bounded tz ilt))
  · intro long
    have lk : k ≤ l + D := by omega
    have sub := ty.restrict (span_sub h.pos lk ((Nat.sub_le r D).trans hi))
    specialize mid _ _ (by omega) long _ (h.as_g sub)
    refine le_trans (le_of_eq ?_) (mid ?_)
    · refine Finset.sum_congr rfl fun i ilt => ?_
      have le := (Finset.mem_Ico.mp ilt).1
      rw [pad, ite_eq_left (lk.trans le), pad, ite_eq_left (show k' ≤ i by omega), h.fee_eq]
    · rintro i ⟨left, right⟩
      exact near i (by omega) (by omega)

/-! ## Phase alignment -/

lemma deriv_pos {f : ℝ → ℝ} {d} (hf : HasDerivAt f d 0) (hd : 0 < d) (hz : f 0 = 0) :
    ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht pos
  rw [zero_add, hz, sub_zero, smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_pos.mpr pos).le

namespace Ready

variable (h : Ready ge g g₀ G m o T χ v depth) (w : Window ge g g₀ T)
include h

lemma post (side : Side) (hu : rad e.2 = 1) (pos : e.1 = (side.phase m).1)
    (ne : e ≠ side.phase m) :
    ∃ t ∈ Icc 0 T, Lives g₀ 0 e t ∧ (ray g₀ 0 e t).1 ≠ 0 ∧
      0 < m.r.gap (tx t (ray g₀ 0 e t).1) := by
  have zero := h.reg_zero.gap_pt rfl (h.pole_unit side)
  have life : Lives g₀ 0 e 0 := lives_refl
    ⟨h.tame.regular_limit _, rad_pos_iff.mp (by rw [hu]; exact one_pos)⟩
  have hd := (h.reg_zero.cd_gap_zero rfl zero).differentiableAt (by decide)
  obtain ⟨d, hp, der⟩ := (h.lift_null side).transverse hd life pos hu ne
  have eq : (ray g₀ 0 e 0).1 = sp (m.r.pt (0, side.pt m)) := by rw [ray_self]; exact pos
  have gt := deriv_pos der hp (by
    rw [eq, show tx 0 _ = _ from tx_sp (m.r.pt (0, side.pt m))]
    exact zero)
  have xne : (ray g₀ 0 e 0).1 ≠ 0 := by rw [eq]; exact h.reg_zero.sp_ne rfl zero
  have nz := life.deriv.continuousAt.fst.eventually_ne xne
  have ev : ∀ᶠ t in 𝓝 0, Lives g₀ 0 e t :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      life.eventually
  apply Eventually.exists (f := 𝓝[>] 0)
  filter_upwards [gt, (ev.and nz).filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT h.tame.pos]
    with t hp hl ht using ⟨⟨ht.1.le, ht.2⟩, hl.1, hl.2, hp⟩

include w

lemma align (side : Side) {ε} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in atTop, ∀ e : Phase, rad e.2 = 1 → dist e.1 (side.phase m).1 < δ →
      Through ge (pre G) (seam T i) e (seam T i + T) →
        dist e (side.phase m) < ε := by
  let P (z : ℕ × Phase) :=
    Through ge (pre G) (seam T z.1) z.2 (seam T z.1 + T) → dist z.2 (side.phase m) < ε
  apply uniform_in_dir (P := P)
  intro p hp
  by_cases eq : ((side.phase m).1, p) = side.phase m
  · rw [eq]
    filter_upwards [Metric.tendsto_nhds.mp tendsto_snd ε hε] with z hz using (fun _ => hz)
  obtain ⟨t, ht, life, nz, pos⟩ := h.post side (e := (_, p)) hp rfl eq
  filter_upwards [(h.tends_gap tendsto_fst nz (w.base life) t).eventually (lt_mem_nhds pos)]
    with z hz
  intro thr
  have sub : seam T z.1 + t ∈ uIcc (seam T z.1) (seam T z.1 + T) :=
    Icc_subset_uIcc ⟨le_add_of_nonneg_right ht.1, by gcongr; exact ht.2⟩
  exact False.elim ((thr.mem _ sub).2.not_gt hz)

lemma trimmed [Lor.PathCalc] (k : ℕ) (C : ℝ) (side : Side) {ε} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ {n a e}, Transit ge G T C k n a e →
      ∀ {l r}, Run side (depth a) l r → r ≤ n →
        ∀ i, l + D ≤ i → i + D ≤ r →
        dist (pRay ge (seam T n) e (seam T i)) (side.phase m) < ε := by
  have pos := h.tame.pos
  obtain ⟨δ, hδ, near⟩ := h.align w side hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp near
  obtain ⟨A, hA⟩ := shadow_track h.shadow pos (half_pos hδ) C
  obtain ⟨B, hB⟩ := h.cyl_near side (half_pos hδ)
  refine ⟨k + A + B + N + 1, ?_⟩
  intro n a e tr l r hr hi i lo up
  have track := tr.track pos (by omega)
  have mem : seam T i ∈ span T k n := seam_mem pos (by omega) (by omega)
  refine hN i (by omega) _ (track.unit _ mem) ?_ (track.through ordConnected_Icc mem ?_)
  · rw [← add_halves δ]
    refine (dist_triangle ..).trans_lt (add_lt_add_of_le_of_lt
      (hA (i := i) tr (by omega) (by omega)) ?_)
    exact hB a tr.angle_unit l r hr i (by omega) (by omega)
  · cases i with
    | zero => omega
    | succ j =>
      rw [HJ.seam_succ]
      exact seam_mem pos (by omega) (by omega)

omit w in
public lemma graph (ha : rad a = 1) : Track ge {p | G.gap p = 0} (gen G a) (Iic 0) :=
  gen_graph h.tame.regular h.basic h.null h.pos ha

omit w in
public lemma on_pre (ha : rad a = 1) : Track ge (pre G) (gen G a) (Iic 0) :=
  { h.graph ha with
    mem := by
      intro s hs
      rw [gen_base]
      have ht : s < o := lt_of_le_of_lt hs h.pos
      exact ⟨⟨hs, (h.basic.cyl_mem ht ha).2⟩, (h.basic.gap_cyl ht ha).le⟩ }

lemma tendsto_phase (side : Side) (ha : rad a = 1)
    (hx : Tendsto (fun i => G.flow (seam T i, a)) atTop (𝓝 (side.pt m))) :
    Tendsto (fun i => gen G a (seam T i)) atTop (𝓝 (side.phase m)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := h.align w side hε
  have lt := (h.tends_pos side).comp (tendsto_id.prodMk hx)
  filter_upwards [near, Metric.tendsto_nhds.mp lt δ hδ, eventually_gt_atTop 0] with i hi hp hgt
  have track := h.on_pre ha
  have mem (j) := HJ.seam_nonpos h.tame.pos.le j
  refine hi _ (track.unit _ (mem i)) hp (track.through ordConnected_Iic (mem i) ?_)
  cases i with
  | zero => omega
  | succ j => rw [HJ.seam_succ]; exact mem j

/-! ## Global accounting -/

lemma sink :
    Match g (pre G) T (Side.sink.phase m) (fee ge T (gen G G.star)) ∧
      Tendsto (fee ge T (gen G G.star)) atTop (𝓝 (χ * T)) := by
  rw [h.tame.fee_eq, ← h.station.rate]
  exact match_sink h.tame.pos (w.map h.station.lives) h.station.contraction
    (w.price h.station.lives) (h.tame.as_g (h.on_pre h.basic.rad_star))
    (h.tendsto_phase w .sink h.basic.rad_star h.stats.tendsto_star)

lemma source {target} (pin : SharpPin g G T (lift m.r 0 m.src) target)
    (ha : rad a = 1) (ne : a ≠ G.star) :
    ((fun n => fee ge T (gen G a) n - target n) =O[atTop] rr) ∧
      Match g (pre G) T (Side.src.phase m) (fee ge T (gen G a)) := by
  rw [h.tame.fee_eq]
  exact pin (gen G a) (h.tame.as_g (h.graph ha))
    (h.tendsto_phase w .src ha (h.stats.ordinary ha ne))

variable [Lor.PathCalc] [Flight.ShortAPI]

lemma compare (side : Side) (k : ℕ) (C : ℝ)
    (track : Track ge (pre G) Z (Iic 0))
    (matched : Match g (pre G) T (side.phase m) (fee ge T Z)) :
    ∃ K : ℝ, ∀ {n a e}, k ≤ n → Transit ge G T C k n a e →
      ∀ l r, Run side (depth a) l r → r ≤ n →
      ∑ i ∈ Finset.Ico l r,
          |pad k (fee ge T (pRay ge (seam T n) e)) i - fee ge T Z i| ≤ K * sigNoise n := by
  have sub : pre G ⊆ chamber (Iic 0) := fun _ hz => hz.1
  obtain ⟨ε, hε, est⟩ := h.tame.compare sub
    (k' := 0) (by rw [HJ.seam_zero]; exact track) matched k
  obtain ⟨A, near⟩ := h.trimmed w k C side hε
  obtain ⟨K, est⟩ := est A
  rw [pad_zero] at est
  exact ⟨K, fun lo tr _ _ run hi =>
    est (tr.track h.tame.pos lo) hi (near tr run hi)⟩

lemma costs {ref : Side → ℝ → Phase}
    (track : ∀ d, Track ge (pre G) (ref d) (Iic 0))
    (matched : ∀ d : Side, Match g (pre G) T (d.phase m) (fee ge T (ref d))) :
    Costs ge G T (cumul (fee ge T (ref .src))) (cumul (fee ge T (ref .sink))) depth := by
  intro k C
  choose K hK using fun d => h.compare w d k C (track d) (matched d)
  refine ⟨K .sink + K .src, ?_⟩
  intro n lo a e tr
  have est := profile_estimate n (depth a) _ (fun d => fee ge T (ref d)) K
    (fun d => hK d lo tr)
  rw [cumul_pad, (tr.track h.tame.pos lo).sum_fee h.tame.pos lo, pRay_self] at est
  unfold cost at est
  rwa [mult_normed] at est

end Ready

/-! ### Fixed-window input -/

lemma Tame.ray_lim (h : Tame ge g g₀ T) (hl : Lives g₀ 0 e t) :
    TendsCAt 1 atTop (fun i x => ray g (seam T i) x (seam T i + t))
      (fun x => ray g₀ 0 x t) e := by
  have hr := (hl.tends le_rfl (by simp) (fun _ _ => h.tends _)
    (fun _ _ => Eventually.of_forall fun _ => (regular_shift _).mpr (h.regular_g _))).1
  have hp : TendsCAt 1 (atTop (α := ℕ)) (fun _ x => ((0 : ℝ),x,t)) (fun x => (0,x,t)) e :=
    tendsCAt_fixed.prodMk (tendsCAt_id.prodMk tendsCAt_fixed)
  simpa only [inputs, ray_shift, zero_add, add_comm t] using hp.andThen hr

lemma Tame.block_lim (h : Tame ge g g₀ T) (hl : Lives g₀ 0 e T) :
    TendsCAt 1 atTop (fun i x => ray g (seam T (i+1)) x (seam T i))
      (fun x => ray g₀ 0 x T) e := by
  simpa only [HJ.seam_succ] using (h.ray_lim hl).reindex (tendsto_add_atTop_nat 1)

lemma Tame.window (h : Tame ge g g₀ T) : Window ge g g₀ T where
  base hl := by
    unfold ray; rw [h.rays_eq]
    exact (h.ray_lim hl).fst.tendsto
  map hl := (h.block_lim hl).post (cd_normed hl.finish.2)
  price hl := by
    have hm := (tendsCAt_id.snd.post (contDiffAt_rad hl.start.2)).div
      ((h.block_lim hl).snd.post (contDiffAt_rad hl.finish.2)) (rad_pos_iff.mpr hl.finish.2).ne'
    exact (hm.post (Real.contDiffAt_log.mpr hl.mult_pos.ne')).neg

/-- Fixed lifted sink in the limiting station. -/
public lemma Ready.sink_fixed (h : Ready ge g g₀ G m o T χ v depth) :
    pRay g₀ 0 (lift m.r 0 m.sink) T = lift m.r 0 m.sink := by
  have w := h.tame.window
  have t := h.tendsto_phase w .sink h.basic.rad_star h.stats.tendsto_star
  have ht := (w.map h.station.lives).tendsto.comp
    (tendsto_id.prodMk (t.comp (tendsto_add_atTop_nat 1)))
  apply tendsto_nhds_unique (ht.congr ?_) t
  exact fun i => (h.tame.as_g (h.on_pre h.basic.rad_star)).follows
    _ (HJ.seam_nonpos h.tame.pos.le (i+1)) _ (HJ.seam_nonpos h.tame.pos.le i)

/-- In particular the derivative has the specified contact contraction
at that fixed point. -/
public lemma Ready.sink_contact (h : Ready ge g g₀ G m o T χ v depth)
    (V : Phase) :
    let e := lift m.r 0 m.sink
    taut e (phaseD (pRay g₀) 0 e T V) = Real.exp (-(χ * T)) * taut e V := by
  have hh := h.station.lives.taut_pRay_unit (rad_angle _) V
  rw [h.sink_fixed] at hh
  dsimp only
  rw [hh, ← h.station.rate, cost, neg_neg, Real.exp_log h.station.lives.mult_pos]

/-! ## Gain theorem -/

/-- Relates the `total` convention with measuring the actual gain at
any nearby pair of times (initial time near seam n, final time near 0). -/
public lemma Ready.total_change [Flight.ShortAPI] (h : Ready ge g g₀ G m o T χ v depth) (D : ℝ) :
    ∃ B : ℝ, ∀ a, rad a = 1 → ∀ n, ∀ y ≤ 0, ∀ z ≤ 0, |seam T n - y| ≤ D → |z| ≤ D →
      |total ge G T a n - cost ge y (gen G a y) z| ≤ B := by
  obtain ⟨C,hC⟩ := Flight.ShortAPI.short (show Calm ge T from ⟨_,_,h.tame⟩) D
  refine ⟨C+C, fun a ha n y hy z hz h₁ h₂ => ?_⟩
  have tr := h.on_pre ha
  let f x t := cost ge x (gen G a x) t
  have short {x t} (hx : x ≤ 0) (ht : t ≤ 0) (hd : |x-t| ≤ D) : |f x t| ≤ C := by
    simp only [f, cost, abs_neg]
    exact hC _ _ _ hd ((tr.through ordConnected_Iic hx ht).mono fun _ hm => hm.1)
  have add {x t} (hx : x ≤ 0) (ht : t ≤ 0) : f x 0 = f x t + f t 0 := by
    have := cost_add (tr.lives _ hx _ ht) (tr.lives _ hx 0 self_mem_Iic)
    rw [tr.follows _ hx _ ht] at this
    exact this.symm
  change |f (seam T n) 0 - f y z| ≤ _
  have hn := HJ.seam_nonpos h.tame.pos.le n
  rw [add hn hy, add hy hz, add_sub_assoc, add_sub_cancel_left]
  exact (abs_add_le ..).trans (add_le_add (short hn hy h₁) (short hz le_rfl (by simpa using h₂)))

lemma Ready.total_eq (h : Ready ge g g₀ G m o T χ v depth) (ha : rad a = 1) :
    total ge G T a = cumul (fee ge T (gen G a)) := by
  funext n
  have sum := ((h.graph ha).restrict (span_nonpos h.tame.pos)).sum_fee h.tame.pos (Nat.zero_le n)
  rw [HJ.seam_zero, ← Finset.range_eq_Ico] at sum
  exact sum.symm

/-- Reference sequences can be the actual gains on any fixed ordinary
generator (source) and on the exceptional generator (sink). -/
public lemma Ready.actual [Lor.PathCalc] [Flight.ShortAPI]
    (h : Ready ge g g₀ G m o T χ v depth)
    {target} (pin : SharpPin g G T (lift m.r 0 m.src) target)
    (ha : rad a = 1) (ne : a ≠ G.star) :
    let U := total ge G T a
    let W := total ge G T G.star
    Costs ge G T U W depth ∧
      ((fun n => U (n+1) - U n - target n) =O[atTop] rr) ∧
      Tendsto (fun n => W (n+1) - W n) atTop (𝓝 (χ * T)) := by
  have w := h.tame.window
  have hu := h.basic.rad_star
  obtain ⟨approx, src⟩ := h.source w pin ha ne
  obtain ⟨sink, rate⟩ := h.sink w
  simp only [h.total_eq ha, h.total_eq hu, cumul_diff]
  let ref : Side → ℝ → Phase
    | .src => gen G a
    | .sink => gen G G.star
  refine ⟨h.costs w (ref := ref) ?_ ?_, approx, rate⟩
  · rintro (_|_)
    · exact h.on_pre ha
    · exact h.on_pre hu
  · rintro (_|_)
    · exact src
    · exact sink

public theorem makeActual [Lor.PathCalc] [Flight.ShortAPI] : ActualAPI where
  solve h _ pin _ ha ne := h.actual pin ha ne

public theorem makeAPI [Lor.PathCalc] [Flight.ShortAPI] : API where
  unique := LiftNull.unique
  solve ready pin := by
    have hu := ready.basic.rad_star
    exact ⟨_,_, ready.actual pin ((rad_neg _).trans hu)
      (mt neg_eq_self.mp (rad_pos_iff.mp (by rw [hu]; exact zero_lt_one)))⟩

end Accounting

/-! ## Supplying the station hypothesis -/

section

open Geometry

variable {g : Met} {h : Sheet}

lemma sheet_lift (hv : h.Valid g) {r : RadGraph}
    (agree : ∀ t x, rad x = 1 → r.r (t, x) = h.r t x)
    (facing : ∀ x, rad x = 1 → 0 < h.facing 0 x) {x} (hx : rad x = 1) :
    lift r 0 x = h.phase 0 x ∧ LiftNull r g x := by
  have gap : r.gap = h.gap := by
    funext p
    unfold RadGraph.gap RadGraph.base
    rw [agree _ _ (rad_angle _)]
    rfl
  have pt : r.pt (0, x) = h.pt 0 x := by
    rw [h.pt_eq 0 hx, RadGraph.pt, agree _ _ hx]
    rfl
  have co : h.cov g 0 x = h.facing 0 x • grad h.gap (h.pt 0 x) := by
    funext i
    rw [← dotProduct_single_one (v := h.cov g 0 x), hv.conormal]
    rfl
  have phase : lift r 0 x = h.phase 0 x := by
    simp only [lift, gap, pt, Sheet.sp_pt]
    refine Prod.ext rfl ?_
    change angle _ = h.p 0 x
    rw [← angle_smul (facing x hx), ← sp_smul, ← co, Sheet.cov, Bichar.cov, sp_wav,
      Sheet.phase_snd, angle_eq (hv.unit 0 x)]
  refine ⟨phase, _, facing x hx, fun v => ?_⟩
  rw [phase, pt, gap]
  exact hv.conormal 0 x v

lemma period_rate (hv : h.Valid g) {P χ} (hp : h.Periodic g P) {q}
    (orb : h.Orbit g q) (per : Function.Periodic q P)
    (rate : χ = -Real.log (h.m g 0 (q 0) P) / P) (n : ℕ) :
    cost g 0 (h.phase 0 (q 0)) (n * P) = χ * (n * P) := by
  let pole := h.phase 0 (q 0)
  have life := hv.lives 0 (q 0)
  have fixed : pRay g 0 (h.phase 0 (q 0)) P = h.phase 0 (q 0) := by
    have eq : h.phase (0 + P) (q 0) = h.phase 0 (q 0) :=
      congrArg (fun r : Sheet => r.phase 0 (q 0)) hp.sheet
    rw [hv.invariant, orb.step, ← zero_add P, per, eq]
  have one : cost g 0 (h.phase 0 (q 0)) P = χ * P := by
    rw [rate, div_mul_cancel₀ _ hp.pos.ne']
    rfl
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, mul_zero, cost, mult_self _ _ (life 0).start.2,
      Real.log_one, neg_zero]
  | succ n ih =>
    have step : cost g P pole (n * P + P) = cost g 0 pole (n * P) := by
      have eq := mult_shift P g 0 pole (n * P)
      rw [zero_add, hp.metric] at eq
      unfold cost
      rw [eq]
    rw [Nat.cast_succ, add_mul, one_mul, ← cost_add (life P) (life _), fixed, one, step, ih,
      mul_add]
    exact add_comm ..

open BaseStation (P e)

lemma choose_stride [BaseStation] [ECore] [SceneData] (q : ℝ → V 3)
    (valid : h.Valid e) (periodic : h.Periodic e P)
    (agree : ∀ t x, rad x = 1 → ECore.Γ.r (t, x) = h.r t x)
    (facing : ∀ x, rad x = 1 → 0 < h.facing 0 x)
    (orbit : h.Orbit e q)
    (period : Function.Periodic q P) (sink : SceneData.sink = q 0)
    (src : rad SceneData.src = 1)
    (rate : SceneData.χ = -Real.log (h.m e 0 (q 0) P) / P)
    (contract : ∀ᶠ t in atTop, ‖phaseD (pRay e) 0 (h.phase 0 (q 0)) t‖ < 1) :
    GoodBase := by
  have tt : Tendsto (fun n : ℕ => n * P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const periodic.pos
  constructor
  filter_upwards [tt.eventually contract] with n hn _ he
  subst n
  refine ⟨fun r => ?_⟩
  have hs : (SceneData.s.model r).sink = q 0 := sink
  have phase : lift (SceneData.s.model r).r 0 (SceneData.s.model r).sink = h.phase 0 (q 0) := by
    rw [hs]
    exact (sheet_lift valid agree facing (orbit.rad 0)).1
  constructor
  · intro x hx
    change 0 < ECore.Γ.r _
    rw [agree 0 x hx]
    exact valid.pos 0 x
  · exact (sheet_lift valid agree facing src).2
  · rw [hs]
    exact (sheet_lift valid agree facing (orbit.rad 0)).2
  · rw [phase]
    exact valid.lives 0 (q 0) Stride.T
  · rw [phase]
    exact period_rate valid periodic orbit period rate Stride.reps
  · rw [phase]
    exact hn

public theorem makeStrideAPI [Sheet.RayAPI] [Sheet.QuotientAPI] : StrideAPI where
  good_base h q hv hp ha hf ho hper hs hsrc hr dm dma db := by
    refine choose_stride q hv hp ha hf ho hper hs hsrc hr ?_
    have d := Sheet.decayAt_phase hv hp abs_one ho Sheet.tame_one
    simp only [mul_one] at d
    obtain ⟨T,ht⟩ := d dm dma db (1/2) (by norm_num)
    filter_upwards [eventually_ge_atTop T] with t hx
    exact (ht 0 t (by simpa using hx)).trans_lt (by norm_num)

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.EGain.makeAPI SmoothBranching.Obs.EGain.makeStrideAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.EGain.makeActual

/-!
## Frequency accounting on a one-pole chamber

An easier variant of the above for the crease comparison (Ia).
Here the only trapped phase in the whole annulus of the limiting
station is the pin. Therefore rays in the actual chamber stay near
the pin on seam sections with just a bounded allowance from endpoints.
This gives a single cumulative cost sequence through the chamber,
using `BlockPin` near the pin.
-/

open _root_.Set _root_.Filter Topology Bichar Pin Graph World
open Graph.HJ (seam)
open scoped Matrix.Norms.Elementwise

@[expose] public def Prompt (ge : Met) (T : ℝ) (z : Phase) : Prop :=
  ∀ (k : ℕ) {ε : ℝ}, 0 < ε → ∃ D ≥ 0, ∀ᶠ n in atTop,
    ∀ a, a ≤ seam T n - D →
    ∀ e, Through ge eCoords a e (seam T k) →
      dist (ray ge a e (seam T n)).1 z.1 < ε

public structure BlockCost (ge : Met) (T : ℝ) (z : Phase) (U : ℕ → ℝ) : Prop where
  delay : Prompt ge T z
  cost (k : ℕ) : ∃ K : ℝ, ∀ᶠ n in atTop,
    ∀ e, Through ge (safe ge) (seam T n) e (seam T k) →
      |cost ge (seam T n) e (seam T k) - U n| ≤ K * sigNoise n

variable {ge g g₀ : Met} {T : ℝ}

/-! ### Compactness -/

lemma close_safe : closure (safe ge) ⊆ eCoords :=
  closure_minimal (fun _ h => h.1)
    ((isClosed_Iic.preimage (continuous_apply 0)).inter
      (isCompact_annulus.isClosed.preimage continuous_sp))

lemma e_slot : eCoords ⊆ cage annulus := fun _ h => h.2

def pocket : Set Phase := annulus ×ˢ {v | rad v = 1}

lemma Track.pocket {S Z I} (tr : Track ge S Z I) (sub : S ⊆ eCoords)
    {s} (hs : s ∈ I) : Z s ∈ pocket :=
  ⟨by simpa using (sub (tr.mem _ hs)).2, tr.unit _ hs⟩

/-- If every phase with infinite stay in the annulus (or a closed
subset) lies in an open set, the same holds given stay up to a long
enough finite cutoff, even on perturbing. -/
lemma capture {ι : Type*} {l : Filter ι} {f : ι → Met}
    (lim : Lite l f g₀ univ) {S : Set (V 4)} (sub : S ⊆ cage annulus) (cl : IsClosed S)
    {s : ℝ} {I : Set ℝ} {J : ι → Set ℝ}
    (exhaust : ∀ t ∈ I, ∀ᶠ i in l, t ∈ J i)
    {O : Set Phase} (op : IsOpen O)
    (win : ∀ e ∈ pocket, (∀ t ∈ I, Through g₀ S s e t) → e ∈ O) :
    ∀ᶠ i in l, ∀ e ∈ pocket, (∀ t ∈ J i, Through (f i) S s e t) → e ∈ O := by
  have c : IsCompact pocket := isCompact_annulus.prod (isCompact_rad_eq 1)
  apply c.eventually_all
  intro e he
  by_cases mem : e ∈ O
  · filter_upwards [tendsto_snd.eventually (op.eventually_mem mem)] with _ hm using fun _ => hm
  contrapose! mem
  refine win e he fun t ht => ?_
  have cc : IsCompact (chamber (uIcc s t)) :=
    (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr
      (isCompact_uIcc.prod isCompact_annulus)
  have nz : e.2 ≠ 0 := rad_pos_iff.mp ((show rad e.2 = 1 from he.2).trans_gt one_pos)
  refine ((lim.reindex tendsto_fst).through_compact
    (cc.inter_right cl) (subset_univ _) tendsto_const_nhds tendsto_snd tendsto_const_nhds nz ?_
    ).mono inter_subset_right
  refine (mem.and_eventually (tendsto_fst.eventually (exhaust t ht))).mono ?_
  rintro ⟨i, x⟩ ⟨⟨all, -⟩, hi⟩
  have tr := all t hi
  exact ⟨tr.lives, fun u hu => ⟨⟨hu, sub (tr.mem u hu)⟩, tr.mem u hu⟩⟩

variable {z : Phase}

lemma Tame.lite (h : Tame ge g g₀ T) :
    Lite atTop (fun i => Bichar.shift (seam T i) g) g₀ univ := by
  have tends : TendsCOn 2 atTop (fun i => Bichar.shift (seam T i) g) g₀ univ :=
    fun _ _ => h.tends _
  have base := baseLimit_of_sliced isOpen_univ tends
    (fun _ _ => (h.regular_limit _).sliced)
    (fun _ _ => Eventually.of_forall fun _ =>
      ((regular_shift _).mpr (h.regular_g _)).sliced)
  exact (plus_of_tends base tends).toWeak.toLite

/-- Phase control for tracks through long intervals in actual E. -/
def Focus (ge : Met) (T : ℝ) (z : Phase) : Prop :=
  ∀ (k : ℕ) {ε}, 0 < ε → ∃ D ≥ k, ∀ i ≥ D, ∀ Z,
    Track ge eCoords Z (span T k (i+D)) → dist (Z (seam T i)) z < ε

lemma seam_add (i j) : seam T (i + j) = seam T i + seam T j := by
  unfold seam
  rw [Nat.cast_add]
  ring

lemma Tame.focus (h : Tame ge g g₀ T)
    (uniq : ∀ e, Trapped g₀ annulus e → e = z) :
    Focus ge T z := by
  intro k ε hε
  let J (p : ℕ × ℕ) := {t | t + seam T p.1 ∈ span T k (p.1 + p.2)}
  have exhaust : ∀ t ∈ univ, ∀ᶠ p in atTop ×ˢ atTop, t ∈ J p := by
    intro t _
    have ev (u) := (HJ.seam_tendsto h.pos).eventually (eventually_le_atBot u)
    filter_upwards [tendsto_fst.eventually (ev (seam T k - t)), tendsto_snd.eventually (ev t)]
      with p h₁ h₂
    exact ⟨by rw [seam_add, add_comm]; gcongr, le_sub_iff_add_le'.mp h₁⟩
  have cl : IsClosed (cage annulus) := isCompact_annulus.isClosed.preimage continuous_sp
  have win : ∀ e ∈ pocket, (∀ t ∈ univ, Through g₀ (cage annulus) 0 e t) →
      e ∈ Metric.ball z ε := by
    intro e he stayed
    rw [uniq e ⟨he.2, fun _ => stayed _ trivial⟩]
    exact Metric.mem_ball_self hε
  have ev := capture (h.lite.reindex tendsto_fst) Subset.rfl cl exhaust Metric.isOpen_ball win
  rw [prod_atTop_atTop_eq] at ev
  obtain ⟨⟨N,M⟩, est⟩ := eventually_atTop.mp ev
  let D := k + M + N
  refine ⟨D, by omega, ?_⟩
  intro i hi Z tr
  have mem := seam_mem h.pos (show k ≤ i by omega) (Nat.le_add_right i D)
  refine est (i, D) ⟨?_, ?_⟩ _ (tr.pocket Subset.rfl mem) fun t ht => ?_
  · exact show N ≤ i by omega
  · exact show M ≤ D by omega
  · have cage_shift (y) : y ∈ cage annulus ↔ y + tx (seam T i) 0 ∈ cage annulus := by
      simp [cage, sp_add]
    refine (through_shift _ cage_shift).mpr ?_
    rw [zero_add]
    exact ((h.as_g tr).through ordConnected_Icc mem ht).mono e_slot

/-! ### Past ray or void -/

lemma Tame.void (h : Tame ge g g₀ T) {k : ℕ}
    (no : ¬∃ Z, Track ge (closure (safe ge)) Z (Iic (seam T k))) :
    ∀ᶠ n in atTop, ∀ e, ¬Through ge (safe ge) (seam T n) e (seam T k) := by
  have win : ∀ e ∈ pocket,
      (∀ t ∈ Iic (seam T k), Through ge (closure (safe ge)) (seam T k) e t) →
      e ∈ (∅ : Set Phase) := by
    intro e _ stay
    apply no
    refine ⟨pRay ge (seam T k) e, ?_, ?_, ?_, ?_⟩
    · exact fun _ ht => (stay _ ht).lives.rad_pRay
    · exact fun _ ht => (stay _ ht).finish
    · exact fun _ hs _ ht => (stay _ hs).lives.p_iff.mpr (stay _ ht).lives
    · exact fun _ hs _ ht => (stay _ hs).lives.p_comp (stay _ ht).lives
  have exhaust : ∀ t ∈ Iic (seam T k), ∀ᶠ n in atTop, t ∈ span T k n := by
    intro t ht
    filter_upwards [(HJ.seam_tendsto h.pos).eventually (eventually_le_atBot t)]
      with _ h using ⟨h, ht⟩
  have avoid := capture (lite_self isOpen_univ (fun _ _ => h.regular _))
    (close_safe.trans e_slot) isClosed_closure exhaust isOpen_empty win
  filter_upwards [avoid] with n avoid
  intro e through
  have tr := through_track (through.mono subset_closure)
  exact avoid _ (tr.pocket close_safe right_mem_uIcc)
    fun _ ht => tr.through ordConnected_uIcc right_mem_uIcc (Icc_subset_uIcc ht)

lemma Track.paint [Lor.PathCalc] {Z s}
    (tr : Track ge (closure (safe ge)) Z (Iic s)) :
    Track ge (closure (safe ge) \ safe ge) Z (Iic s) :=
  { tr with
    mem := by
      intro t ht
      refine ⟨tr.mem _ ht, ?_⟩
      rintro ⟨_, B, past⟩
      obtain ⟨u, hlo⟩ := exists_lt (min B t)
      obtain ⟨hu, lt⟩ := lt_min_iff.mp hlo
      have us : u ∈ Iic s := lt.le.trans ht
      have c := causal ((tr.through ordConnected_Iic us ht).mono close_safe) lt.le
      rw [← pRay_fst, tr.follows _ us _ ht] at c
      exact hu.not_ge (past _ c) }

lemma Track.widen {Z I} (tr : Track ge (closure (safe ge)) Z I) :
    Track ge eCoords Z I :=
  { tr with mem := fun _ ht => close_safe (tr.mem _ ht) }

lemma Focus.prompt (focus : Focus ge T z) (hT : 0 < T) :
    Prompt ge T z := by
  intro k ε hε
  obtain ⟨D, _, near⟩ := focus k hε
  refine ⟨-seam T D, neg_nonneg.mpr (HJ.seam_nonpos hT.le _), ?_⟩
  filter_upwards [eventually_ge_atTop D] with n hn
  intro a ha e through
  rw [sub_neg_eq_add, ← seam_add] at ha
  have sub : span T k (n + D) ⊆ uIcc a (seam T k) :=
    (Icc_subset_Icc_left ha).trans Icc_subset_uIcc
  have close := near n hn _ ((through_track through).restrict sub)
  rw [Prod.dist_eq] at close
  exact (max_lt_iff.mp close).1

/-! ### Single cost -/

public theorem Tame.one_pole [Lor.PathCalc] [Flight.ShortAPI]
    (h : Tame ge g g₀ T)
    (uniq : ∀ e, Trapped g₀ annulus e → e = z)
    {target} (pin : BlockPin ge g T z target) :
    ∃ U, BlockCost ge T z U ∧ U 0 = 0 ∧
      ((fun i => U (i+1) - U i - target i) =O[atTop] rr) := by
  have focus := h.focus uniq
  have prompt := focus.prompt h.pos
  by_cases ex : ∃ k Z, Track ge (closure (safe ge)) Z (Iic (seam T k))
  case neg =>
    refine ⟨cumul target, ⟨prompt, ?_⟩, by simp [cumul], ?_⟩
    · intro k
      refine ⟨0, ?_⟩
      filter_upwards [h.void (k := k) (fun ray => ex ⟨k,ray⟩)] with n avoid
        using fun e through => (avoid e through).elim
    · simp only [cumul_diff, sub_self]; exact Asymptotics.isBigO_zero _ _
  obtain ⟨j, Z, tr⟩ := ex
  have lim : Tendsto (fun i => Z (seam T i)) atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨D, _, near⟩ := focus j hε
    filter_upwards [eventually_ge_atTop D] with i hi
      using near i hi _ (tr.widen.restrict Icc_subset_Iic_self)
  obtain ⟨approx, mid⟩ := pin Z _ (h.as_g tr.paint) lim
  refine ⟨cumul (pad j (fee ge T Z)), ⟨prompt, ?_⟩, by simp [cumul], ?_⟩
  · have matched : Match g (closure (safe ge)) T z (fee ge T Z) := by
      rw [h.fee_eq]; exact mid
    intro k
    obtain ⟨ε, hε, est⟩ := h.compare close_safe tr matched k
    obtain ⟨D, _, near⟩ := focus k hε
    obtain ⟨K, est⟩ := est D
    refine ⟨K, ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    intro e through
    have ty : Track ge (closure (safe ge)) _ (span T k n) :=
      (through_track (through.mono subset_closure)).restrict Icc_subset_uIcc
    have eq := (cumul_pad k n _).trans (ty.sum_fee h.pos hn)
    rw [pRay_self, cost, mult_normed] at eq
    rw [cost, ← eq, cumul, cumul, ← Finset.sum_sub_distrib, Finset.range_eq_Ico]
    refine (Finset.abs_sum_le_sum_abs ..).trans (est ty le_rfl ?_)
    intro i lo hi
    rw [zero_add] at lo
    exact near i lo _ (ty.widen.restrict
      (Icc_subset_Icc_left (HJ.seam_antitone h.pos.le hi)))
  · refine approx.congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop j] with i hi
    rw [cumul_diff, pad, ite_eq_left hi, h.fee_eq]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain
