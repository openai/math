module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.HorizonHamilton
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The profile at the horizon

Definition from metric, uniform estimates, exact Kerr properties
and quantitative geometry of solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon

set_option autoImplicit false
noncomputable section
public section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open HJ _root_.Filter _root_.Set Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Horizon equation profile

At `(t,n)`, with phase variable `(r,p)` (displacement of radial
coordinate from 1/2 and putative height derivative), take the negative
gap differential. Return a scalar built from its minimal speed, and
the angular velocity there. The scalar normalization means exactly
that our HJ equation says minimal speed zero.

Defined first on unit `n`. To get a noncharacteristic ambient-space
problem without boundaries, blend values at normalized direction
and one pole. We prove here elementary identities and jet bounds
for this blending alone.
-/

@[expose] section

abbrev Field4 := V 4 → Mat 4 4

/-- Radial range in the working tube. -/
def ringX := Icc (0.499999 : ℝ) 0.5000005

def mid : ℝ := 1/2

/-- Spare displacement radius ensuring all strict range requirements. -/
def σ : ℝ := 0.00000001

lemma σ_pos : 0 < σ := by norm_num [σ]
lemma σ_le : σ ≤ 1 := by norm_num [σ]

lemma ring_subset_cyl : ringX ⊆ Ioo 0 0.500001 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

lemma ring_lt {r} (hr : r ∈ ringX) : r < 2 :=
  (ring_subset_cyl hr).2.trans (by norm_num)

lemma range_small {r} (hr : |r| ≤ σ) : mid + r ∈ Ioo 0.4999999 0.5000001 := by
  rw [σ, abs_le] at hr
  unfold mid
  constructor <;> linarith

lemma ring_small {r} (hr : |r| ≤ σ) : mid + r ∈ ringX :=
  ⟨le_trans (by norm_num) (range_small hr).1.le, (range_small hr).2.le.trans (by norm_num)⟩

/-- Phase range including boundary. -/
def box : Set Phase := {q | mid + q.1 ∈ ringX ∧ ‖q.2‖ ≤ 1}

lemma box_small {q} (hq : ‖q‖ ≤ σ) : q ∈ box :=
  ⟨ring_small ((norm_fst_le q).trans hq), (norm_snd_le q).trans (hq.trans σ_le)⟩

private lemma box_eq : box =
    (Icc (0.499999 - mid) (0.5000005 - mid)) ×ˢ Metric.closedBall 0 1 := by
  ext q
  simp only [box, mem_ofPred_eq, ringX, mem_Icc, mem_prod, sub_le_iff_le_add',
    le_sub_iff_add_le', mem_closedBall_zero_iff]

lemma compact_box : IsCompact box :=
  box_eq.symm ▸ isCompact_Icc.prod (isCompact_closedBall ..)

lemma convex_box : Convex ℝ box :=
  box_eq.symm ▸ (convex_Icc ..).prod (convex_closedBall ..)

/-- Negative gap differential represented as a CLM. -/
def raw (z : V 4) (p : Mom) : V 4 →L[ℝ] ℝ :=
  fderiv ℝ x z - p.comp ((ContinuousLinearMap.proj 0).prod (fderiv ℝ ang z))

def cov (z : V 4) (p : Mom) : V 4 := fun i => raw z p (Pi.single i 1)

lemma cov_dot (z : V 4) (p : Mom) (v : V 4) :
    cov z p ⬝ᵥ v = fderiv ℝ x z v - p (v 0, fderiv ℝ ang z v) := by
  change _ = raw z p v
  rw [dotProduct_comm]
  have e : v = ∑ i, v i • (Pi.single i 1 : V 4) := by
    ext
    simp [Pi.single_apply]
  conv_rhs => rw [e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul (raw z p) (v i) _).symm

lemma cov_zero (z : V 4) : cov z 0 = covX z := by
  funext i
  exact sub_zero _

lemma cov_height {z} {h : Height} (hz : x z < 2)
    (hd : DifferentiableAt ℝ h (z 0, ang z)) :
    cov z (fderiv ℝ h (z 0, ang z)) = h.cov z := by
  funext i
  rw [Height.cov, pd, Height.gap_d hz hd, neg_sub]
  rfl

def datum (z : V 4) (q : Phase) (g : Mat 4 4) : ℝ × V 3 :=
  let τ := Pi.single 0 1
  let c := cov z q.2
  (minSpeed g τ c + q.2 e - red * q.1,
    fderiv ℝ ang z (minVel g τ c))

def site (s : State) := polar s.1.1 (mid + s.2.1) (dir s.1.2)

def inner (g : Field4) (s : State) := datum (site s) s.2 (g (site s))

def pole : V 3 := Pi.single 0 1

lemma rad_pole : rad pole = 1 := by simp [pole, rad]

def shell : Set (V 3) := rad ⁻¹' Icc (1/2) (3/2)

lemma ne_shell {n} (hn : n ∈ shell) : n ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn.1)

lemma pole_shell : pole ∈ shell := by
  rw [shell, mem_preimage, rad_pole, mem_Icc]
  norm_num

lemma compact_shell : IsCompact shell := by
  apply (isCompact_closedBall 0 (3/2)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad)
  exact fun n hn => mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hn.2)

def cut (n : V 3) := Real.smoothTransition (2 - 8 * (rad n - 1)^2)

lemma cut_one {n} (hn : rad n = 1) : cut n = 1 := by
  rw [cut, hn]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

lemma cut_zero {n} (hn : n ∉ shell) : cut n = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  change ¬ (1/2 ≤ rad n ∧ rad n ≤ 3/2) at hn
  rcases not_and_or.mp hn with h|h
  · nlinarith only [not_le.mp h, sq_nonneg (rad n - 1/2)]
  · nlinarith only [not_le.mp h, sq_nonneg (rad n - 3/2)]

def poleAt (s : State) : State := ((s.1.1, pole), s.2)

/-- Blend with pole away from the unit sphere. -/
def extend (f : State → ℝ × V 3) (s : State) :=
  f (poleAt s) + cut s.1.2 • (f s - f (poleAt s))

def profile (g : Field4) := extend (inner g)

def flux (g : Field4) (s : State) := (profile g s).1

lemma profile_unit (g : Field4) (t : ℝ) {n} (hn : rad n = 1) (q : Phase) :
    profile g ((t,n),q) = datum (polar t (mid + q.1) n) q (g (polar t (mid + q.1) n)) := by
  simp only [profile, extend, cut_one hn, one_smul, add_sub_cancel, inner, site, dir_eq hn]

lemma extend_sub (f f' : State → ℝ × V 3) : extend (f - f') = extend f - extend f' := by
  funext s
  simp only [extend, Pi.sub_apply, smul_sub]
  abel

private lemma cd_cut {n} (hn : n ∈ shell) {k : ℕ} : ContDiffAt ℝ k cut n :=
  Real.smoothTransition.contDiff.contDiffAt.comp n
    (contDiffAt_const.sub (contDiffAt_const.mul
      (((contDiffAt_rad (ne_shell hn)).sub contDiffAt_const).pow 2)))

lemma extend_bound (k : ℕ) :
    ∃ C > 0, ∀ {f : State → ℝ × V 3} {t q B},
      (∀ n ∈ shell, JBound k f ((t,n),q) B) →
      ∀ n, JBound k (extend f) ((t,n),q) (C * B) := by
  obtain ⟨M, hM, hc⟩ := JBound.exists_bound (k := k) compact_shell
    (fun _ hn => cd_cut hn)
  let J := jetFactor k 1
  let D := 2^k * (J*M) * (1+J)
  have hJ : 0 < J := jetFactor_pos ..
  have hD : 0 < D := by unfold D; positivity
  refine ⟨J + D, add_pos hJ hD, ?_⟩
  intro f t q B hf n
  let s : State := ((t,n),q)
  have h0 := JBound.subtract (k := k) (x := s)
  have hp : JBound k (fun u => f (poleAt u)) s (J*B) := by
    refine JBound.comp_center (f := poleAt) (hf pole pole_shell) (poleAt s) ?_
    apply ((h0.fst.fst.prodMk (JBound.zero.mono zero_le_one)).prodMk h0.snd).congr
    exact .of_forall fun _ => Prod.ext (Prod.ext rfl (sub_self _)) rfl
  by_cases hn : n ∈ shell
  · have hc' := JBound.comp_center (f := fun u : State => u.1.2) (x := s)
      (hc _ hn) n h0.fst.snd
    apply (hp.add (hc'.smul ((hf n hn).sub hp))).mono
    change J*B + 2^k * (J*M) * (B + J*B) ≤ _
    unfold D
    exact le_of_eq (by ring)
  · have he : ∀ᶠ u in 𝓝 s, u.1.2 ∉ shell :=
      (continuous_fst.snd.tendsto s).eventually
        (compact_shell.isClosed.isOpen_compl.eventually_mem hn)
    apply (hp.mono (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD.le) (hf pole pole_shell).nonneg)).congr
    exact he.mono fun _ hu => by rw [extend, cut_zero hu, zero_smul, add_zero]

end

/-!
## Profile estimates

Uniform profile jet bounds for metrics close at one time
(including spacetime derivatives). Also Lipschitz comparison of
profiles in the same jets. Proved by composing a fixed smooth
response on compact variables with the local perturbation from
Schwarzschild.
-/

section

lemma speed_cov {z} (hz : x z < 2) {g} (hg : Sliced g) (p : Mom) :
    SpeedData g (Pi.single 0 1) (cov z p) := by
  apply hg.speedMetric.data_of_dot (v := dpolar z 0 1 0)
  · rw [single_dotProduct, dpolar_time, mul_zero]
  · rw [cov_dot, fderiv_x_dpolar hz (dotProduct_zero _), dpolar_time,
      fderiv_ang_dpolar hz (dotProduct_zero _)]
    change 1 - p 0 ≠ 0
    rw [map_zero, sub_zero]
    exact one_ne_zero

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E → V 4} {u : E} {k : ℕ∞ω}

private lemma cda (hz : ContDiffAt ℝ k z u) (hx : x (z u) < 2) :
    ContDiffAt ℝ k (fun y => fderiv ℝ ang (z y)) u :=
  ((contDiffAt_ang hx).fderiv_right le_rfl).comp u hz

lemma cd_cov (hz : ContDiffAt ℝ k z u) (hx : x (z u) < 2)
    {p : E → Mom} (hp : ContDiffAt ℝ k p u) :
    ContDiffAt ℝ k (fun y => cov (z y) (p y)) u :=
  contDiffAt_pi.mpr fun _ =>
    ((((contDiffAt_x hx).fderiv_right le_rfl).comp u hz).clm_apply contDiffAt_const).sub
      (hp.clm_apply (contDiffAt_const.prodMk ((cda hz hx).clm_apply contDiffAt_const)))

private lemma cd_datum (hz : ContDiffAt ℝ k z u) (hx : x (z u) < 2)
    {q : E → Phase} (hq : ContDiffAt ℝ k q u)
    {g : E → Mat 4 4} (hg : ContDiffAt ℝ k g u) (hs : Sliced (g u)) :
    ContDiffAt ℝ k (fun y => datum (z y) (q y) (g y)) u := by
  have hc := cd_cov hz hx hq.snd
  have hd := speed_cov hx hs (q u).2
  exact (((hg.minSpeed contDiffAt_const hc hd).add
    (hq.snd.clm_apply contDiffAt_const)).sub (contDiffAt_const.mul hq.fst)).prodMk
      ((cda hz hx).clm_apply (hg.minVel contDiffAt_const hc hd))

end

lemma ring_band : ringX ⊆ Model.band :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

lemma site_ring {s : State} (hn : s.1.2 ∈ shell) (hq : s.2 ∈ box) :
    x (site s) ∈ ringX := by
  rw [site, x_polar _ (ring_lt hq.1) (rad_dir (ne_shell hn))]
  exact hq.1

private lemma cd_site {s : State} (hn : s.1.2 ∈ shell) {k : ℕ∞ω} :
    ContDiffAt ℝ k site s :=
  contDiffAt_polar contDiffAt_fst.fst (contDiffAt_const.add contDiffAt_snd.fst)
    ((contDiffAt_dir (ne_shell hn)).comp s contDiffAt_fst.snd)

private def core : Set State := ({0} ×ˢ shell) ×ˢ box

private lemma compact_core : IsCompact core :=
  (isCompact_singleton.prod compact_shell).prod compact_box

private def response (p : State × Mat 4 4) :=
  datum (site p.1) p.1.2 (Model.g 0 (site p.1) + p.2)

private lemma cd_response {k : ℕ} (s) (hs : s ∈ core) :
    ContDiffAt ℝ k response (s,0) := by
  have hr := site_ring hs.1.2 hs.2
  have hp : ‖(0 : V 4)‖ < 1/100 := by norm_num
  have hsite := (cd_site (k := ∞) hs.1.2).comp (s, (0 : Mat 4 4)) contDiffAt_fst
  have hg := (Model.contDiffAt_g hp (ring_band hr)).comp (s,0) hsite
  have hsliced : Sliced (Model.g 0 (site s) + 0) := by
    rw [add_zero]
    exact Model.sliced_g hp (ring_band hr)
  exact (cd_datum hsite (ring_lt hr) contDiffAt_fst.snd
    (hg.add contDiffAt_snd) hsliced).of_le (WithTop.coe_le_coe.mpr le_top)

private def shift (t : ℝ) (s : State) : State := ((s.1.1 - t, s.1.2), s.2)

private lemma site_shift (t : ℝ) (s : State) :
    site (shift t s) = site s - tx t 0 := by
  rw [site, site, polar, polar, ← tx_sub, sub_zero]
  rfl

private lemma datum_stationary {z w} (e : sp z = sp w) (q : Phase) (g) :
    datum z q g = datum w q g := by
  unfold datum cov raw
  rw [Model.fderiv_eq_of_sp_eq Model.x_eq e, Model.fderiv_eq_of_sp_eq Model.ang_eq e]

private def inputAt (g : Field4) (t : ℝ) (s : State) :=
  (shift t s, (g - Model.g 0) (site s))

private lemma response_id (g : Field4) (t : ℝ) :
    inner g = fun s => response (inputAt g t s) := by
  funext s
  have he : sp (site (shift t s)) = sp (site s) := by
    rw [site, site, sp_polar, sp_polar]
    rfl
  simp only [inner, response, inputAt, Pi.sub_apply]
  rw [datum_stationary he, Model.g_eq_of_sp_eq 0 he, add_sub_cancel]
  rfl

/-- Spacetime jets controlled at fixed coordinate time in the ring. -/
@[expose] def RingBound (k : ℕ) (t : ℝ) (f : Field4) (C : ℝ) :=
  ∀ z, (z : V 4) 0 = t → x z ∈ ringX → JBound k f z C

/-- Profile jets controlled at fixed time for boxed phase, all ambient angles. -/
@[expose] def ProfileBound (k : ℕ) (t : ℝ) (f : State → ℝ × V 3) (C : ℝ) :=
  ∀ n q, q ∈ box → JBound k f ((t,n),q) C

variable {k : ℕ} {t A B : ℝ}

lemma RingBound.mono {g} (h : RingBound k t g A) (e : A ≤ B) : RingBound k t g B :=
  fun _ ht hx => (h _ ht hx).mono e

private lemma shift_core {n} (hn : n ∈ shell) {q} (hq : q ∈ box) :
    shift t ((t,n),q) ∈ core :=
  ⟨⟨sub_self _, hn⟩, hq⟩

private lemma shift_bound (t : ℝ) (s : State) :
    JBound k (fun a => shift t a - shift t s) s 1 :=
  JBound.subtract.congr (.of_forall fun _ =>
    Prod.ext (Prod.ext (sub_sub_sub_cancel_right ..) rfl) rfl)

private lemma site_bound (k : ℕ) :
    ∃ C > 0, ∀ {t d g}, RingBound k t g d →
      ∀ n ∈ shell, ∀ q ∈ box,
        JBound k (fun s => g (site s)) ((t,n),q) (C*d) := by
  obtain ⟨M, -, hm⟩ := JBound.exists_bound (k := k) compact_core
    (fun _ h => cd_site h.1.2)
  refine ⟨jetFactor k (jetFactor k 1 * M), jetFactor_pos ..,
    fun {t d g} hg n hn q hq => ?_⟩
  have hs := (hm _ (shift_core hn hq)).comp_center (f := shift t) _ (shift_bound ..)
  exact JBound.comp_center (f := site) (hg _ rfl (site_ring hn hq)) (tx t 0)
    (hs.congr (.of_forall fun _ => (site_shift ..).symm))

/-- Response to a pair of nearby metrics. -/
theorem profile_estimate (k : ℕ) :
    ∃ δ > 0, ∃ A > 0, ∃ L > 0,
      ∀ {t g}, RingBound k t (g - Model.g 0) δ →
        ProfileBound k t (profile g) A ∧
        ∀ {g' d}, RingBound k t (g' - Model.g 0) δ →
          RingBound k t (g-g') d → ProfileBound k t (profile g-profile g') (L*d) := by
  obtain ⟨C, hC, hc⟩ := site_bound k
  obtain ⟨E, hE, he⟩ := extend_bound k
  obtain ⟨δ, hd, M, hM, hm⟩ := JBound.exists_bound_near (k := k+1) compact_core cd_response

  let J := jetFactor k (max 1 (C*δ)) * M
  have hJ : 0 < J := mul_pos (jetFactor_pos ..) hM
  refine ⟨δ, hd, E*J, by positivity, E*(2^k * J * C), by positivity, ?_⟩
  intro t g hg
  have hb {g} (h : RingBound k t (g - Model.g 0) δ) {n} (hn : n ∈ shell) {q} (hq : q ∈ box) :
      JBound k (fun u => inputAt g t u - (shift t ((t,n),q), 0)) ((t,n),q) (max 1 (C*δ)) :=
    ((shift_bound ..).prodMk' (hc h n hn q hq)).congr
      (.of_forall fun _ => Prod.ext rfl (sub_zero _))
  have hv {g} (h : RingBound k t (g - Model.g 0) δ) {n} (hn : n ∈ shell) {q} (hq : q ∈ box) :
      ‖(inputAt g t ((t,n),q)).2‖ ≤ δ :=
    (h _ rfl (site_ring hn hq)).val
  constructor
  · intro n q hq
    refine he (fun m hn => ?_) n
    rw [response_id g t]
    exact ((hm _ (shift_core hn hq) _ (hv hg hn hq)).of_le k.le_succ).comp_center
      (f := inputAt g t) _ (hb hg hn hq)
  intro g' d hg' hdiff n q hq
  rw [profile, profile, ← extend_sub, mul_assoc, mul_assoc (2^k*J)]
  refine he (fun m hn => ?_) n
  rw [response_id g t, response_id g' t]
  refine JBound.seg_difference (f := inputAt g' t) (g := inputAt g t)
    (hb hg' hn hq) (hb hg hn hq) ?_ ?_
  · have hconv := (convex_singleton (shift t ((t,m),q))).prod
      (convex_closedBall (0 : Mat 4 4) δ)
    intro p hp
    have hp' := hconv.segment_subset
      (x := inputAt g' t ((t,m),q)) (y := inputAt g t ((t,m),q))
      ⟨rfl, mem_closedBall_zero_iff.mpr (hv hg' hn hq)⟩
      ⟨rfl, mem_closedBall_zero_iff.mpr (hv hg hn hq)⟩ hp
    exact hm p.1 (by rw [mem_singleton_iff.mp hp'.1]; exact shift_core hn hq) p.2
      (mem_closedBall_zero_iff.mp hp'.2)
  · have hj := hc hdiff m hn q hq
    exact ((JBound.zero.mono hj.nonneg).prodMk hj).congr
      (.of_forall fun _ => Prod.ext (sub_self _) (sub_sub_sub_cancel_right ..))

end

/-!
## Exact roots of the profile

Read off root, radial derivative, and rotation there for Kerr.
The Schwarzschild residual flux has full derivative zero on the
zero section: on radial component zero the speed is bounded above
by testing with the stationary null vector.
-/

section

/-- Root displacement in exact Kerr. -/
@[expose] def root (p : V 4) := Model.xPlus p - mid

lemma mid_root (p : V 4) : mid + root p = Model.xPlus p :=
  add_sub_cancel ..

lemma root_zero : root 0 = 0 := by rw [root, Model.xPlus_zero, mid, sub_self]

section

variable {p : V 4} (hp : ‖p‖ < 1/100)
include hp

lemma rotation (t) {n} (hn : rad n = 1) :
    (profile (Model.g p) ((t,n), root p, 0)).2 = Model.omega p ⨯₃ n := by
  rw [profile_unit _ _ hn]
  simp only [datum, mid_root, cov_zero]
  have hl := Model.band_lt (Model.xPlus_mem hp)
  have hx := x_polar t hl hn
  rw [Model.minVel_plus hp hx, fderiv_ang_dpolar (hx.trans_lt hl) ?_, ang_polar t hl hn]

  exact dot_cross_self ..

private lemma inner_radial (t) {n} (hn : n ∈ shell) :
    (inner (Model.g p) ((t,n), root p, 0)).1 = -(red * root p) ∧
    HasDerivAt (fun r => (inner (Model.g p) ((t,n), r, 0)).1)
      (Model.kappa p - red) (root p) := by
  have hu := rad_dir (ne_shell hn)
  simp only [inner, datum, site, cov_zero, mid_root, zero_apply, add_zero]
  constructor
  · rw [Model.minSpeed_plus hp (x_polar t (Model.band_lt (Model.xPlus_mem hp)) hu), zero_sub]
  · have h := Model.hasDerivAt_minSpeed_plus hp t hu
    rw [← mid_root] at h
    simpa only [mul_one] using!
      (h.comp (root p) ((hasDerivAt_id' _).const_add mid)).sub
        ((hasDerivAt_id' _).const_mul red)

lemma radial_root (y : X) :
    flux (Model.g p) (y, root p, 0) = -(red * root p) ∧
    HasDerivAt (fun r => flux (Model.g p) (y, r, 0)) (Model.kappa p - red) (root p) := by
  obtain ⟨t, n⟩ := y
  simp only [flux, profile, extend, poleAt, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
    smul_eq_mul]
  obtain ⟨h0, h0'⟩ := inner_radial hp t pole_shell
  by_cases hn : n ∈ shell
  · obtain ⟨h1, h1'⟩ := inner_radial hp t hn
    constructor
    · rw [h1, h0, sub_self, mul_zero, add_zero]
    · simpa only [sub_self, mul_zero, add_zero] using!
        h0'.add ((h1'.sub h0').const_mul (cut n))
  · simp only [cut_zero hn, zero_mul, add_zero]
    exact ⟨h0, h0'⟩

lemma tiny_root {k : ℕ} {a : ℝ} (ha : |root p| ≤ a) :
    Tiny k a (flux (Model.g p)) (fun _ => root p) := by
  refine ⟨fun _ _ => (JBound.const _).mono ha, fun y _ => ?_⟩
  rw [duo, fderiv_fun_const, Pi.zero_apply, (radial_root hp y).1]
  exact zero_sub _

end

lemma schwarz_small : ‖(0 : V 4)‖ < 1/100 := by norm_num

private lemma schwarz_test {z} (hz : x z = Model.xPlus 0) (p : Mom) :
    minSpeed (Model.g 0 z) (Pi.single 0 1) (cov z p) ≤ -p e := by
  have hb : x z ∈ Model.band := hz.symm ▸ Model.xPlus_mem schwarz_small
  have hx := Model.band_lt hb
  have hd := speed_cov hx (Model.sliced_g schwarz_small hb) 0
  rw [cov_zero] at hd
  apply (hd.toSpeedMetric.minSpeed_le_unit _ hd.minVel_causal hd.minVel_unit).trans
  rw [Model.minVel_plus schwarz_small hz, Model.omega_zero, map_zero, LinearMap.zero_apply,
    cov_dot, fderiv_x_dpolar hx (dotProduct_zero _),
    fderiv_ang_dpolar hx (dotProduct_zero _), dpolar_time, zero_sub]
  exact le_rfl

private lemma schwarz_inner (t) {n} (hn : n ∈ shell) (p : Mom) :
    (inner (Model.g 0) ((t,n), 0, p)).1 ≤ 0 := by
  have hu := rad_dir (ne_shell hn)
  simp only [inner, datum, site, mul_zero, add_zero, sub_zero]
  rw [show mid = Model.xPlus 0 from Model.xPlus_zero.symm]
  exact le_neg_iff_add_nonpos_right.mp (schwarz_test
    (x_polar t (Model.band_lt (Model.xPlus_mem schwarz_small)) hu) p)

private lemma schwarz_le (y : X) (p : Mom) :
    flux (Model.g 0) (y, 0, p) ≤ 0 := by
  obtain ⟨t,n⟩ := y
  simp only [flux, profile, extend, poleAt, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
    smul_eq_mul]
  by_cases hn : n ∈ shell
  · rw [mul_sub, ← add_sub_assoc, add_comm, add_sub_assoc, ← one_sub_mul]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (schwarz_inner t hn p))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (schwarz_inner t pole_shell p))
  · rw [cut_zero hn, zero_mul, add_zero]
    exact schwarz_inner t pole_shell p

section

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {F : E × ℝ × P → ℝ} {y : E}

private lemma radial_der {r d}
    (hd : DifferentiableAt ℝ F (y,r,0))
    (hr : HasDerivAt (fun s => F (y,s,0)) d r) :
    fderiv ℝ F (y,r,0) (0,1,0) = d :=
  (hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (y,s,(0 : P))) r
    ((hasDerivAt_const ..).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..)))).unique hr

private lemma double_of_max (hr : HasDerivAt (fun s => F (y,s,0)) 0 0)
    (hm : ∀ z p, F (z,0,p) ≤ F (y,0,0)) :
    fderiv ℝ F (y,0,0) = 0 := by
  by_cases hd : DifferentiableAt ℝ F (y,0,0)
  · let L : (E × P) →L[ℝ] E × ℝ × P :=
      (ContinuousLinearMap.fst ..).prod ((0 : (E × P) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ..))
    have hmax : IsLocalMax (F ∘ L) (y,0) :=
      .of_forall fun z => hm z.1 z.2
    have he := hmax.hasFDerivAt_eq_zero (hd.hasFDerivAt.comp (y,0) L.hasFDerivAt)
    refine ContinuousLinearMap.ext ?_
    rintro ⟨v,r,p⟩
    have hz : fderiv ℝ F (y,0,0) (v,0,p) = 0 := DFunLike.congr_fun he (v,p)
    have eq : (v,r,p) = (v,0,p) + r • (0,1,0) := by
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    rw [eq, map_add, hz, map_smul, radial_der hd hr, smul_zero, add_zero]
    rfl
  · exact fderiv_zero_of_not_differentiableAt hd

end

lemma schwarz_double (y : X) :
    flux (Model.g 0) (y, 0) = 0 ∧ fderiv ℝ (flux (Model.g 0)) (y, 0) = 0 := by
  have rr := radial_root schwarz_small y
  rw [root_zero, mul_zero, neg_zero, show Model.kappa 0 = red from Model.kappa_zero, sub_self] at rr
  exact ⟨rr.1, double_of_max rr.2 (fun z p => (schwarz_le z p).trans rr.1.ge)⟩

end

/-!
## Rates from profile estimates

A small solution of the redshifted HJ equation gives a null graph.
Compare it and the angular velocity field on it to their Kerr values.
To see the radial rate for the maximum widening speed, we compare one
more profile derivative to that of Kerr at its root.
-/

section

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {f g : E → F} {A B : ℝ} {x y z : E}

private lemma secant (hs : Convex ℝ s) (hf : ∀ w ∈ s, JBound 2 f w A)
    (hd : JBound 1 (f-g) z B) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    DifferentiableAt ℝ g z ∧
    ‖f x - f y - fderiv ℝ g z (x-y)‖ ≤
      (A * (‖x-y‖ + ‖x-z‖) + B) * ‖x-y‖ := by
  have hdf (w) (hw : w ∈ s) := (hf w hw).cd.differentiableAt (by decide)
  have hg : DifferentiableAt ℝ g z :=
    (sub_sub_cancel f g) ▸ ((hdf z hz).sub (hd.cd.differentiableAt (by decide)))
  refine ⟨hg, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => ((hdf _ (hs.segment_subset hx hy hw)).hasFDerivAt.sub
      (fderiv ℝ g z).hasFDerivAt).hasFDerivWithinAt)
    ?_ (right_mem_segment ..) (left_mem_segment ..)
  intro w hw
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f z) _).trans
  rw [← fderiv_sub (hdf z hz) hg]
  apply add_le_add _ hd.der.val
  apply (jlip hs (fun w h => (hf w h).der) (hs.segment_subset hx hy hw) hz).trans
  apply mul_le_mul_of_nonneg_left _ (hf z hz).nonneg
  apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
  exact add_le_add_left ((norm_sub_le_of_mem_segment hw).trans (norm_sub_rev y x).le) _

end

/-- Add the Schwarzschild horizon radius to a displacement. -/
@[expose] def liftHeight (u : X → ℝ) : Height := fun y => mid + u y

/-- Estimates feeding all graph properties except redshift. -/
structure Estimates (d : Backdrop) (u : X → ℝ) (A B D : ℝ) : Prop where
  tiny : Tiny 31 σ (flux d.g) u
  env_nonneg (t : ℝ) : 0 ≤ d.m.env t
  small (t : ℝ) : ‖d.m.path t‖ < 1/100
  near (t : ℝ) : |root (d.m.path t)| ≤ σ
  jet (y) (hy : y ∈ half) :
    JBound 30 (fun w => u w - root (d.m.path y.1)) y (D * d.m.env y.1)
  bound (t) (ht : -0.01 < t) : ProfileBound 2 t (profile d.g) A
  difference (t) (ht : -0.01 < t) :
    ProfileBound 1 t (profile d.g - profile (Model.g (d.m.path t))) (B * d.m.env t)
  sliced (z) (hz : z ∈ Height.tube) : Sliced (d.g z)
  smooth (z) (hz : z ∈ Height.tube) : ContDiffAt ℝ 1 d.g z

/-- Remaining input: redshift on the graph on the preferred vector. -/
@[expose] def Positive (d : Backdrop) (u : X → ℝ) : Prop :=
  ∀ z : V 4, -0.01 < z 0 → (liftHeight u).gap z = 0 →
    let v := (liftHeight u).light d.g z
    0.1 ≤ Coord.christApply (physical d.g) z v v 0

namespace Estimates

variable {d : Backdrop} {u : X → ℝ} {A B D C : ℝ}
  (h : Estimates d u A B D)

include h

variable {y : X} {z : V 4}

lemma cd (hy : y ∈ half) : ContDiffAt ℝ 30 (liftHeight u) y :=
  contDiffAt_const.add ((h.tiny.jet y hy).of_le (by decide : 30 ≤ 31)).cd

lemma range (hy : y ∈ half) : liftHeight u y ∈ Ioo 0.4999999 0.5000001 :=
  range_small (h.tiny.jet y hy).val

private lemma radius (hy : y ∈ half) : liftHeight u y ∈ ringX :=
  ring_small (h.tiny.jet y hy).val

lemma tube (hz : -0.01 < z 0) (he : (liftHeight u).gap z = 0) : z ∈ Height.tube :=
  ⟨hz, (sub_eq_zero.mp he) ▸ h.radius (y := (z 0, ang z)) hz⟩

lemma cov_lift (hz : z ∈ Height.tube) :
    (liftHeight u).cov z = cov z (fderiv ℝ u (z 0, ang z)) := by
  have hd := (h.cd (y := (z 0, ang z)) hz.1).differentiableAt (by decide)
  rw [← cov_height (ring_lt hz.2) hd]
  unfold liftHeight
  rw [fderiv_const_add]

private lemma speed (hz : z ∈ Height.tube) :
    SpeedData (d.g z) (Pi.single 0 1) ((liftHeight u).cov z) := by
  rw [h.cov_lift hz]
  exact speed_cov (ring_lt hz.2) (h.sliced z hz) _

private lemma light_cd (hz : z ∈ Height.tube) :
    ContDiffAt ℝ 1 ((liftHeight u).light d.g) z := by
  have hg := Height.gap_cd (ring_lt hz.2) (h.cd hz.1)
  have hc : ContDiffAt ℝ 1 (liftHeight u).cov z := contDiffAt_pi.mpr fun _ =>
    ((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).neg
  exact (h.smooth z hz).minVel contDiffAt_const hc (h.speed hz)

/-- Off-graph profile evaluation. -/
private lemma off (hz : z ∈ Height.tube) :
    let y := (z 0, ang z)
    profile d.g (y, x z - mid, fderiv ℝ u y) =
      (minSpeed (d.g z) (Pi.single 0 1) ((liftHeight u).cov z) +
        fderiv ℝ u y e - red * (x z - mid), (liftHeight u).turn d.g z) := by
  dsimp only
  rw [profile_unit _ _ (rad_ang (ring_lt hz.2))]
  simp only [add_sub_cancel, polar_repr, datum, ← h.cov_lift hz]
  rfl

private lemma on_turn {t} (ht : -0.01 < t) {n} (hn : rad n = 1) :
    (liftHeight u).turn d.g ((liftHeight u).pt t n) = (profile d.g ((t,n), duo u (t,n))).2 := by
  have hr := h.radius (y := (t,n)) ht
  have hl := ring_lt hr
  have hx := Height.x_pt hl hn
  have hoff := h.off (z := (liftHeight u).pt t n) ⟨ht, hx.symm ▸ hr⟩
  have e : liftHeight u (t,n) - mid = u (t,n) := add_sub_cancel_left ..
  simp only [hx, Height.pt_zero, Height.ang_pt hl hn, e] at hoff
  exact congrArg Prod.snd hoff.symm

private lemma min_flux (hz : z ∈ Height.tube) :
    let y := (z 0, ang z)
    minSpeed (d.g z) (Pi.single 0 1) ((liftHeight u).cov z) =
      flux d.g (y, x z - mid, fderiv ℝ u y) - flux d.g (y, duo u y) -
        red * (liftHeight u).gap z := by
  dsimp only
  rw [← h.tiny.eqn _ hz.1, flux, h.off hz]
  simp only [Height.gap, liftHeight]
  ring

private lemma min_zero (hz : z ∈ Height.tube) (he : (liftHeight u).gap z = 0) :
    minSpeed (d.g z) (Pi.single 0 1) ((liftHeight u).cov z) = 0 := by
  have hx : x z - mid = u (z 0, ang z) := by
    rw [← sub_eq_zero.mp he]
    exact add_sub_cancel_left ..
  rw [h.min_flux hz, hx, duo, sub_self, he, mul_zero, sub_zero]

private lemma surf_jet (hy : y ∈ half) : JBound 30 (duo u) y σ :=
  duo_bound (h.tiny.jet y hy)

lemma surf_error (hy : y ∈ half) :
    JBound 29 (fun w => duo u w - (root (d.m.path y.1), 0)) y (D * d.m.env y.1) := by
  apply (duo_bound (h.jet y hy)).congr
  exact .of_forall fun _ => Prod.ext rfl ((sub_zero _).trans (fderiv_sub_const _).symm)

private lemma surf_box (hy : y ∈ half) : duo u y ∈ box :=
  box_small (h.surf_jet hy).val

private lemma off_box (hz : z ∈ Height.tube) :
    (x z - mid, fderiv ℝ u (z 0, ang z)) ∈ box :=
  ⟨by rw [show mid + (x z - mid) = x z from add_sub_cancel ..]; exact hz.2,
    (h.surf_box (y := (z 0, ang z)) hz.1).2⟩

private lemma root_jet (y : X) :
    JBound 1 (fun _ => ((root (d.m.path y.1), 0) : Phase)) y σ :=
  (JBound.const _).mono (max_le (h.near _) (norm_zero.trans_le σ_pos.le))

private lemma root_box (y : X) : (root (d.m.path y.1), 0) ∈ box :=
  box_small (h.root_jet y).val

omit h in
private def radial : State := (0,1,0)

omit h in
private lemma norm_radial : ‖radial‖ = 1 := by simp [radial, Prod.norm_def]

omit h in
private lemma surf_sub (z : V 4) :
    let y := (z 0, ang z)
    (y, duo u y) - (y, x z - mid, fderiv ℝ u y) = (liftHeight u).gap z • radial := by
  simp only [radial, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Height.gap, liftHeight,
    duo, Prod.mk_sub_mk, sub_self]
  exact Prod.ext rfl (Prod.ext (by ring) rfl)

private lemma slice (hy : y ∈ half) :
    ∀ s ∈ ({y} : Set X) ×ˢ box, JBound 2 (profile d.g) s A := by
  rintro ⟨y',p⟩ ⟨(hy' : y'=y), hp⟩
  subst y'
  exact h.bound _ hy y.2 p hp

private lemma turn_sub (hz : z ∈ Height.tube) :
    ‖(liftHeight u).turn d.g z -
      (liftHeight u).turn d.g ((liftHeight u).pt (z 0) (ang z))‖ ≤ A * |(liftHeight u).gap z| := by
  let y := (z 0, ang z)
  have hy : y ∈ half := hz.1
  have hoff := congrArg Prod.snd (h.off hz)
  dsimp only at hoff
  rw [h.on_turn hz.1 (rad_ang (ring_lt hz.2)), ← hoff, norm_sub_rev]

  apply (jlip (w := (y, duo u y)) (z := (y, x z - mid, fderiv ℝ u y))
    ((convex_singleton y).prod convex_box)
    (fun s hs => ((h.slice hy s hs).of_le (by decide)).snd)
    ⟨rfl, h.surf_box hy⟩ ⟨rfl, h.off_box hz⟩).trans
  rw [surf_sub, norm_smul, norm_radial, mul_one]
  exact le_rfl

private lemma gap_rate (hz : z ∈ Height.tube)
    (hA : 0 ≤ A) (hAC : A ≤ C) (hBC : A*D+B ≤ C) :
    let l := liftHeight u
    |fderiv ℝ l.gap z (l.light d.g z) - Model.kappa (d.m.path (z 0)) * l.gap z| ≤
      C * (|l.gap z| + d.m.env (z 0)) * |l.gap z| := by
  let y := (z 0, ang z)
  have hy : y ∈ half := hz.1
  let p := d.m.path (z 0)
  let S : State := (y, duo u y)
  let Z : State := (y, x z - mid, fderiv ℝ u y)
  let R : State := (y, root p, 0)
  let G := flux (Model.g p)
  let H := (liftHeight u).gap z
  let E := d.m.env (z 0)
  obtain ⟨hd, hs⟩ := secant (x := S) (y := Z) (z := R) (f := flux d.g) (g := G)
    ((convex_singleton y).prod convex_box) (fun s h' => (h.slice hy s h').fst)
    ((h.difference _ hz.1 _ _ (h.root_box y)).fst)
    ⟨rfl, h.surf_box hy⟩ ⟨rfl, h.off_box hz⟩ ⟨rfl, h.root_box y⟩
  have he : fderiv ℝ G R radial = Model.kappa p - red :=
    radial_der hd (radial_root (h.small _) y).2
  rw [show S-Z = H • radial from surf_sub z, map_smul, he, smul_eq_mul,
    norm_smul, norm_radial, mul_one] at hs
  have hsr : ‖S-R‖ ≤ D * E := by
    have hj := h.surf_error hy
    exact max_le (by change ‖y-y‖ ≤ _; rw [sub_self, norm_zero]; exact hj.nonneg) hj.val
  dsimp only
  have hdg : fderiv ℝ (liftHeight u).gap z ((liftHeight u).light d.g z) =
      -(flux d.g Z - flux d.g S - red * H) := by
    rw [← h.min_flux hz, ← (h.speed hz).minVel_dot, Height.cov_dot, neg_neg]
    rfl
  rw [hdg]
  change |-(flux d.g Z - flux d.g S - red * H) - Model.kappa p * H| ≤ _
  rw [show -(flux d.g Z - flux d.g S - red * H) - Model.kappa p * H =
    flux d.g S - flux d.g Z - H * (Model.kappa p - red) by ring]
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg H)
  calc
    A * (|H| + ‖S-R‖) + B * E ≤ A * (|H| + D * E) + B * E := by gcongr
    _ = A * |H| + (A*D+B) * E := by ring
    _ ≤ C * (|H| + E) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hAC (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hBC (h.env_nonneg _))

omit h in
private def error (d : Backdrop) (u : X → ℝ) (t : ℝ) (y : X) :=
  (profile d.g (y, duo u y)).2 - (profile (Model.g (d.m.path t)) (y, root (d.m.path t), 0)).2

private lemma error_eq {t} (ht : -0.01 < t) {n} (hn : rad n = 1) :
    (liftHeight u).wobble d.g d.m t n = error d u t (t,n) := by
  rw [Height.wobble, error, h.on_turn ht hn, rotation (h.small _) _ hn]

omit h in
private def wobbleCost (A B D : ℝ) :=
  2 * (jetFactor 1 1 * A) * D + jetFactor 1 1 * B

private lemma error_est (hC : wobbleCost A B D ≤ C) (hy : y ∈ half) :
    JBound 1 (error d u y.1) y (C * d.m.env y.1) := by
  let p := d.m.path y.1
  let q : Phase := (root p, 0)
  let S (y) := (y, duo u y)
  let R (y : X) := (y, q)
  let E := d.m.env y.1
  have hS := ((h.surf_jet hy).of_le (by decide : 1 ≤ 30)).mono σ_le
  have hR := (h.root_jet y).mono σ_le
  have hj := (h.surf_error hy).of_le (by decide : 1 ≤ 29)
  have hd : JBound 1 (fun w => S w - R w) y (D*E) :=
    ((JBound.zero.mono hj.nonneg).prodMk hj).congr (.of_forall fun _ => Prod.ext (sub_self _) rfl)

  have seg : segment ℝ (R y) (S y) ⊆ ({y} : Set X) ×ˢ box :=
    ((convex_singleton y).prod convex_box).segment_subset
      ⟨rfl, h.root_box y⟩ ⟨rfl, h.surf_box hy⟩
  have h1 := JBound.seg_difference (f := R) (g := S)
    hR.center_graph hS.center_graph (fun s hs => h.slice hy s (seg hs)) hd
  have h2 := (h.difference _ hy _ _ (h.root_box y)).comp_graph hR
  apply JBound.mono _ (mul_le_mul_of_nonneg_right hC (h.env_nonneg y.1))
  rw [wobbleCost, add_mul, mul_assoc (2 * _), mul_assoc (jetFactor 1 1) B, ← pow_one (2 : ℝ)]
  apply ((h1.add h2).snd).congr
  exact .of_forall fun w => (sub_add_sub_cancel _ ((profile d.g (R w)).2) _).symm

omit h in
/-- One possible constant in Good. -/
def cost (A B D : ℝ) := max (max A D) (max (A*D+B) (wobbleCost A B D))

theorem good (hA : 0 ≤ A) (hC : cost A B D ≤ C)
    (hp : Positive d u) : (liftHeight u).Good d.g d.m C := by
  simp only [cost, max_le_iff] at hC
  exact {
    cd := fun hy => h.cd hy
    range := fun hy => h.range hy
    jet := fun {y} hy => by
      have he (w) : liftHeight u w - Model.xPlus (d.m.path y.1) =
          u w - root (d.m.path y.1) := by unfold liftHeight root; ring
      simp only [he]
      exact (h.jet y hy).bound.trans
        (mul_le_mul_of_nonneg_right hC.1.2 (h.env_nonneg _))
    light_cd := fun hz => h.light_cd hz
    light_time := fun hz => (h.speed hz).minVel_zero
    light_null := fun hz => (h.speed hz).minVel_null
    gap_rate := fun hz => h.gap_rate hz hA hC.1.1 hC.2.1
    turn_gap := fun hz => (h.turn_sub hz).trans
      (mul_le_mul_of_nonneg_right hC.1.1 (abs_nonneg _))
    wobble_le := fun {t n} ht hn => by
      rw [h.error_eq ht hn]
      exact (h.error_est (y := (t,n)) hC.2.2 ht).val
    wobble_lip := fun {t n n'} ht hn hn' => by
      rw [h.error_eq ht hn, h.error_eq ht hn']
      have he (y) (hy : y ∈ ({t} : Set ℝ) ×ˢ (univ : Set (V 3))) :
          JBound 1 (error d u t) y (C * d.m.env t) :=
        hy.1 ▸ h.error_est hC.2.2 (show -0.01 < y.1 from hy.1 ▸ ht)
      simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg _)] using
        jlip (w := (t,n)) (z := (t,n')) ((convex_singleton _).prod convex_univ)
          he ⟨rfl, trivial⟩ ⟨rfl, trivial⟩
    cov_null := fun hz he => by
      have ht := h.tube hz he
      exact ((h.sliced _ ht).minSpeed_zero_iff.mp (h.min_zero ht he)).1
    cov_mono := fun hz he => by
      have ht := h.tube hz he
      exact (h.sliced _ ht).mono_iff_minSpeed.mpr (h.min_zero ht he).ge
    redshift := fun {z v} hz he hv hc ht => by
      have htube := h.tube hz he
      have eq := (h.speed htube).eq_smul_minVel hc
        (by rw [h.min_zero htube he, zero_mul, Height.cov_dot, ht, neg_zero])
      rw [single_dotProduct, hv, mul_one, one_smul] at eq
      rw [eq]
      exact hp z hz he
  }

end Estimates

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon
