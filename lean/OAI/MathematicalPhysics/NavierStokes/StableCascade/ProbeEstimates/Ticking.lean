module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Coverage
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Seconds.Watch
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.VectorCalculus.Volume
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Calendar proofs

In cavity time, take the literal vorticity right-hand side,
and its aperture as our rate tape (`Seconds`). This gives Taylor
regularity and identifies the rate by speed-change probes.
For nominal pricing, use Maxwell stress and local velocity
(`Stress`) to price spatial jets through activation, and aperture rate
in cavity.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

namespace Stress

open Analysis.AsymptoticField PhysicalCascade CavityDisplay Metric _root_.MeasureTheory

/-! ## Stress test -/

def energy (v : VF) (x) := dot (v x) (v x) / 2

def flux (v φ : VF) : VF :=
  fun y => dot (φ y) (v y) • v y - energy v y • φ y

lemma flux_div {v φ : VF} {x} (hv : DifferentiableAt ℝ v x) (hφ : DifferentiableAt ℝ φ x) :
    dot (φ x) (cross (v x) (curl v x)) + coordDivergence (flux v φ) x =
      dot (advect v φ x) (v x) + dot (φ x)
        (v x) * coordDivergence v x - energy v x * coordDivergence φ x := by
  have he : DifferentiableAt ℝ (energy v) x := by
    unfold energy
    simp only [div_eq_mul_inv]
    exact (differentiableAt_dot hv hv).mul (differentiableAt_const _)
  have prod : advect v (fun y => dot (φ y) (v y)) x =
      dot (advect v φ x) (v x) + dot (φ x) (advect v v x) :=
    by simpa only [dotCLM_apply] using advect_bil v (dotCLM ℝ) hφ hv
  unfold flux
  rw [coordDivergence_op.sub ((differentiableAt_dot hφ hv).fun_smul hv)
    (he.fun_smul hφ), coordDivergence_smul (differentiableAt_dot hφ hv) hv,
    coordDivergence_smul he hφ, prod, advect_eq_dot,
      advect_self hv, cross_skew (curl v x), dot_add_right,
    dot_neg_right]
  unfold energy
  abel

open Chamber

lemma sm_flux {u φ : VF} (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (flux u φ) :=
  ((contDiff_dot hp hu).smul hu).sub (((contDiff_dot hu hu).div_const _).smul hp)

/-- With viscous correction so even this part needs no derivatives
of vorticity. -/
def stress (ν : ℝ) (u w φ : VF) :=
  flux u φ - ν • fun y => cross (φ y) (w y)

lemma offset {u w φ : VF} (ν : ℝ) (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 φ)
    {s} (hc : IsCompact s) (hs : Function.support φ ⊆ s)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ y in s, f y = ∫ y in s, f y + coordDivergence (stress ν u w φ) y := by
  have sm := (sm_flux hu hp).sub ((contDiff_cross hp hw).const_smul ν)
  change ContDiff ℝ 1 (stress ν u w φ) at sm
  have sub : Function.support (stress ν u w φ) ⊆ s := by
    intro y hy
    refine hs fun hz => hy ?_
    simp [stress, flux, hz]
  have cp := HasCompactSupport.of_support_subset_isCompact hc sub
  rw [integral_add (hf.continuousOn.integrableOn_compact hc)
      ((contDiff_coordDivergence sm (k := 0)
        (by simp)).continuous.continuousOn.integrableOn_compact hc),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := coordDivergence _) ?_,
    integral_coordDivergence_zero sm cp, add_zero]
  exact fun _ hy => not_ne_iff.mp fun nz => hy (coordDivergence_op.support_subset hc.isClosed sub nz)

/-- Combine viscous terms on the test. -/
lemma augment (ν : ℝ) (v : VF) {u w φ : VF} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (hp : ContDiff ℝ 1 φ) (y) :
    dot (φ y) (RHS.flux ν v w y) + coordDivergence (stress ν u w φ) y =
    dot (φ y) (cross (v y) (w y)) + coordDivergence (flux u φ) y - ν * dot (w y) (curl φ y) := by
  have dp := hp.differentiable one_ne_zero y
  have dw := hw.differentiable one_ne_zero y
  rw [stress, coordDivergence_op.sub_pi ((sm_flux hu hp).differentiable one_ne_zero y)
    ((contDiff_cross hp hw).differentiable one_ne_zero y |>.const_smul _),
    coordDivergence_op.const_smul_pi, Pi.smul_apply, coordDivergence_cross dp dw,
    RHS.flux, Pi.sub_apply, Pi.smul_apply, dot_sub_right, dot_smul_right, smul_eq_mul]
  ring

attribute [local trop_rule] norm_dot_le norm_cross_le

variable [Scale] [p : Params]

abbrev core (i : ℕ) (x : R3) := ‖x‖ ≤ reachL i / 2

abbrev cheap := big 518

/-- Pointwise thresholds for a surrogate. -/
structure Proxy (i) (u v w : VF) (y) : Prop where
  value : ‖u y‖ ≤ cheap i
  div : ‖coordDivergence u y‖ ≤ cheap i
  defect : ‖w y - curl u y‖ ≤ cheap i
  speed : ‖v y - u y‖ * ‖w y‖ ≤ cheap i

section
variable {i} {x y : R3} {u v w : VF}

lemma core_of (hx : looks i x) (hy : y ∈ reachBall i x) : core i y :=
  (footprint hx hy).trans (by linarith only [reach_pos i])

variable [Separated p] [Funded i]

lemma error (h : Proxy i u v w y) :
    ‖cross (v y) (w y) - cross (u y) (curl u y)‖ ≤ big 519 i := by
  rw [← sub_add_sub_cancel (cross (v y) (w y)) (cross (u y) (w y)),
    ← cross_sub_left, ← cross_sub_right]
  bank [h.speed, h.value, h.defect]

lemma test {φ : VF} (h : Proxy i u v w y) (hu : DifferentiableAt ℝ u y)
    (hp : JetBoundAt 1 1 1 φ y (big 356 i)) :
    ‖dot (φ y) (cross (v y) (w y)) + coordDivergence (flux u φ) y‖ ≤ big 520 i := by
  rw [← sub_add_cancel (dot _ (cross (v y) _)) (dot (φ y) (cross (u y) (curl u y))),
    add_assoc, ← dot_sub_right, flux_div hu (hp.smooth.differentiableAt (by decide)),
    energy, advect_eq_fderiv]
  have div : ‖coordDivergence φ y‖ ≤ 3 * big 356 i := by
    simpa using (hp.coordDivergence (k := 0) zero_lt_one).norm_le
  bank [h.value, h.div, error h, hp.norm_le, div, hp.fderiv_le zero_lt_one le_rfl]

lemma test_fee [KernelTheory] (see : Vantage i) (mint : ∀ j, ∃ φ, Minted i x j φ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ ∞ w) (hd : coordDivergence w = 0)
    (sup : ∀ y, ‖w y‖ ≤ big 701 i)
    (h : ∀ y ∈ reachBall i x, Proxy i u v w y) :
    JetBoundAt 1 1 1 (peek i w) x (big 540 i) ∧
    ‖peek i (vpow (-2) i • coordLaplacian w - lieTwo v w) x‖ ≤ big 540 i := by
  constructor
  · have picture := see.colored (usable i) hw.continuous hu (fun y hy => (h y hy).value)
      (fun y hy => (h y hy).defect)
    exact (picture.order (by decide)).weaken (by bank)
  let ν := vpow (-2) i
  have cw : ContDiff ℝ 1 w := hw.of_le (by decide)
  have cf : ContDiff ℝ 1 (RHS.flux ν v w) :=
    (contDiff_cross hv cw).sub ((contDiff_curl hw (k := 1) (by decide)).const_smul ν)
  rw [← RHS.curl_flux (hv.differentiable (by decide)) (hw.of_le (by decide)) hd]
  refine (norm_le_three_mul (big 522 i * ((3 * reachL i / 8) ^ 3 * 6)) (fun j => ?_)).trans (by bank)
  obtain ⟨φ, m⟩ := mint j
  have sm : ContDiff ℝ 1 φ := m.jet.contDiff
  rw [m.on cf (subset_refl _), offset ν hu cw sm (isCompact_closedBall ..) m.support
    (contDiff_dot sm cf).continuous]
  refine norm_integral_closedBall_le (by bank) fun y hy => ?_
  rw [augment ν v hu cw sm]
  have b := test (h y hy) (hu.differentiable one_ne_zero y) (m.jet y trivial)
  have curl := ((m.jet y trivial).curl (k := 0) zero_lt_one).norm_le
  norm_num at curl
  bank [sup y, b, curl]

end

/-!
## Cheap velocity surrogate

Velocity is cheap through the smaller footprint, and vorticity has
a tiny tail. We cut the velocity off to localize within the footprint.
Its divergence and vorticity defect will be cheap through the whole
aperture measurement region. Indeed:

* curl of the exposed weather is cheap;
* the Biot–Savart error from shell truncation sees only the tail;
* the cutoff error differentiates the cutoff and not the velocity.
-/

abbrev span := cash 219
abbrev inner (i) := span i / 2
abbrev cold := chilly 0.011

structure Snap (i : ℕ) (H w : VF) : Prop where
  smooth : ContDiff ℝ ∞ w
  div : coordDivergence w = 0
  tail {x} : core i x → inner i < ‖x‖ → ‖w x‖ ≤ cold i
  sup (x) : ‖w x‖ ≤ big 701 i
  wind {x} : ‖x‖ ≤ span i → ‖biotSavart (reachL i) w x‖ ≤ big 301 i
  clear : coordDivergence H = 0
  weather : JetBoundOn 1 1 1 H univ (big 511 i)

def current (i : ℕ) (H w : VF) : VF := H + biotSavart (reachL i) w

def χ (i : ℕ) : R3 → ℝ := cutBall 0 (inner i) (span i)

def curtain (i : ℕ) (v : VF) : VF := fun y => χ i y • v y

variable {i} {x : R3}

lemma inner_lt : inner i < span i := half_lt_self (scalePower_pos ..)

lemma χ_in (hx : ‖x‖ ≤ inner i) : χ i x = 1 :=
  cutBall_one inner_lt (by simpa)

lemma χ_out (hx : span i < ‖x‖) : x ∉ tsupport (χ i) := fun h =>
  hx.not_ge (mem_closedBall_zero_iff.mp (tsupport_cutBall
    (half_pos (scalePower_pos ..)).le inner_lt h))

lemma χ_smooth : ContDiff ℝ 1 (χ i) := contDiff_cutBall.of_le (by decide)

lemma χ_cost : ‖χ i x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ χ i x from cutBall_nonneg)]
  exact cutBall_le_one

lemma χ_grad [Separated p] [Funded i] : ‖grad (χ i) x‖ ≤ 108 := by
  have j : JetBoundAt 1 2 1 (χ i) x 36 := by
    refine (jetAt_cutBall (by bank) inner_lt).shrink ?_
    rw [show span i - inner i = inner i from sub_half _]
    bank
  have h := (j.grad (k := 0) zero_lt_one).norm_le
  norm_num [pdCost] at h
  exact h

namespace Snap

variable {H w : VF} (s : Snap i H w)
include s

lemma cw : ContDiff ℝ 1 w := s.smooth.of_le (by decide)

lemma ch : ContDiff ℝ 1 H := s.weather.contDiff

variable [KernelTheory]
local notation "v" => current i H w

lemma cb : ContDiff ℝ 1 (biotSavart (reachL i) w) :=
    contDiff_biotSavart (k := 1) s.cw (.inl (reach_pos i))
lemma cv : ContDiff ℝ 1 v := s.ch.add s.cb

lemma solenoidal (x) : coordDivergence v x = 0 := by
  rw [current, coordDivergence_op.add_pi (s.ch.differentiable one_ne_zero x)
    (s.cb.differentiable one_ne_zero x), s.clear,
      coordDivergence_biotSavart s.cw (.inl (reach_pos i))]
  simp

variable [Separated p] [Funded i]

omit [KernelTheory] in
lemma near (hx : ‖x‖ ≤ span i) : ‖v x‖ ≤ big 512 i := by
  rw [current, Pi.add_apply]
  bank [(s.weather x trivial).norm_le, s.wind hx]

omit [KernelTheory] in
lemma fringe (hx : core i x) : ‖w x - curtain i w x‖ ≤ (big 900 i)⁻¹ := by
  rcases le_or_gt ‖x‖ (inner i) with ht | ht
  · rw [curtain, χ_in ht, one_smul, sub_self, norm_zero]
    bank
  · rw [curtain]
    bank [s.tail hx ht, χ_cost (i := i) (x := x)]

variable [Lens.Purse i]

lemma wide (x) : ‖v x‖ ≤ big 710 i := by
  rw [current, Pi.add_apply]
  bank [(s.weather x trivial).norm_le, norm_biotSavart_local
    (reach_pos i) (x := x) (fun y _ => s.sup y),
    newtonC_pos, shellC_pos (d := 3), Lens.Purse.newton (i := i), Lens.Purse.shell (i := i)]

lemma defect (hx : ‖x‖ ≤ span i) : ‖w x - curl v x‖ ≤ big 512 i := by
  have small : span i < reachL i / 10 := by bank
  have shell := collar_error s.cw.continuous (reach_pos i) (ε := cold i) (by bank)
    (fun _ hy z => s.tail z ((inner_lt.trans small).trans_le hy))
    (hx.trans small.le)
  have id : w x - curl v x = newtonErrorOp (reachL i) w x - curl H x := by
    rw [current, curl_op.add_pi (s.ch.differentiable one_ne_zero x)
      (s.cb.differentiable one_ne_zero x), curl_biotSavart_pos s.cw s.div (reach_pos i), Pi.sub_apply]
    abel
  have cost := ((s.weather x trivial).curl (k := 0) zero_lt_one).norm_le
  norm_num at cost
  rw [id]
  bank [cost, shell, Lens.Purse.newton (i := i)]

lemma proxy (hx : core i x) : Proxy i (curtain i v) v w x := by
  have c := χ_cost (i := i) (x := x)
  have speed : ‖v x - curtain i v x‖ * ‖w x‖ ≤ cheap i := by
    rw [curtain]
    rcases le_or_gt ‖x‖ (inner i) with hi | hi
    · rw [χ_in hi, one_smul, sub_self, norm_zero, zero_mul]
      bank
    · bank [s.tail hx hi, s.wide x, c]
  have dc := χ_smooth (i := i) |>.differentiable one_ne_zero x
  have dv := s.cv.differentiable one_ne_zero x
  rcases le_or_gt ‖x‖ (span i) with hs | hs
  · have g := χ_grad (i := i) (x := x)
    refine ⟨?_, ?_, ?_, speed⟩
    · rw [curtain]; bank [c, s.near hs]
    · unfold curtain
      rw [coordDivergence_smul dc dv, s.solenoidal, mul_zero, add_zero, advect_eq_dot]
      bank [g, s.near hs]
    · have id : w x - curl (curtain i v) x =
          (w x - curtain i w x) - cross (grad (χ i) x) (v x) + χ i x • (w x - curl v x) := by
        unfold curtain
        rw [curl_smul dc dv, smul_sub]
        abel
      rw [id]
      bank [s.fringe hx, g, s.near hs, c, s.defect hs]
  · have out := χ_out hs
    have z := image_eq_zero_of_notMem_tsupport out
    have zg : grad (χ i) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun m => out (grad_op.tsupport_subset m)
    refine ⟨?_, ?_, ?_, speed⟩
    · rw [curtain, z, zero_smul]; bank
    · unfold curtain
      rw [coordDivergence_smul dc dv, advect_eq_dot, zg, z]
      simp
      bank
    · unfold curtain
      rw [curl_smul dc dv, zg, z]
      simp
      bank [s.tail hx (inner_lt.trans hs)]

end Snap

/-! ## Snapshot of base watch -/

open Seconds Activation

variable [HarmonicTransfer.FarApart] [Tests.Cuts] [Main.Downbeat]
  [Almanac] [Screens] [PressureFeedback.Cage.Cloud]

lemma snapshot [Funded i] [Stamped i]
    {X : R.Inp i} {H w : Field} {B f} (h : Watch X H w B f)
    {t} (ht : t ∈ R.life i) :
    Snap i ((R.load X.2).H t) (w t) := by
  refine ⟨(h.sol.cx.slice t ht).smooth, h.marks.div t ht, ?_, h.fee.sup t ht,
    fun {x} => h.fee.wind t ht x, h.fee.ambient_div t ht, ?_⟩
  · intro x hx hi
    refine h.marks.paid t ht x (fun j => (PiLp.norm_apply_le x j).trans hx) ?_
    have hs : t ∈ wakes i := ⟨le_trans (by norm_num) ht.1, ht.2⟩
    by_contra! hbig
    have loc := Stamped.d.small hs (le_trans (by norm_num) hbig.le)
    bank [loc, hi]
  · exact ((((h.sol.reg.ambient.slice t ht).of_le (by per_order)).jetOn h.sol.pos).weaken
      (h.fee.ambient t ht)).order (by decide)

lemma fees [Classic] [KernelTheory] :
    Ev i, ∀ {X : R.Inp i} {H w : Field} {B f}, Watch X H w B f →
      ∀ t ∈ R.life i, ∀ x, looks i x →
        JetBoundAt 1 1 1 (peek i (w t)) x (big 540 i) ∧
        (t ∈ Seconds.test i → ‖peek i (slope i H w t) x‖ ≤ big 540 i) := by
  filter_upwards [Classic.good, eventually_funded, Lens.purse, vantage, minted]
    with i _ _ e see mint X H w B f h t ht x hx
  have s := snapshot h ht
  obtain ⟨j, a⟩ := test_fee see (mint x) (χ_smooth.smul s.cv) s.cv s.smooth s.div s.sup
    (fun _ hy => s.proxy (core_of hx hy))
  refine ⟨j, fun ht' => ?_⟩
  rw [h.wind ht'] at a
  exact a

end Stress

/-! ## Issuing the calendar -/

open Analysis.AsymptoticField Activation PortObservation Tests
open FrameRegistration (stepFee Tm)
open scoped FastCol

open AssayBounds

open Seconds Stress PhysicalCascade ReturnCalibration CavityDisplay

section

variable [Scale] [par : Params]

omit par in
lemma cavity_mem {t} : Hyper.mk t ∈ cavity ↔ Ev i, t i ∈ test i := by
  change 1 ≤ Hyper.mk t ∧ _ < Age.last ↔ _
  rw [Age.last_eq]
  transfer i
  rfl

omit par in
lemma cavity_represents {t} (h : Hyper.mk t ∈ cavity) : Represents t (Hyper.mk t).col :=
  Hyper.projectsTo_mk.mp (Age.slow_of_life (cavity_subset h)).moderate.represents

section
variable [HarmonicTransfer.FarApart]

lemma looked {Y y} (hr : VRep Y y) (hy : y ∈ bowl) : Ev i, looks i (Y i) :=
  reach_loc hr ((le_of_lt hy).trans (by trop []))

omit [HarmonicTransfer.FarApart] in
lemma radial (i) : Convex ℝ {x | looks i x} := by
  simpa [Metric.closedBall, looks] using convex_closedBall (0 : R3) (reachL i / 100)

variable [KernelTheory]
wvariable PhysicalCascade.Classic Screens PressureFeedback.Cage.Cloud Main.Downbeat Cuts

variable {X : ∀ i, R.Inp i} {H w : RepresentativeSequence R.Movie} {f g : ∀ i, R.Fax i} {b : Tape}

variable {B D : RepresentativeSequence ℝ} (books : Ev i, Watch (X i) (H i) (w i) (B i) (f i))
include books

lemma frame_fee (h : Projects w b) : ∀ t ∈ activated, Aperture (b t) bowl (stepFee 540) := by
  rintro ⟨t⟩ ht
  have jet : Ev i, JetBoundOn 1 1 1 (peek i (w i (t i))) {y | looks i y} (big 540 i) := by
    filter_upwards [books, fees, active_mem.mp ht] with i book fee ti
    exact fun y hy => (fee book _ (Ico_subset_Icc_self ti) y hy).1
  rw [show stepFee 540 = _ from (norm_cpowN (par.B 540)).symm]
  constructor
  · intro x hx
    refine h.price ht (represents_cpowN _) ?_
    intro U hu
    filter_upwards [jet, looked hu hx] with i j ui
    exact (j _ ui).norm_le
  · intro x hx y hy
    refine h.lip ht (represents_cpowN _) ?_
    intro V U hv hu
    filter_upwards [jet, looked hu hx, looked hv hy] with i j ui vi
    exact j.norm_sub_le_unit le_rfl (radial i) vi ui

lemma rate {p : CapsuleExposure.Fax.X}
    (dials : Ev i, Needle (f i) (g i) (slope i (H i) (w i)) (D i))
    (budget : PolyGrowth D) (rep : Represents g p)
    (read : ∀ t, Hyper.mk t ∈ cavity → Represents (fun i => f i (t i)) (b (Hyper.mk t))) :
    Rate b (SmTime.trace p) := by
  have dial (t) : Represents (fun i => g i (t i))
    (SmTime.trace p (Hyper.mk t)) := SmTime.trace_at rep rfl
  constructor
  · rintro ⟨t⟩ ht y hy
    obtain ⟨Y, hY⟩ := VRep.exists_rep y
    have rate := SolX.evalLift_represents (by decide) (dial t) hY
    have price : Ev i, ‖g i (t i) (Y i)‖ ≤ big 540 i := by
      filter_upwards [books, dials, fees, cavity_mem.mp ht, looked hY hy] with i book clock fee ti yi
      rw [clock.on ti]
      exact (fee book _ (test_life ti) _ yi).2 ti
    simpa only [LinearIsometryEquiv.norm_map, norm_cpowN] using! rate.rep.norm_le_of_ev
      (represents_cpowN _) price
  · obtain ⟨d, hd⟩ := (poly_iff_represents (X := 𝓡)).mp budget
    refine ⟨‖d‖, ?_⟩
    rintro ⟨t⟩ ht ⟨u⟩ hu
    have sub := (cavity_represents hu).sub (cavity_represents ht)
    rw [← norm_pow, ← norm_mul]
    refine (((read _ hu).sub (read _ ht)).sub
      (sub.smul (dial t))).norm_le_of_ev (hd.mul (sub.pow 2)) ?_
    filter_upwards [dials, cavity_mem.mp ht, cavity_mem.mp hu] with i h ti ui
    exact h.bend _ ti _ ui

end

variable [HarmonicTransfer.FarApart] [KernelTheory]
wvariable Cuts.OK Weight.OK PhysicalCascade.Classic

variable [Chamber.SpeedTheory] [Chamber.SpeedJetTheory]
wvariable Chronicle AmbientField.Clockwise Timed

lemma sitting : Calendar := by
  have early : Ev i, Main.Downbeat.stop i ≤ 1 := by
    have h := ti_one.le
    rw [Timed.entrance] at h
    transfer i [h]
    exact h
  have no : Ev i, R.Slip i 0 := holds_of_all R.Slip.zero
  constructor
  intro x b movie home
  have ok (d) : Engine.run.At ⟨x, d⟩ _ := ⟨movie.ok, rfl⟩
  obtain ⟨H, U, probe⟩ := AmbientField.Clockwise.test
  obtain ⟨B, budget, hH⟩ := probe.raw
  obtain ⟨A, hA⟩ := exists_represents x.1
  let X := fun i => (A i, U i)
  have rx : Represents X x := hA.prod (home.symm ▸ probe.base)
  -- Only reading the base here; arbitrary tangent.
  obtain ⟨w, _, f, _, log⟩ := Chronicle.record (ok x) rx rx
    (e := fun _ => 0) (j := fun _ => 0) no no
  have watching : Ev i, Watch (X i) (H i) (w i) (B i) (f i) := by
    filter_upwards [log.plays, hH, early] with i play hp short
    exact ⟨hp, play.sol.toSol, play.start.trans (add_zero _), play.marks, play.fee, short,
      (Age.R.good i).one_lt_last.le⟩

  obtain ⟨D, pay, g, dials⟩ := Seconds.print budget watching
  have pg : PolyGrowth g := pay.mono (dials.mono fun _ h => h.norm_le.trans (le_abs_self _))
  obtain ⟨p, hp⟩ := (poly_iff_represents (X := CapsuleExposure.Fax.X)).mp pg
  refine ⟨SmTime.trace p, ?_, rate watching dials pay hp ?_, ?_⟩
  · intro t ht
    have pr := (Projects.of_marks (watching.mono fun _ h => h.marks) log.val).congr movie.runs.symm
    refine widen (frame_fee watching pr _ (late_activated ht)) Subset.rfl (le_min le_rfl ?_)
    trop [Weight.OK.lo t, G_late ht]
  · intro t ht
    rw [movie.runs (cavity_activated ht)]
    exact SmTime.trace_at log.val rfl
  intro col d clk
  obtain ⟨e, re, rd, rising⟩ := probe.rise clk
  obtain ⟨_, _, _, _, visit⟩ := Chronicle.record (ok (0, (AmbientField.trend col).2))
    rx (Represents.zero.prod re) (e := fun _ => 0) (j := fun _ => 0) no no
  constructor
  · rintro ⟨t⟩ ht
    have neg : Ev i, t i ∉ test i := holds_not.mpr (mt cavity_mem.mpr ht)
    refine (SmTime.trace_represents_iff.mp visit.vel t).eq_of_eq Represents.zero ?_
    filter_upwards [watching, dials, visit.plays, rising, neg] with i h q l hi ti
    exact (q.compensate h hi l _).2 ti
  · rintro ⟨t⟩ ht
    refine (SmTime.trace_represents_iff.mp visit.vel t).eq_of_eq
      ((MCad.represents_ii Represents.one (cavity_represents ht) rd).smul (SmTime.trace_at hp rfl)) ?_
    filter_upwards [watching, dials, visit.plays, rising, cavity_mem.mp ht] with i h q l hi ti
    exact (q.compensate h hi l _).1 ti

end

public theorem calendar [KernelTheory] [Chamber.SpeedTheory]
    [Chamber.SpeedJetTheory] :
    WStep (Chronicle AmbientField.Clockwise PhysicalCascade.Classic Timed
      Cuts.OK Weight.OK HarmonicTransfer.FarApart) (: Calendar) := by
  filter_upwards
  intros
  exact sitting

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
