module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lights
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Display
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.BoxTheory
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands

/-!
# Producing aperture witnesses; passing them to variations

1. `buildLights`: start from raw information on emitted velocities,
   given by proxies with the correct geometry.
   * Passing to trimmed vorticity only costs a rapid error.
   * Carving out the core amounts to replacing the trimmed source
     by a smoothed version (the source of the emitted velocity).
   * This last has regularity and support control, even at slot
     edges. Can pass directly to a sharp-world interior source.
2. `Glows.add`, `Glows.push`: add outputs and take secant limits.
   On the aperture, the velocity determines its own source via curl;
   for a Blend limit, cut that off to recover the source.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField PhysicalCascade
open scoped FastCol

namespace Lighting

open Metric

/-! ### A compact source for the regularized velocity

For compact solenoidal `J`, put `v = biotSavart r J` (compact solenoidal).
The curl defect `W = J - curl v` is a smooth convolution,
the smooth source for `biotSavart 0 J - v`.
-/

lemma witness [KernelTheory] {J : VF} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hj : ContDiff ℝ 2 J) (hs : Function.support J ⊆ closedBall 0 (R / 64))
    (sol : coordDivergence J = 0) :
    Function.support (newtonErrorOp r J) ⊆ closedBall 0 R ∧
    coordDivergence (newtonErrorOp r J) = 0 ∧
    biotSavart 0 (newtonErrorOp r J) = biotSavart 0 J - biotSavart r J := by
  have j1 : ContDiff ℝ 1 J := hj.of_le (by decide)
  have v2 := contDiff_biotSavart (k := 2) hj (.inl hr)
  have v1 : ContDiff ℝ 1 (biotSavart r J) := v2.of_le (by decide)
  have c1 : ContDiff ℝ 1 (curl (biotSavart r J)) := contDiff_curl v2 (by decide)
  have vs : Function.support (biotSavart r J) ⊆ closedBall 0 R :=
    (supp_biotSavart hr hle hs).trans (closedBall_subset_closedBall (by linarith))
  rw [show newtonErrorOp r J = J - curl (biotSavart r J) by
    rw [curl_biotSavart_pos j1 sol hr, sub_sub_cancel]]
  refine ⟨(Function.support_sub ..).trans (union_subset
    (hs.trans (closedBall_subset_closedBall (by linarith)))
    (curl_op.support_subset isClosed_closedBall vs)), ?_, ?_⟩
  · funext x
    rw [coordDivergence_op.sub_pi (j1.differentiable one_ne_zero x)
      (c1.differentiable one_ne_zero x), sol, coordDivergence_curl v2.contDiffAt, sub_zero]
  · have compact := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall ..) vs
    have jc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hs
    rw [biotSavart_sub j1.continuous c1.continuous
      (.inr ⟨jc, hasCompactSupport_diffOp (hf := compact) curl_op⟩),
      biotSavart_curl v1 (.inr compact), curl_biotSavart_solenoidal v1 compact
        (coordDivergence_biotSavart j1 (.inl hr))]

/-! ### The witness for a donor -/

variable [Scale] [p : Params] [Almanac]

abbrev L := cash 218
abbrev price := big 501

/-- Raw source and compatibility with emitted field. -/
structure Lamp (i : ℕ) (A ε t : ℝ) (F W : VF) : Prop where
  time : t ∈ wakes i
  sol : coordDivergence W = 0
  jets (x k) : JetBoundAt k 2 ((price i)⁻¹) W x (price i * |A|)
  supp : Function.support W ⊆ closedBall 0 (L i)
  tail (x) : D i t x ≤ 0.19 → ‖W x‖ ≤ price i * |ε|
  reads (x) : ‖x‖ ≤ cash 218.5 i → ‖F x - biotSavart 0 W x‖ ≤ price i * |ε|

section
variable [HarmonicTransfer.FarApart]
  {i : ℕ} [Funded i] [Stamped i] {A ε t r : ℝ} {w F : VF} {x : R3}
  (h : Donor i A ε t r w F)
include h

/-- Where trim could differ, we have a tiny tail. -/
lemma shadow (hx : cabin i < ‖x‖) : D i t x ≤ 0.2 := by
  by_contra! hn
  have s := Stamped.d.small h.time (x := x) ((by norm_num : (0.001 : ℝ) ≤ 0.2).trans hn.le)
  exact hx.not_ge (s.trans (by bank))

lemma tail (hx : D i t x ≤ 0.2) : ‖display i w x‖ ≤ Display.K * |ε| := by
  refine Display.bound h.reg.continuous fun y hy => (h.tail y (hy.1.trans (by bank))
    (hy.2.elim (· ▸ hx) (shadow h))).trans (le_abs_self _)

lemma diff (hx : ‖x‖ ≤ 0.4 * L i) : ‖w x - display i w x‖ ≤ |ε| + Display.K * |ε| := by
  rcases le_or_gt ‖x‖ (cabin i) with cx | cx
  · rw [(Display.germ (cx.trans_lt Display.cabin_lt)).self_of_nhds, sub_self, norm_zero]
    pay [Display.one_le]
  · exact (norm_sub_le ..).trans (add_le_add
      ((h.tail x hx (shadow h cx)).trans (le_abs_self _))
      (tail h (shadow h cx)))

variable [KernelTheory]

abbrev backed (i : ℕ) : Prop :=
  Display.K ≤ cash 219 i ∧ newtonC ≤ cash 219 i ∧ boxC ≤ cash 219 i

lemma produce (paid : backed i) : ∃ W, Lamp i A ε t F W := by
  have rad : (big 351 i)⁻¹ ≤ r ∧ r ≤ 1 := by
    rcases h.radius with ⟨rfl, _⟩ | rfl <;> constructor <;> bank
  have pos : 0 < r := lt_of_lt_of_le (by bank) rad.1
  have j := Display.smooth (i := i) (by decide) h.reg
  have leL : r ≤ L i := rad.2.trans (by bank)
  obtain ⟨supp, sol, vel⟩ := witness pos leL j
    (Display.support.trans (closedBall_subset_closedBall (by bank)))
    (Display.sol (h.reg.of_le (by decide)) h.sol)
  have c := j.continuous
  obtain ⟨kd, kn, kb⟩ := paid
  refine ⟨_, h.time, sol, ?_, supp, ?_, ?_⟩
  · intro x k
    have hs := newtonErrorOp_jetNorm c pos x k (fun y _ => Display.bound h.reg.continuous
      (fun z _ => (h.bound z).trans (le_abs_self _)))
    exact (hs.shrink (by bank [rad.1, kn, newtonC_pos])).weaken
      (by bank [kd, kn, Display.one_le])
  · intro x hx
    have guard y (hy : dist y x ≤ 3 * r / 8) : D i t y ≤ 0.2 := by
      have d : ‖y - x‖ ≤ r := (dist_eq_norm y x ▸ hy : ‖y - x‖ ≤ _).trans (by linarith only [pos])
      suffices D i t y ≤ D i t x + 0.01 from this.trans (by linarith only [hx])
      rcases h.radius with ⟨rfl, he⟩ | rfl
      · exact writer_guard h.time he d
      · exact post_guard h.time d
    exact (newtonErrorOp_jetNorm c pos x 0 (fun y hy => tail h (guard y hy))).norm_le.trans
      (by bank [kd, kn, Display.one_le])
  · intro x hx
    have eq : biotSavart 0 (display i w) x = biotSavart (L i) (display i w) x :=
      (Display.aperture (hx.trans (by bank))).self_of_nhds
    rw [h.proxy, vel, Pi.sub_apply, eq]
    change ‖box (L i) r w x - box (L i) r (display i w) x‖ ≤ _
    rw [← Pi.sub_apply, ← BoxTheory.box_sub pos (scalePower_pos _ _) h.reg.continuous c]
    refine (BoxTheory.jet_box pos leL (h.reg.continuous.sub c)
      (fun y hy => diff h ?_) 0).norm_le.trans (by bank [kd, kb, Display.one_le])
    exact (Display.reach (hx.trans (by bank)) hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (scalePower_pos _ _).le)

end

/-! ### Pass the witness to the sharp world -/

section
variable {A ε t : RepresentativeSequence ℝ} {F W : RepresentativeSequence VF}
  (h : Ev i, Lamp i (A i) (ε i) (t i) (F i) (W i))
include h

lemma exact_source (ha : PolyGrowth A) :
    ∃ U : AsymptoticVector3 → AsymptoticVector3, Regular U ∧
      cdiv univ U = 0 ∧ NearlyInternal.Conv.SpatialRepVec W U := by
  obtain ⟨a, ha⟩ := (polyGrowth_scalePower (p.B 501)).mul ha.mag
  have hr : (price⁻¹)⁻¹ ≼ scalePower (- -p.B 501) := by rw [inv_inv, neg_neg]; exact .refl _
  obtain ⟨u, r, -⟩ := FundedJet.descend (CEu 3) (CEu 3) fun X =>
    .of_budget hr ha fun k =>
      h.mono fun i b => ⟨inv_pos.mpr (scalePower_pos ..), b.jets (X i) k⟩
  have s := CEu.toVc_smooth.comp_univ (r.comp_univ CEu.ofVc_smooth)
  refine ⟨_, s.regOn, ?_, s.repOn⟩
  have d : SMRep (fun i => coordDivergence (W i)) (fun x : CEu 3 => cdiv univ u x) :=
    .sum fun j _ => (CEu.toVc_smooth.comp_univ
      (r.cd uniqueDiffOn_univ (SMRepOn.represents_unitVec j))).proj j
  funext x
  obtain ⟨X, hx⟩ := exists_represents (CEu.ofVc x)
  exact (d.repOn trivial hx).eq
    (Represents.zero.congr (h.mono fun i a => (congrFun a.sol _).symm))

open Guard (Shoal Rooms)
variable [HarmonicTransfer.FarApart] [r : Guard.Rooms] [NearlyInternal.ColKernelTheory]
wvariable Guard.Shoal Echo

lemma liftLamp (ha : PolyGrowth A) (he : Rapid ε)
    {τ} (rt : Represents t τ) (ht : τ ∈ Guard.dSpan)
    {f : AsymptoticVector3 → AsymptoticVector3}
      (hf : NearlyInternal.Conv.SpatialRepVec F f) : Sourced τ f := by
  obtain ⟨U, reg, sol, u⟩ := exact_source h ha
  have fee := (polyGrowth_scalePower (p.B 501)).mul_rapid he.mag
  refine ⟨U, ⟨reg, sol, ?_⟩, ?_⟩
  · intro x hn
    have warm : 0.19 ≤ r.d τ x := by
      obtain ⟨X, hX⟩ := VRep.exists_rep x
      have echo := Echo.d rt hX (h.mono fun _ b => b.time)
      by_contra! bad
      have cold := echo.lt (Represents.ofScientific ..) bad
      have hv : VRep (fun i => W i (X i)) (U x) := u trivial hX
      apply hn
      refine (hv.eq_iff VRep.zero).mpr (fee.mono ?_)
      filter_upwards [h, cold] with i b d
      rw [Pi.sub_apply, sub_zero]
      exact (b.tail _ d.le).trans (le_abs_self _)
    have hot : 0 < r.d τ x := lt_of_lt_of_le (by norm_num) warm
    refine ⟨warm, (Shoal.main_small ht hot).trans (by tfast), fun e => ?_⟩
    rw [Shoal.parked ⟨ht.1, e.trans Shoal.parking.1⟩] at hot
    exact (Guard.round_outer (cpowN_pos _) hot).trans (by tfast)
  · intro x hx
    obtain ⟨X, hX⟩ := VRep.exists_rep x
    have cont : Ev i, Continuous (W i) := h.mono fun _ b => continuous_iff_continuousAt.mpr
      fun y => (b.jets y 0).smooth.continuousAt
    have bsx : VRep (fun i => biotSavart 0 (W i) (X i)) (NearlyInternal.cBs U x) :=
      NearlyInternal.cBs_rep u ⟨_, h.mono fun _ b => b.supp⟩ cont trivial hX
    have fx : VRep (fun i => F i (X i)) (f x) := hf trivial hX
    have inside : Ev i, ‖X i‖ < cash 218.5 i :=
      hX.eventually_lt (hx.trans_lt (by tfast))
    refine (fx.eq_iff bsx).mpr (fee.mono ?_)
    filter_upwards [h, inside] with i b d
    exact (b.reads _ d.le).trans (le_abs_self _)

end

variable [KernelTheory] [NearlyInternal.ColKernelTheory] [HarmonicTransfer.FarApart]
wvariable Guard.Shoal Echo Classic

lemma knot {F : RepresentativeSequence VF} {f : AsymptoticVector3 → AsymptoticVector3}
    {t : Hyper ℝ} {A ε : RepresentativeSequence ℝ}
    (ha : PolyGrowth A) (he : Rapid ε)
    (hf : NearlyInternal.Conv.SpatialRepVec F f)
    (hd : Ev i, F i = 0 ∨ ∃ r w, Donor i (A i) (ε i) (t.seq i) r w (F i)) :
    Sourced t.col f := by
  by_cases blank : Ev i, F i = 0
  · refine ⟨0, ⟨.const _, funext (cdiv_const _ _), by simp⟩, ?_⟩
    intro x _
    rw [NearlyInternal.cBs_op.zero]
    obtain ⟨X, hX⟩ := VRep.exists_rep x
    have fx : VRep (fun i => F i (X i)) (f x) := hf trivial hX
    exact fx.eq (VRep.zero.congr (blank.mono fun _ hi => (congrFun hi _).symm))
  push Not at blank
  have paid : Ev i, backed i :=
    (holds_le_scalePower (p.S_pos 219) _).and
      ((holds_le_scalePower (p.S_pos 219) _).and (holds_le_scalePower (p.S_pos 219) _))
  have lit : Ev i, ∃ W, Lamp i (A i) (ε i) (t.seq i) (F i) W := by
    filter_upwards [hd, blank, paid, eventually_funded, Classic.good] with i d n a _ _
    obtain ⟨_, _, h⟩ := d.resolve_left n
    exact produce h a
  obtain ⟨W, h⟩ := holds_exists.mp lit
  obtain ⟨τ, ht, rt⟩ := Represents.capture_Icc
    (Represents.ofScientific ..) Slot.represents_physLast
    (h.mono fun _ b => b.time)
  rw [Hyper.ProjectsTo.col rt]
  exact liftLamp h ha he rt ⟨le_trans (by norm_num [Guard.dStart]) ht.1, ht.2⟩ hf

end Lighting

public theorem buildLights [NearlyInternal.ColKernelTheory] [KernelTheory] :
    WStep (Guard.Shoal Echo Classic HarmonicTransfer.FarApart) (: Lights) := by
  filter_upwards with p
  intros
  constructor
  intro f F A ε hr ha he hd t
  have rt := SmTime.trace_at hr (t := t) t.mk_seq
  refine Lighting.knot (F := fun i => F i (t.seq i)) ha he
    (fun _ _ _ => SolX.evalLift_represents (by decide) rt) ?_
  exact hd.mono fun i h => (h (t.seq i)).imp_left fun e => by rw [e]; rfl

/-! ## Linearity and relative closedness

The velocity tape norm controls the curl across the aperture,
hence controls the witnesses themselves. For Blend outputs,
this lets us manufacture witnesses at limits from the curl.
-/

namespace Glows

open Shade CapsuleExposure Metric

variable [Scale] [Params]

lemma cost t (f : Fax.X) (x) : ‖ccurl univ (field t f) x‖ ≤ ‖f‖ := by
  have lip : LipschitzWith ‖f‖₊ (field t f) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (SolX.evalLift_lip (by decide) (SmTime.trace f t) y z).trans ?_
    exact mul_le_mul_of_nonneg_right ((MCad.norm_apply_le _ t).trans_eq
      (SmTime.norm_trace f)) (norm_nonneg _)
  have c i j : ‖dirDerivWithin univ (asymptoticUnitVec i) (field t f) x j‖ ≤ ‖f‖ := by
    rw [dirDerivWithin, fderivWithin_univ]
    refine (norm_le_pi_norm _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [norm_asymptoticUnitVec, mul_one]
    exact norm_fderiv_le_of_lipschitz _ lip
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [ccurl_apply]
  rw [← dist_eq_norm]
  refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans ?_
  simp [c]

variable [r : Guard.Rooms] [NearlyInternal.ColKernelTheory]

variable {t : Hyper ℝ} {f g : Fax.X}
  {V : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

public lemma add (hf : Glows f) (hg : Glows g) : Glows (f + g) := by
  intro t
  obtain ⟨W, h⟩ := hf t
  obtain ⟨V, k⟩ := hg t
  refine ⟨W + V, ⟨h.reg.add k.reg, ?_,
    (Function.support_add ..).trans (union_subset h.supp k.supp)⟩, ?_⟩
  · funext x
    exact ((h.reg.regAt univ_mem).cdiv_add (k.reg.regAt univ_mem)).trans
      (by simp [h.sol, k.sol])
  · intro x hx
    rw [NearlyInternal.cBs_op.add h.reg k.reg h.bounded k.bounded,
      Pi.add_apply, ← h.view hx, ← k.view hx]
    exact map_add (frame t x) f g

lemma smul (a : 𝓡) (hf : Glows f) : Glows (a • f) := by
  intro t
  obtain ⟨W, h⟩ := hf t
  refine ⟨a • W, ⟨(RegularOn.const _).smul h.reg, ?_,
    fun _ hx => h.supp fun hh => hx (by simp [hh])⟩, ?_⟩
  · funext x
    exact (cdiv_smul_post ..).trans (by simp [h.sol])
  · intro x hx
    rw [NearlyInternal.cBs_op.smul a h.reg h.bounded, Pi.smul_apply, ← h.view hx]
    exact map_smul (frame t x) a f

lemma sub (hf : Glows f) (hg : Glows g) : Glows (f - g) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using add hf (smul (-1) hg)

omit r [NearlyInternal.ColKernelTheory] in
lemma window (hx : ‖x‖ ≤ aperture) : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ aperture :=
  ((IsUltrametricDist.isOpen_closedBall (0 : AsymptoticVector3) (Real.exp_pos _).ne').eventually_mem
    (mem_closedBall_zero_iff.mpr hx)).mono fun _ => mem_closedBall_zero_iff.mp

lemma close (hf : Regular (field t f)) (h : SourceAt t.col (field t g) V)
    (hx : ‖x‖ ≤ aperture) : dist (ccurl univ (field t f) x) (V x) ≤ dist f g := by
  have e : field t g =ᶠ[𝓝 x] NearlyInternal.cBs V := (window hx).mono fun _ => h.view
  have hg := ((NearlyInternal.cBs_op.reg h.reg h.bounded).regAt univ_mem).congr e
  have ec := ccurl_congr e
  rw [NearlyInternal.ccurl_cBs h.reg h.bounded,
    NearlyInternal.cLeray_of_cdiv_zero h.reg h.bounded h.sol] at ec
  rw [dist_eq_norm, dist_eq_norm, ← ec, ← (hf.regAt univ_mem).ccurl_sub hg]
  unfold field
  simp_rw [← map_sub]
  exact cost t (f - g) x

lemma shade (hf : Regular (field t f)) (k : f ∈ closure {g | Glows g})
    (hx : ‖x‖ ≤ aperture) (hn : ccurl univ (field t f) x ≠ 0) :
    x ∈ zone t.col := by
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp k _ (norm_pos_iff.mpr hn)
  obtain ⟨V, h⟩ := hg t
  refine h.supp fun e => ?_
  have := (close hf h hx).trans_lt d
  simp [e] at this

variable [HarmonicTransfer.FarApart]

omit [Scale] r [NearlyInternal.ColKernelTheory] in
lemma gap : Shade.radius < aperture := by tfast

lemma candidate (hf : Regular (field t f)) (k : f ∈ closure {g | Glows g}) :
    ∃ W, Source t.col W ∧ ∀ x, ‖x‖ ≤ aperture → W x = ccurl univ (field t f) x := by
  obtain ⟨χ, m⟩ := exists_ballMask (0 : AsymptoticVector3)
    (show 0 < aperture from Real.exp_pos _)
  let W x := χ x • ccurl univ (field t f) x
  have supp : Function.support W ⊆ zone t.col := by
    intro x hn
    have nc : χ x ≠ 0 := fun e => hn (by simp [W, e])
    exact shade hf k (m.size nc)
      (fun e => hn (by simp [W, e]))
  have eq x (hx : ‖x‖ ≤ aperture) : W x = ccurl univ (field t f) x := by
    by_cases e : ccurl univ (field t f) x = 0
    · simp [W, e]
    · unfold W
      rw [m.one ((shade hf k hx e).2.1.trans_lt gap), one_smul]
  refine ⟨W, ⟨m.reg.smul (hf.ccurl_univ isOpen_univ), ?_, supp⟩, eq⟩
  funext x
  rcases le_or_gt ‖x‖ aperture with hx | hx
  · refine (cdiv_congr ?_).trans (hf.regAt univ_mem).cdiv_ccurl
    exact (window hx).mono eq
  · refine (cdiv_congr ?_).trans (cdiv_const _ (0 : AsymptoticVector3) x)
    exact (continuous_norm.continuousAt.eventually (lt_mem_nhds (gap.trans hx))).mono
      fun y hy => not_ne_iff.mp fun ny => hy.not_ge (supp ny).2.1

lemma closed (hf : AmbientField.Blend f) (k : f ∈ closure {g | Glows g}) : Glows f := by
  intro t
  have reg : Regular (field t f) := hf.reg t
  obtain ⟨W, hW, eq⟩ := candidate reg k
  refine ⟨W, hW, fun {x} hx => ?_⟩
  -- An estimate on the BS discrepancy passes to the limit.
  let S := {g | dist (NearlyInternal.cBs W x) (frame t x g) ≤ aperture ^ (1 : ℝ) * dist f g}
  have cl : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  suffices {g | Glows g} ⊆ S by
    symm
    simpa [S, field] using (show f ∈ S from closure_minimal this cl k)
  intro g hg
  obtain ⟨V, h⟩ := hg t
  change dist (NearlyInternal.cBs W x) (field t g x) ≤ _
  rw [h.view hx, dist_eq_norm, ← Pi.sub_apply, ← NearlyInternal.cBs_op.sub
    hW.reg h.reg hW.bounded h.bounded]
  have s : Function.support (W - V) ⊆ closedBall 0 aperture :=
    ((Function.support_sub ..).trans (union_subset hW.supp h.supp)).trans
      fun _ hy => mem_closedBall_zero_iff.mpr (hy.2.1.trans gap.le)
  refine NearlyInternal.cBs_op.norm (hW.reg.sub h.reg) (Real.exp_pos _) s
    (fun y => ?_) x (.inl (by norm_num))
  change ‖(W - V) y‖ ≤ _
  by_cases e : (W - V) y = 0
  · rw [e, norm_zero]; exact dist_nonneg
  · have hy := mem_closedBall_zero_iff.mp (s e)
    rw [Pi.sub_apply, eq y hy, ← dist_eq_norm]
    exact close reg h hy

open RegularStages AmbientField in
/-- Glowing outputs all through an open domain? Then so are their variations,
provided we also have the smooth price condition `Blend`. -/
public lemma push {A : VS} {F : A ⇝ Fax} {L : ℝ} (hf : F.Reg L)
    (hb : ∀ y, F.Ok y → Blend (F.out y) ∧ Glows (F.out y))
    {y} (hy : F.Ok y) (v : A.X) : Blend (F.push y v) ∧ Glows (F.push y v) := by
  have b := blend_push hf (fun _ h => (hb _ h).1) hy v
  exact ⟨b, closed b (push_closure hf (.id ..) Glows
    (fun _ _ _ p q => smul _ (sub p q)) (fun _ h => (hb _ h).2) hy v)⟩

end Glows

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes
