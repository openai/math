module

public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playback

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Pushforward

/-!
# Geometric estimates via interpolation

We need rather good estimates through two actual time derivatives, not
just time derivatives scaled by the local time-to-end. Also horizontal
derivatives of the normalized frame (and of the strain) have improved
costs. The argument on any region ('panel') with reach r and depth d:

* Interpolate jets: for example once we bound *values* of the normalized
  frame (`fb`), we get the same bound on its jet; a cruder jet bound is
  immediate by spatial differentiation. This uses stability of the panel.
* When d is large, r = 1. Time differentiation is cheap. We may take for
  example the normalized frame of the velocity or acceleration. Similarly
  a horizontal derivative estimate passes along to the time derivative.
* Conversely, at the fine time scales we are at d = 1. Spatial
  differentiation is cheap. Besides the original motion jets, we just need
  actual speed and acceleration.

Any crudeness, e.g. a d loss from taking a spatial derivative on the
normalized coordinates, is used *only* for interpolation.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ReferenceMotion.Estimates

open HarmonicTransfer (FarApart)
open Cadence Ports JoinedLayer BufferedCylinder Material Analysis.AsymptoticField Set Filter
open MovingDomain
open scoped Matrix Matrix.Norms.Elementwise FastCol Topology

local notation "ST" => 𝓡 × AsymptoticVector3

open Metric

section

section Fees

variable [Scale]

/-- Width cone, with temporal and horizontal scales priced at `A`.
There is additional time compression when `r` is small. -/
abbrev fan (r d A : ℝ) := Geo.cone d (r / A) A⁻¹

lemma fan_mono {r d A B} (hr : 0 < r) (hd : 0 < d) (ha : 0 < A) (h : A ≤ B) :
    fan r d B ⊆ fan r d A := fun _ hv =>
  ⟨hv.1.trans (div_le_div_of_nonneg_left hr.le ha h),
    Geo.box_mono hd (inv_anti₀ ha h) hv.2⟩

lemma fan_scale {r d A B} (hr : 0 < r) (hd : 0 < d) {c : 𝓡} (h : ‖c‖ * A⁻¹ ≤ B⁻¹)
    {v} (hv : v ∈ fan r d A) : c • v ∈ fan r d B := by
  constructor
  · rw [Prod.smul_fst, norm_smul]
    refine (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hr.le
  · exact Geo.box_mono hd h (Geo.smul_box _ hv.2)

variable {z : ST} {P : Set ST} {C τ : ℝ}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def SpaceAllowance (P : Set ST) (τ : ℝ) :=
  0 < τ ∧ ∀ v, ‖v‖ ≤ τ → (0, v) ∈ P

lemma space_fee (h : SpaceAllowance P τ) {f : ST → E} (j : JetBound P f z C) (i) :
    JetBound P (Geo.dh i f) z (C / τ) := by
  refine j.dirDerivWithin_of_width _ h.1 fun c hc => ?_
  simpa using h.2 (c • asymptoticUnitVec i) (by rw [norm_smul, hc, norm_asymptoticUnitVec, mul_one])

lemma frame_fee (h : SpaceAllowance P τ) {Y : ST → AsymptoticVector3} (j : JetBound P Y z C) :
    JetBound P (frame Y) z (C / τ) :=
  j.jacobianWithin_slice h.1 h.2

lemma fb_fee (h : SpaceAllowance P τ) {Y : ST → AsymptoticVector3}
    (j : JetBound P Y z C) {d} (hd : 1 ≤ d) :
    JetBound P (Geo.fb Y d) z (C / τ * d) :=
  (frame_fee h j).matMul ((JetBound.const _).mono (Geo.norm_scale_le hd))

lemma fan_space {r d A} (hr : 0 < r) (hd : 1 ≤ d) (ha : 0 < A) :
    SpaceAllowance (fan r d A) (A⁻¹ / d^3) :=
  have dp := one_pos.trans_le hd
  ⟨by positivity, fun _ hv =>
    ⟨by rw [norm_zero]; positivity,
      hv.trans (div_le_self (by positivity) (one_le_pow₀ hd)),
      (norm_le_pi_norm _ 2).trans hv⟩⟩

lemma fan_time {r d A} (hr : 0 < r) (hd : 0 < d) (ha : 0 < A)
    {f : ST → E} (j : JetBound (fan r d A) f z C) :
    JetBound (fan r d A) (MovingDomain.dot f) z (C / (r / A)) :=
  j.dirDerivWithin_left_one (by positivity) fun _ hv => ⟨hv, Geo.zero_box hd (by positivity)⟩

/-- Time derivative gets its full jet estimate from a value estimate. -/
lemma interpolate_time [ModelVectorSpace E E₀] {r d A M} (hr : 0 < r) (hd : 0 < d) (ha : 0 < A)
    {S : Set ST} (ho : IsOpen S) (step : JetStep S (fan r d A))
    {f : ST → E} (hf : RegularOn f S)
    (j : ∀ p ∈ S, JetBound (fan r d A) f p C)
    (value : ∀ p ∈ S, ‖MovingDomain.dot f p‖ ≤ M) :
    ∀ p ∈ S, JetBound (fan r d A) (MovingDomain.dot f) p M :=
  (hf.timeDot ho).interp ho Subset.rfl step (fun p hp => fan_time hr hd ha (j p hp)) value

end Fees

variable [p : Params]

abbrev cost (q : ℚ) := Real.exp (p.B q)
lemma cost_pos (q) : 0 < cost q := Real.exp_pos _

variable [Scale]

abbrev wide (r d : ℝ) := fan r d (cost 293)

structure Basis (r d : ℝ) (Y : ST → AsymptoticVector3) (z : ST) : Prop where
  regime : r = 1 ∨ d = 1
  pos : JetBound (wide r d) Y z (cost 293)
  speed : ‖MovingDomain.dot Y z‖ ≤ cost 293
  acceleration : ‖MovingDomain.dot (MovingDomain.dot Y) z‖ ≤ cost 293
  frame : ‖Geo.fb Y d z‖ ≤ cost 280.5
  horizontal (i : Fin 3) (hi : i ≠ 2) : ‖Geo.dh i (Geo.fb Y d) z‖ ≤ cost 293 / d

structure Panel (r d : ℝ) (Y : ST → AsymptoticVector3) (S : Set ST) : Prop where
  rp : 0 < r
  deep : 1 ≤ d
  region : IsOpen S
  step : JetStep S (wide r d)
  reg : RegularOn Y S
  det : ∀ z ∈ S, (frame Y z).det = 1
  raw : ∀ z ∈ S, Basis r d Y z

omit p in
lemma dot_fb {Y : ST → AsymptoticVector3} {z d} (h : RegularAt Y z) :
    MovingDomain.dot (Geo.fb Y d) =ᶠ[𝓝 z] Geo.fb (MovingDomain.dot Y) d :=
  h.eventually.mono fun _ g => Geo.dirDerivWithin_fb g _ _

namespace Panel

variable {r d : ℝ} {Y : ST → AsymptoticVector3} {S : Set ST} {z : ST}
  (h : Panel r d Y S)
include h

lemma dp : 0 < d := one_pos.trans_le h.deep

lemma space : SpaceAllowance (wide r d) ((cost 293)⁻¹ / d^3) :=
  fan_space h.rp h.deep (cost_pos 293)

lemma pos (hz : z ∈ S) : JetBound (wide r d) Y z (cost 293) :=
  (h.raw _ hz).pos

lemma speed (hz : z ∈ S) : JetBound (wide r d) (MovingDomain.dot Y) z (cost 293) :=
  interpolate_time h.rp h.dp (cost_pos _) h.region h.step h.reg (fun _ => h.pos)
    (fun _ hu => (h.raw _ hu).speed) _ hz

lemma accel (hz : z ∈ S) : JetBound (wide r d) (MovingDomain.dot (MovingDomain.dot Y)) z (cost 293) :=
  interpolate_time h.rp h.dp (cost_pos _) h.region h.step (h.reg.timeDot h.region)
    (fun _ => h.speed) (fun _ hu => (h.raw _ hu).acceleration) _ hz

lemma reg_fb : RegularOn (Geo.fb Y d) S := Geo.reg_fb h.reg h.region d

lemma frame_jet (hz : z ∈ S) :
    JetBound (wide r d) (Geo.fb Y d) z (cost 280.5) :=
  h.reg_fb.interp h.region Subset.rfl h.step (fun _ hu => fb_fee h.space (h.pos hu) h.deep)
    (fun _ hu => (h.raw _ hu).frame) _ hz

lemma horizontal_frame (hz : z ∈ S) {i : Fin 3} (hi : i ≠ 2) :
    JetBound (wide r d) (Geo.dh i (Geo.fb Y d)) z (cost 293 / d) :=
  (h.reg_fb.cds_univ h.region [(0, asymptoticUnitVec i)]).interp h.region Subset.rfl h.step
    (fun _ hu => space_fee h.space (h.frame_jet hu) i)
    (fun _ hu => (h.raw _ hu).horizontal i hi) _ hz

variable [FarApart]

lemma speed_frame (hz : z ∈ S) :
    JetBound (wide r d) (Geo.fb (MovingDomain.dot Y) d) z (cost 293.1) := by
  rcases (h.raw _ hz).regime with e | e
  · refine ((fan_time h.rp h.dp (cost_pos _) (h.frame_jet hz)).congr
      (dot_fb (h.pos hz).reg).symm).mono ?_
    rw [e]; tfast
  · exact (fb_fee h.space (h.speed hz) h.deep).mono (by rw [e]; tfast)

lemma accel_frame (hz : z ∈ S) :
    JetBound (wide r d) (Geo.fb (MovingDomain.dot (MovingDomain.dot Y)) d) z (cost 293.2) := by
  rcases (h.raw _ hz).regime with e | e
  · refine ((fan_time h.rp h.dp (cost_pos _) (h.speed_frame hz)).congr
      (dot_fb (h.speed hz).reg).symm).mono ?_
    rw [e]; tfast
  · exact (fb_fee h.space (h.accel hz) h.deep).mono (by rw [e]; tfast)

lemma horizontal_speed (hz : z ∈ S) {i : Fin 3} (hi : i ≠ 2) :
    ‖Geo.dh i (Geo.fb (MovingDomain.dot Y) d) z‖ ≤ cost 293.2 / d := by
  rcases (h.raw _ hz).regime with e | e
  · have j := (fan_time h.rp h.dp (cost_pos _) (h.horizontal_frame hz hi)).norm
    unfold MovingDomain.dot Geo.dh at j
    rw [(h.frame_jet hz).reg.dirDerivWithin_comm,
      dirDerivWithin_congr_near (dot_fb (h.pos hz).reg)] at j
    exact j.trans (by rw [e]; trop [h.dp])
  · exact (space_fee h.space (h.speed_frame hz) i).norm.trans (by rw [e]; tfast)

/-! ## The strain, in normalized coordinates

There is now a simple algebraic formula in jets we have priced:
the strain is frame-of-speed times frame-inverse (adjugate).
For derivative estimates just differentiate the formula with the inverse matrix.
-/

omit [FarApart] in
lemma fb_det (hz : z ∈ S) : (Geo.fb Y d z).det = 1 :=
  (Geo.det_bar ..).trans (h.det _ hz)

lemma strain_jet (hz : z ∈ S) :
    JetBound (wide r d) (Geo.strain Y) z (cost 293.5) := by
  refine ((h.speed_frame hz).matMul (h.frame_jet hz).adjugate).mono (by tfast) |>.congr ?_
  exact eventually_of_mem (h.region.mem_nhds hz) fun u hu => by
    rw [Geo.strain_eq _ d, inv_of_det_one (h.fb_det hu)]

open scoped MatRules in
private lemma test (hz : z ∈ S) (v : ST)
    (j : ‖dirDerivWithin univ v (Geo.fb Y d) z‖ ≤ cost 293.2)
    (k : ‖dirDerivWithin univ v (Geo.fb (MovingDomain.dot Y) d) z‖ ≤ cost 293.2) :
    ‖dirDerivWithin univ v (Geo.strain Y) z‖ ≤ cost 293.5 := by
  have F := h.frame_jet hz
  have V := h.speed_frame hz
  have det := h.fb_det hz
  have ne := ne_zero_of_eq_one det
  rw [funext (Geo.strain_eq Y d), V.reg.cdr.dirDerivWithin_matMul
    (F.reg.cdr.matInv ne), F.reg.cdr.dirDerivWithin_matInv ne,
    inv_of_det_one det]
  trop [F.norm, V.norm, j, k]

lemma horizontal_strain (hz : z ∈ S) {i : Fin 3} (hi : i ≠ 2) :
    ‖Geo.dh i (Geo.strain Y) z‖ ≤ cost 293.5 / d := by
  rw [le_div_iff₀' h.dp, ← Geo.norm_rod h.dp, ← norm_smul, Geo.dh, ← dirDerivWithin_smul_dir]
  apply h.test hz
  · rw [dirDerivWithin_smul_dir, norm_smul, Geo.norm_rod h.dp]
    exact ((le_div_iff₀' h.dp).mp (h.horizontal_frame hz hi).norm).trans (by tfast)
  · rw [dirDerivWithin_smul_dir, norm_smul, Geo.norm_rod h.dp]
    exact (le_div_iff₀' h.dp).mp (h.horizontal_speed hz hi)

lemma dot_strain (hz : z ∈ S) :
    JetBound (wide r d) (MovingDomain.dot (Geo.strain Y)) z (cost 293.5) := by
  have reg := Geo.reg_strain h.reg h.region (fun _ hu => by rw [h.det _ hu]; exact one_ne_zero)
  refine interpolate_time h.rp h.dp (cost_pos _) h.region h.step reg
    (fun _ => h.strain_jet) (fun u hu => h.test hu (1, 0) ?_ ?_) _ hz
  · rw [Geo.dirDerivWithin_fb (h.pos hu).reg]
    exact (h.speed_frame hu).norm.trans (by tfast)
  · rw [Geo.dirDerivWithin_fb (h.speed hu).reg]
    exact (h.accel_frame hu).norm

end Panel

end

/-!
## The data for interpolation

The pointwise motion estimates come from two sources:
* through parking, the launch-stage bounds;
* from parking on, straight-label budgets of Paper II with remaining
  depth one. For acceleration, as well as the time derivative of the
  credit (first variation velocity), it matters that we have actual
  Eulerian one-derivative estimates as well.
-/

section

variable [Scale]

open Matrix in
lemma bar_column {d : ℝ} (hd : 0 < d) (M : AsymptoticMatrix3) (j) :
    ‖Geo.bar d M *ᵥ asymptoticUnitVec j‖ = ‖M *ᵥ asymptoticUnitVec j‖ / fee d j := by
  rw [mulVec_asymptoticUnitVec, mulVec_asymptoticUnitVec]
  let v := ![Geo.rod d, Geo.rod d, ((Geo.rod d)^2)⁻¹]
  have c : (Geo.bar d M)ᵀ j = v j • Mᵀ j := by
    ext i
    change (M * diagonal v) i j = v j * M i j
    rw [mul_diagonal, mul_comm]
  rw [c, norm_smul]
  fin_cases j <;> simp [v, fee, Geo.norm_rod hd, div_eq_mul_inv, mul_comm]

lemma bar_le {d} (hd : 0 < d) {M : AsymptoticMatrix3} {C : ℝ} :
    ‖Geo.bar d M‖ ≤ C ↔ ∀ i, ‖M *ᵥ asymptoticUnitVec i‖ ≤ C * fee d i := by
  rw [norm_matrix_le_iff_asymptoticUnitVec]
  exact forall_congr' fun i => by rw [bar_column hd, div_le_iff₀ (LaunchLabels.fee_pos hd i)]

variable [p : Params]

abbrev lump (d : ℝ) := cost 293 * d ^ 1000000

structure Ticket (r d : ℝ) (P : Playhead) (z : ST) : Prop where
  motion : Basis r d P.y z
  credit : JetBound (wide r d) P.credit z (lump d)
  rate : ‖MovingDomain.dot P.credit z‖ ≤ lump d

section Winding

variable {d : ℝ} {P : Playhead} {z : ST} (hd : 0 < d) (h : P.Ready d z)
include hd h

lemma stage_fb : ‖Geo.fb P.y d z‖ ≤ small :=
  (bar_le hd).mpr h.cols

lemma winding [FarApart] : Ticket 1 d P z := by
  have sub : wide 1 d ⊆ Geo.cone d small⁻¹ rough⁻¹ :=
    fun _ hv => ⟨hv.1.trans (by tfast), Geo.box_mono hd (by tfast) hv.2⟩
  have rule : ∀ u, ‖u‖ ≤ small⁻¹ → (u, 0) ∈ Geo.cone d small⁻¹ rough⁻¹ :=
    fun _ hu => ⟨hu, Geo.zero_box hd (by tfast)⟩
  have w : 0 < small⁻¹ := by tfast
  have vel := h.y_jet.dirDerivWithin_left_one w rule
  have many := (pow_pos hd 1000000).le
  refine {
    motion := {
      regime := Or.inl rfl
      pos := (h.y_jet.mono_set sub).mono (by tfast)
      speed := vel.norm.trans (by tfast)
      acceleration := (vel.dirDerivWithin_left_one w rule).norm.trans (by tfast)
      frame := (stage_fb hd h).trans (by tfast)
      horizontal := ?_ }
    credit := (h.credit_jet.mono_set sub).mono (mul_le_mul_of_nonneg_right (by tfast) many)
    rate := (h.credit_jet.dirDerivWithin_left_one w rule).norm.trans ?_
  }
  · intro i hi
    rw [Geo.dh, Geo.dirDerivWithin_fb h.y_jet.reg]
    refine le_trans ((bar_le hd).mpr ?_)
      (div_le_div_of_nonneg_right (show rough ≤ cost 293 by tfast) hd.le)
    intro j
    have a := h.transverse hi j
    change ‖dirDerivWithin univ _ (fun u => frame P.y u *ᵥ asymptoticUnitVec j) z‖ ≤ _ at a
    rw [h.y_jet.reg.frame.dirDerivWithin_mulVec_const, dirDerivWithin_frame h.y_jet.reg] at a
    exact a
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by tfast) many

end Winding

/-! ### From parking on -/

variable {t : 𝓡} {x : AsymptoticVector3}

section
variable [FarApart]

private abbrev units (t : 𝓡) : Set ST :=
  closedBall 0 (spanWidth t / fieldCost) ×ˢ closedBall 0 fieldCost⁻¹

private lemma time_allowance (ht : t ∈ hours) :
    reach t / cost 291 ≤ spanWidth t / fieldCost := by
  unfold spanWidth
  trop [reach_mul_rapid ht, reach_pos t, reach_le_one ht, Slot.rapid_pos t]

private lemma units_sub (ht : t ∈ hours) :
    wide (reach t) 1 ⊆ units t := fun _ hv =>
  ⟨mem_closedBall_zero_iff.mpr (hv.1.trans (le_trans (by trop [reach_pos t]) (time_allowance ht))),
    mem_closedBall_zero_iff.mpr (hv.2.1.trans (by tfast))⟩

private lemma units_space (t) : SpaceAllowance (units t) fieldCost⁻¹ :=
  ⟨by tfast, fun _ h =>
    ⟨mem_closedBall_zero_iff.mpr (by rw [norm_zero]; unfold spanWidth fieldCost; positivity),
      mem_closedBall_zero_iff.mpr h⟩⟩

variable {Y Z : ST → AsymptoticVector3}

private lemma map (ht : t ∈ hours)
    (j : JetBound (units t) Y (t, x) fieldCost) :
    PositiveOrderJetBound (wide (reach t) 1) (along Y) (t, x) (units t) := by
  refine PositiveOrderJetBound.prod (PositiveOrderJetBound.of_clm
    (.fst 𝓡 𝓡 AsymptoticVector3) ?_ (fun _ h => (units_sub ht h).1)) ?_
  · simp only [mem_closedBall_zero_iff, norm_zero]
    unfold spanWidth fieldCost; positivity
  have shrink : ∀ v ∈ wide (reach t) 1, Geo.rod (cost 291) • v ∈ units t := by
    intro v hv
    constructor
    · rw [Prod.smul_fst, mem_closedBall_zero_iff, norm_smul, Geo.norm_rod (cost_pos _)]
      exact le_trans (by trop [hv.1, reach_pos t]) (time_allowance ht)
    · rw [Prod.smul_snd, mem_closedBall_zero_iff, norm_smul, Geo.norm_rod (cost_pos _)]
      trop [hv.2.1]
  have g := j.toOffset.shrink (Geo.rod_ne _) (units_sub ht) shrink
  rw [Geo.norm_rod (cost_pos _)] at g
  exact g.toMap.mono fun _ h => mem_closedBall_zero_iff.mpr (le_trans h (by tfast))

private lemma along_rate
    (j : Bill fieldCost (spanWidth t) Y t x)
    (k : Bill fieldCost (spanWidth t) Z t (Y (t, x))) :
    ‖MovingDomain.dot (fun u => Z (along Y u)) (t, x)‖ ≤ cost 293 := by
  have d : ‖MovingDomain.dot Y (t, x)‖ ≤ fieldCost := j.lip.norm
  have e : ‖MovingDomain.dot Z (along Y (t, x))‖ ≤ fieldCost := k.lip.norm
  rw [dot_comp k.jet.reg j.jet.reg]
  exact um_add
    (e.trans (by tfast)) ((norm_mulVec_le_of_le (frame_fee (units_space t) k.jet).norm d).trans
    (by tfast))

private lemma along_accel {V : ST → AsymptoticVector3}
    (j : Bill fieldCost (spanWidth t) Y t x)
    (v : Bill fieldCost (spanWidth t) V t (Y (t, x)))
    (b : Bill fieldCost (spanWidth t) Z t (Y (t, x)))
    (e : MovingDomain.dot Y =ᶠ[𝓝 (t, x)] fun u => V (along Y u) + Z (along Y u)) :
    ‖MovingDomain.dot (MovingDomain.dot Y) (t, x)‖ ≤ cost 293 := by
  have rv := v.jet.reg.comp (f := along Y) (p := (t, x)) j.jet.reg.along
  have rb := b.jet.reg.comp (f := along Y) (p := (t, x)) j.jet.reg.along
  rw [dot_congr e, MovingDomain.dot, rv.cdr.dirDerivWithin_add rb.cdr]
  exact um_add (along_rate j v) (along_rate j b)

end

/-! ### Common portions -/

open Plate

wvariable Days

lemma last_common (ht : t ∈ hours) (hp : Day.park ≤ t) : t ∈ common t1.m :=
  (Days.card le_rfl).common_after ht hp

wvariable Depth₁

lemma depth_after {i} (hi : i ≤ t1.m) (ht : t ∈ hours) (hp : Day.park ≤ t) :
    d₁ i t = 1 :=
  shallow hi (last_common ht hp).2

wvariable FarApart FarmLaw OnScreen

lemma after {i} (hi : i ≤ t1.m) (ht : t ∈ hours) (hp : Day.park ≤ t) (hx : x ∈ work) :
    Ticket (reach t) (d₁ i t) (play i) (t, x) := by
  rw [depth_after hi ht hp]
  have hc := Days.nest hi le_rfl (last_common ht hp)
  have a := FarmLaw.late t ⟨Days.day hi hc, .inl hp⟩
  have nh := (Days.card hi).common_open.isOpen.mem_nhds hc
  have near := prod_mem_nhds nh (Week.farm_region.isOpen.mem_nhds hx)
  have e : y i =ᶠ[𝓝 (t, x)] Farm.Y :=
    eventually_of_mem near fun _ hz => Week.farm_common hi hz.1 hz.2
  have g : (play i).credit =ᶠ[𝓝 (t, x)] (fun z => Function.uncurry Page.layer.b1 (along Farm.Y z)) :=
    eventually_of_mem near fun _ hz => (Week.today_common hi hz.1).credit hz.2
  have j := a.motion x hx
  have jy := j.jet.congr e
  have fb := fb_fee (units_space t) jy (le_refl 1)
  have k := a.b1 (Farm.Y (t, x))
  refine {
    motion := {
      regime := Or.inr rfl
      pos := (jy.mono_set (units_sub ht)).mono (by tfast)
      speed := ?_
      acceleration := ?_
      frame := fb.norm.trans (by tfast)
      horizontal i _ := (space_fee (units_space t) fb i).norm.trans (by tfast) }
    credit := ((k.jet.comp (f := along Farm.Y) (x := (t, x))
      (map ht j.jet)).congr g).mono (by rw [lump, one_pow]; tfast)
    rate := ?_
  }
  · rw [dot_congr e]
    exact j.lip.norm.trans (by tfast)
  · rw [dot_congr ((eventually_eventually_nhds.mpr e).mono fun _ => dot_congr)]
    refine along_accel j (a.ambient _ hx) (a.b _) ?_
    filter_upwards [near] with u hu
    exact (FarmLaw.motion.speed _ (Days.day hi hu.1) _ hu.2).trans (by
      rw [Stress.Raw.vel, one_smul]; rfl)
  · rw [dot_congr g, lump, one_pow, mul_one]
    exact along_rate j k

wvariable Calendar

lemma ticket {i} (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ work) :
    Ticket (reach t) (d₁ i t) (play i) (t, x) := by
  rcases le_total Day.park t with hp | hp
  · exact after hi ht.1 hp hx
  have fr : t ∈ front := Or.inl hp
  have lo : 1 ≤ ‖Slot.last - t‖ := by
    rw [show (1 : ℝ) = ‖(1 : 𝓡) - 0.31‖ by norm_num]
    exact norm_mono (by norm_num)
      (sub_le_sub Slot.one_lt_last.le (front_lt fr).le)
  rw [norm_sub_rev] at lo
  rw [le_antisymm (reach_le_one ht.1) (lo.trans (norm_sub_le_reach _))]
  exact winding (one_pos.trans_le (Depth₁.line.one_le hi t))
    ((OnScreen.front.each hi).ready t ⟨ht.2, fr⟩ x (work_disk hx))

end

/-!
## Apply panel estimates

This file pays the geometric prices, except for matters specific
to the string length and the sharper initial estimates.
-/

section

variable [Scale]

variable [p : Params]

lemma wide_stable {d r} (hr : 0 < r) (hd : 0 < d) {c : 𝓡} (hc : ‖c‖ ≤ 1) {u}
    (hu : u ∈ wide r d) : c • u ∈ wide r d :=
  fan_scale hr hd (mul_le_of_le_one_left (inv_nonneg.mpr (cost_pos _).le) hc) hu

open Plate

lemma cone_sub [FarApart] (t : 𝓡) {d} (hd : 0 < d) : cone t d ⊆ wide (reach t) d :=
  fan_mono (reach_pos _) hd (cost_pos _) (by tfast)

omit p in
lemma skew_bound [Day] [Hall] [Farm] [Plate] {i S} (g : Turn i S) {z} (hz : z ∈ S)
    {B d} (hd : 0 < d) (hb : ‖Geo.fb (y i) d z‖ ≤ B) :
    ‖Geo.skew (y i) z‖ ≤ B * (‖spin z.2‖ / d) := by
  obtain ⟨e, h⟩ := g.skew z hz
  change ‖(strainY (y i) z)ᵀ - strainY (y i) z‖ ≤ _
  rw [← h, e]
  apply Geo.bar_mulVec_box hd hb
  refine ⟨le_rfl, ?_⟩
  have v : spin z.2 2 = 0 := by simp [spin]
  rw [v, norm_zero]
  positivity

variable {a : ℝ} {i : ℕ} {t : 𝓡} {x : AsymptoticVector3}

section
variable [Farm]

def block (t : 𝓡) (a : ℝ) : Set ST :=
  closedBall t (reach t / cost 293) ×ˢ yard a

lemma center (hx : x ∈ yard a) : (t, x) ∈ block t a :=
  ⟨mem_closedBall_self (div_pos (reach_pos t) (cost_pos _)).le, hx⟩

wvariable YardLaws

lemma region (t) (a) : IsOpen (block t a) :=
  (IsUltrametricDist.isOpen_closedBall t (div_pos (reach_pos t) (cost_pos _)).ne').prod
    (YardLaws.region a).isOpen

wvariable FarApart

lemma shift {z} (hz : z ∈ block t a) {d u} (hu : u ∈ wide (reach t) d) :
    z + u ∈ block t a := by
  constructor
  · refine (IsUltrametricDist.dist_triangle_max _ z.1 t).trans (max_le ?_ hz.1)
    simpa [dist_eq_norm] using hu.1
  · exact YardLaws.add hz.2 (hu.2.1.trans (by tfast))

lemma step (t a) {d} (hd : 0 < d) :
    JetStep (block t a) (wide (reach t) d) :=
  JetThick.step fun _ hz _ hu _ hc => shift hz (wide_stable (reach_pos _) hd hc.le hu)

end

section
wvariable Turns YardLaws

lemma place (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) :
    Place (yard a) (freeze (y i) t) :=
  ((Turns.screen hi).move.place t).mono (YardLaws.region a)
    fun _ hx => ⟨ht, yard_band ha hx⟩

end

wvariable Depth₁

lemma deep_pos (hi : i ≤ t1.m) (t) : 0 < d₁ i t :=
  one_pos.trans_le (Depth₁.line.one_le hi _)

wvariable Calendar FarApart

lemma zone (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    {s} (hs : s ∈ closedBall t (reach t / cost 293)) :
    s ∈ (LaunchDepth.Track.screen t1) i ∧ reach s = reach t ∧ d₁ i s = d₁ i t := by
  rw [mem_closedBall, dist_eq_norm] at hs
  obtain ⟨m, e, v⟩ := Week.zone_band ht (Calendar.one.margin hi ht.2) hs
  exact ⟨m, e, Depth₁.line.nearby hi v⟩

wvariable Farm

lemma block_sub (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) :
    block t a ⊆ (LaunchDepth.Track.screen t1) i ×ˢ work :=
  prod_mono (fun _ hs => (zone hi ht hs).1) (yard_band ha)

wvariable Days FarmLaw OnScreen

lemma panel_ticket (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9)
    {z} (hz : z ∈ block t a) :
    Ticket (reach t) (d₁ i t) (play i) z := by
  obtain ⟨m, e, g⟩ := zone hi ht hz.1
  rw [← e, ← g]
  exact ticket hi m (yard_band ha hz.2)

wvariable Turns YardLaws

lemma panel (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) :
    Panel (reach t) (d₁ i t) (y i) (block t a) where
  rp := reach_pos t
  deep := Depth₁.line.one_le hi t
  region := region t a
  step := step t a (deep_pos hi t)
  reg := (OnScreen.steps hi).reg.mono (block_sub hi ht ha)
  det _ hz := (Turns.screen hi).move.vol _ (block_sub hi ht ha hz)
  raw _ hz := (panel_ticket hi ht ha hz).motion

lemma credit [NearlyInternal.ColKernelTheory]
    (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) (hx : x ∈ yard a) :
    Playhead.Duo (d₁ i t) (play i).credit (t, x) (coarse (d₁ i t)) := by
  have m := panel hi ht ha
  have reg : RegularOn (play i).credit (block t a) :=
    (OnScreen.steps hi).evolve.reg_b1.comp (f := along (y i)) m.reg.along
      (fun _ hz => ⟨⟨(zone hi ht hz.1).1, mem_ball_self (Real.exp_pos _)⟩, trivial⟩)
  have v := interpolate_time m.rp m.dp (cost_pos _) m.region m.step reg
    (fun _ hz => (panel_ticket hi ht ha hz).credit)
    (fun _ hz => (panel_ticket hi ht ha hz).rate) _ (center hx)
  have sub := cone_sub t m.dp
  have pay : lump (d₁ i t) ≤ coarse (d₁ i t) :=
    mul_le_mul (by tfast) (pow_le_pow_right₀ m.deep (by decide))
      (pow_nonneg m.dp.le _) (Real.exp_pos _).le
  exact ⟨((panel_ticket hi ht ha (center hx)).credit.mono_set sub).mono pay,
    (v.mono_set sub).mono pay⟩

/-! ### Room

Yard levels have a sharp enough margin. The inverse *unscaled* frame
costs only one depth (not e.g. four) for transferring this. This also
lets us pay for velocity pairs easily after unwinding, from the strain.
-/

lemma inverse (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (ha : a < 9) (hx : x ∈ yard a) :
    ‖(frame (y i) (t, x))⁻¹‖ ≤ d₁ i t * cost 280.5 ^ 2 := by
  have m := panel hi ht ha
  exact Geo.norm_inv_of_bar m.deep (Geo.inv_sq_le (m.fb_det (center hx)) (m.raw _ (center hx)).frame)

variable [Geo.CollarTheory]

lemma margin (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) :
    Geo.Margin (seen i t a)
      (Real.exp (-p.B 281) / (d₁ i t * cost 280.5 ^ 2)) :=
  Geo.CollarTheory.physical (Real.exp_pos _)
    (mul_pos (deep_pos hi t) (pow_pos (cost_pos _) _))
    (A := 1) (by simp) (place hi ht ha).toIsChange
    (fun _ hx _ h => YardLaws.stable hx (by simpa using h.le))
    (fun x hx => by rw [one_mul]; exact inverse hi ht ha hx)

lemma room : Plate.Room where
  buffer {_ t _} hi ht ha _ hx := (closedBall_subset_ball (by trop [deep_pos hi t])).trans
    (margin hi ht ha _ hx)
  keep {_ t _} hi ht ha _ := Geo.CollarTheory.keep
    (by trop [deep_pos hi t]) (by trop [deep_pos hi t]) (place hi ht ha).toIsChange
    (margin hi ht ha)

lemma pair (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) :
    Geo.PairBound (yard a) (freeze (y i) t) (freeze (MovingDomain.dot (y i)) t) price := by
  intro x hx z hz
  rcases le_total t Day.park with hp | hp
  · exact ((OnScreen.front.each hi).pair t ⟨ht.2, Or.inl hp⟩
      x (work_disk (yard_band ha hx)) z (work_disk (yard_band ha hz))).trans
        (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
  have m := panel hi ht ha
  have room := margin hi ht ha _ (mem_image_of_mem _ hx)
  rw [depth_after hi ht.1 hp, one_mul] at room
  rcases lt_or_ge ‖y i (t, x) - y i (t, z)‖ (Real.exp (-p.B 281) / cost 280.5 ^ 2) with near | far
  · exact Geo.CollarTheory.near (Real.exp_pos _).le (place hi ht ha).toIsChange
      (((m.reg.timeDot m.region).freeze t).mono (fun _ hu => center hu))
      (fun _ hu => (m.strain_jet (center hu)).norm.trans (by tfast)) hx hz room near
  · apply (um_sub (m.speed (center hx)).norm (m.speed (center hz)).norm).trans
    exact le_trans (by tfast) (mul_le_mul_of_nonneg_left far (Real.exp_pos _).le)

/-! ### Slice -/

lemma slice (spin_small : ∀ x, ‖spin x‖ ≤ 1)
    (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) :
    Geo.Hero (y i) (yard a) t (d₁ i t) price (rate t) width ∧
    Geo.HeroFine (y i) (yard a) t (d₁ i t) price := by
  have m := panel hi ht ha
  have f := cone_sub t m.dp
  refine ⟨{
    margin := fun _ hx _ hy => YardLaws.stable hx
      ((lt_of_eq_of_lt (dist_eq_norm ..).symm hy).le.trans (by tfast))
    place := place hi ht ha
    position _ hx := ((m.pos (center hx)).mono_set f).mono (by tfast)
    velocity _ hx := ((m.speed (center hx)).mono_set f).mono (by tfast)
    accel _ hx := ((m.accel (center hx)).mono_set f).mono (by tfast)
    grad _ hx := ((m.strain_jet (center hx)).mono_set f).mono (by tfast)
    dotGrad _ hx := ((m.dot_strain (center hx)).mono_set f).mono (by tfast)
    frame _ hx := ((m.frame_jet (center hx)).mono_set f).mono (by tfast)
    lip := pair hi ht ha
    curl := ?_
  }, {
    hFrame _ hj _ hx := ((m.horizontal_frame (center hx) hj).norm.trans (by trop [m.dp]))
    hGrad _ hj _ hx := (m.horizontal_strain (center hx) hj).trans (by trop [m.dp]) }⟩
  intro x hx
  exact (skew_bound (Turns.screen hi) ⟨ht, yard_band ha hx⟩ m.dp (m.raw _ (center hx)).frame).trans
    (by trop [spin_small x, m.dp])

end

end PressureFeedback.ReferenceMotion.Estimates

end

end OAI.MathematicalPhysics.NavierStokes
