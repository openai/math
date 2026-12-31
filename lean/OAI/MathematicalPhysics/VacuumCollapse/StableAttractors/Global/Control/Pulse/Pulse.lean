-- Paper V (rank ≥ 2 per time).
module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Refine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Pulse.Layer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Profiles for localized variations

Second half of the WKB pulse construction in [V] R6; see
`Layer` for the expansions and defect recurrences. We solve them
through two corrections of the leading ansatz, locally uniformly across
the seam with a Banach parameter, then tile and assemble.

Outline of one step (`Ready.next`):

* Add a layer on the slice. At its leading order, solve a constraint
  symbol equation to cancel the current principal defect.
* Launch a wave layer, using a two-phase ansatz. Choose initial
  amplitudes to match the displacement from the slice data layer
  and cancel the principal velocity mismatch.
* Propagate each amplitude by transport to cancel the current
  principal wave defect.

This improves all three defects (constraint, velocity, wave)
by one order in r; displacement matching stays exact.

Roadmap:

* `blueprint` produces periodic packets, from suitable optical
  phases (`Null`) and a polarization hypothesis at the seam (`Kick`).
* `optics` produces the phases.
* `kick` gives the polarization.
* `steering` combines these with `Refine` to obtain true variations on
  a uniform observation neighborhood.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Pulse

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions Extensions
open scoped TensRing
open scoped _root_.ContDiff
open Correction Torus ER Wave Set _root_.Filter Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {t : ℝ} {c : X 3 → ℝ}

/-! ## Phase criterion -/

private theorem dgrad {d : ℕ} (f : X d → ℝ) (x v) :
    fderiv ℝ f x v = gradCov f x ⬝ᵥ v := by
  rw [fderiv_eq_sum, dotProduct_comm]; rfl

/-- A nondegenerate solution of one branch of the eikonal equation (pointwise). -/
structure Null (q : WP) (e : Bool) (f : X 4 → ℝ) (y : X 4) : Prop where
  good : q.Good
  diff : DifferentiableAt ℝ f y
  grad : ∃ ξ, ξ ≠ 0 ∧ gradCov f y = cov q e ξ

theorem cov_flip (q ξ) : cov q false (-ξ) = -cov q true ξ := by
  have h : root q false (-ξ) = _ := root_neg q true ξ
  rw [cov, cov, h, X.cons_neg]

theorem cov_dot (q e ξ) (v : X 4) :
    cov q e ξ ⬝ᵥ v = ξ ⬝ᵥ v.tail - root q e ξ * v 0 := by
  rw [X.dot_tail, cov, X.tail_cons, X.cons_zero, neg_mul, neg_add_eq_sub]

namespace Null
variable {G : X 4 → Mat 4} {f : X 4 → ℝ} {q : WP} {y : X 4} {e : Bool}

theorem eikonal (h : Null q e f y) :
    q.ell.bil (gradCov f y) (gradCov f y) = 0 := by
  obtain ⟨ξ, _, hx⟩ := h.grad
  rw [hx]
  exact h.good.null ..

theorem up (ht : Temporal (G y)) (h : Null (wpOf (G y)) false f y) : Rising G f y := by
  obtain ⟨ξ, hξ, hx⟩ := h.grad
  refine ⟨h.diff, ?_, ?_⟩ <;> simp only [dgrad, hx, cov_dot]
  · exact fun _ hv => sub_nonneg.mpr (h.good.root_le (ht.wpOf_future.mpr hv.future) ξ).1
  · exact fun _ hv => sub_pos.mpr (h.good.root_strict (ht.wpOf_timelike.mpr hv) hξ).1

theorem down (ht : Temporal (G y)) (h : Null (wpOf (G y)) true f y) :
    Rising G (fun x => -f x) y := by
  obtain ⟨ξ, hξ, hx⟩ := h.grad
  apply up ht
  refine ⟨h.good, h.diff.neg, -ξ, neg_ne_zero.mpr hξ, ?_⟩
  rw [cov_flip, ← hx]
  exact funext pd_neg

end Null

/-! ## Coefficient solve

`start` solves for the two initial amplitudes (2×2, invertible by distinct speeds).
`transmit` extends them by transport. `advance` updates the sheet accordingly.
-/

section Construction
open scoped Est
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Prop} {k l : ℕ}

def slope (t : ℝ) (F : Frame) (b : Bool) : X 3 → ℝ :=
  slice (pd 0 (F.f b)) t

def gap (t : ℝ) (F : Frame) : X 3 → ℝ :=
  slope t F false - slope t F true

def upStart (t : ℝ) (c : X 3 → ℝ) (F : Frame) (S : Sheet) (d : PairFn)
    (x : X 3) : T :=
  (gap t F x)⁻¹ • (high F.B c d x + S.seam x - slope t F true x • setX F.B d x)

def start (t : ℝ) (c : X 3 → ℝ) (F : Frame) (S : Sheet) (d : PairFn) :
    Bool → X 3 → T
  | false => upStart t c F S d
  | true => setX F.B d - upStart t c F S d

def transmit (t : ℝ) (c : X 3 → ℝ) (F : Frame) (S : Sheet) (d : PairFn)
    (b : Bool) : Amp :=
  send t F.L (F.f b) (- S.w b) (start t c F S d b)

def advance (t : ℝ) (c : X 3 → ℝ) (F : Frame) (m : ℕ) (S : Sheet) (d : PairFn) : Sheet :=
  addLayer t c F m S d (transmit t c F S d)

theorem transmit_position (t c F S d x) :
    transmit t c F S d false (X.cons t x) +
      transmit t c F S d true (X.cons t x) = setX F.B d x := by
  simp [transmit, send_init, start]

theorem transmit_velocity (t c F S d x) (h : gap t F x ≠ 0) :
    beat (F.f false) 0 (transmit t c F S d false) (X.cons t x) +
      beat (F.f true) 0 (transmit t c F S d true) (X.cons t x) =
        high F.B c d x + S.seam x := by
  simp only [beat, transmit, send_init, start, Pi.sub_apply]
  rw [smul_sub, ← add_sub_assoc, add_sub_right_comm, ← sub_smul]
  change gap t F x • _ + slope t F true x • _ = _
  rw [upStart, smul_smul, mul_inv_cancel₀ h, one_smul, sub_add_cancel]

/-- Analytic environment in a germ about a point of the seam. -/
structure SetUp (t : ℝ) (c : X 3 → ℝ) (F : P → Frame) (z : P × X 3) : Prop where
  buttons : Tuned 20 (fun p => (F p).B) z
  eqn : Here 20 (fun p => (F p).L) (join t z)
  phase (b : Bool) : Here 20 (fun p => (F p).f b) (join t z)
  restrict : ∀ᶠ y in 𝓝 z, ∀ b, (F y.1).f b (X.cons t y.2) = c y.2
  waves : ∀ᶠ y in 𝓝 (join t z), ∀ b, Null ((F y.1).L y.2).p b ((F y.1).f b) y.2

/-- Invariants after m layers. The coefficients of the defect expansions
are jointly C^k with parameters. If D (at an edge), the relevant coefficients
and profiles vanish locally uniformly; this lets us cut off to the patch. -/
structure Ready (D : Prop) (k : ℕ) (t : ℝ) (c : X 3 → ℝ) (F : P → Frame)
    (m : ℕ) (S : P → Sheet) (z : P × X 3) : Prop where
  e : Live D k (fun p => (S p).e) z
  rest : Live D k (fun p => (S p).rest) z
  seam : Live D k (fun p => (S p).seam) z
  w (b : Bool) : Live D k (fun p => (S p).w b) (join t z)
  amp : Live D k (fun p => (S p).amp) (join t z)
  edgeV : D → ∀ᶠ y in 𝓝 z, ∀ s r, (S y.1).v s r y.2 = 0
  edgeU : D → ∀ᶠ y in 𝓝 (join t z), ∀ s r, (S y.1).u s r y.2 = 0
  base : ∀ᶠ y in 𝓝 z, Base t c (F y.1) m (S y.1) y.2
  air : ∀ᶠ y in 𝓝 (join t z), Air (F y.1) m (S y.1) y.2

variable {F : P → Frame} {m : ℕ} {S : P → Sheet} {z : P × X 3}

theorem ready_blank : Ready D k t c F 0 (fun _ => blank) z :=
  ⟨.zero, .zero, .zero, fun _ => .zero, .zero,
    fun _ => Eventually.of_forall (fun _ _ _ => rfl),
    fun _ => Eventually.of_forall (fun _ _ _ => rfl),
    Eventually.of_forall (fun _ => base_blank ..),
    Eventually.of_forall (fun _ => air_blank ..)⟩

namespace SetUp
variable (H : SetUp t c F z)
include H

theorem depth : Here 20 (fun _ => c) z :=
  (H.phase true).slice.congr_of_eventuallyEq (H.restrict.mono fun _ h => (h true).symm)

theorem slopeHere (b) : Here 19 (fun p => slope t (F p) b) z :=
  ((H.phase b).dx 0).slice

theorem gapHere : Here 19 (fun p => gap t (F p)) z :=
  (H.slopeHere false).sub (H.slopeHere true)

theorem near : ∀ᶠ w in 𝓝 z, SetUp t c F w := by
  have hj := join_cont t z
  filter_upwards [H.buttons.near, hj.eventually H.eqn.near,
    hj.eventually (eventually_all.mpr fun b => (H.phase b).near),
    H.restrict.eventually_nhds,
    hj.eventually H.waves.eventually_nhds]
    with _ a b c d e using ⟨a, b, c, d, e⟩

theorem trace (b) :
    (gradCov ((F z.1).f b) (X.cons t z.2)).tail = gradCov c z.2 := by
  have he : slice ((F z.1).f b) t =ᶠ[𝓝 z.2] c :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually H.restrict).mono fun _ h => h b
  exact funext fun i =>
    (pd_slice i ((H.phase b).freeze.diff (by decide))).symm.trans (pd_congr i he)

theorem initial (b) :
    gradCov c z.2 ≠ 0 ∧ gradCov ((F z.1).f b) (X.cons t z.2) =
      cov ((F z.1).L (X.cons t z.2)).p b (gradCov c z.2) := by
  obtain ⟨ξ, hn, he⟩ := (H.waves.self_of_nhds b).grad
  simp only [join] at he
  rw [← H.trace b, he, cov, X.tail_cons]
  exact ⟨hn, rfl⟩

theorem ne : gradCov c z.2 ≠ 0 := (H.initial false).1

theorem sep : gap t (F z.1) z.2 ≠ 0 := by
  let y := X.cons t z.2
  change gradCov ((F z.1).f false) y 0 - gradCov ((F z.1).f true) y 0 ≠ 0
  rw [(H.initial false).2, (H.initial true).2]
  exact (sub_pos.mpr (neg_lt_neg ((H.waves.self_of_nhds false).good.root_lt H.ne))).ne'

theorem streams (b) :
    stream (F z.1).L ((F z.1).f b) (X.cons t z.2) 0 ≠ 0 := by
  rw [stream, (H.initial b).2]
  exact (H.waves.self_of_nhds b).good.speed_ne b H.ne

end SetUp

theorem Here.nearFrozen {d : ℕ} {f : Bool → P → X d → E} {z : P × X d}
    (h : ∀ b, Here k (f b) z) (hl : l ≤ k) :
    ∀ᶠ w in 𝓝 z, ∀ b, CAt l (f b w.1) w.2 :=
  eventually_all.mpr fun b => ((h b).lower hl).near.mono fun _ h => h.freeze

/-- Given a data layer `d` that takes care of the leading constraint defect,
`advance` improves by one order at the cost of two derivatives.
We use the steps m=0,1,2 (see `series_ready`). -/
theorem Ready.next [CompleteSpace P] {d : P → PairFn}
    (h : Ready D (k+2) t c F m S z)
    (H : SetUp t c F z) (bounds : 3 ≤ k ∧ k ≤ 10 ∧ m ≤ 2)
    (hd : Live D (k+2) d z)
    (moment : ∀ᶠ y in 𝓝 z,
      symmetricVal (d y.1 y.2) ∧
      mark (gradCov c y.2) (d y.1 y.2) = -(S y.1).e y.2) :
    Ready D k t c F (m+1) (fun p => advance t c (F p) m (S p) (d p)) z := by
  have hm := bounds.2.2
  -- Solve for the new amplitudes.
  have hb := H.buttons.lower (show k+2 ≤ _ by omega)
  have hg (b : Bool) : Live D (k+2)
      (fun p => start t c (F p) (S p) (d p) b) z := by
    have hp := hd.place hb
    have high := (hd.high (H.depth.lower (by omega)) hb).add h.seam
    have low := hp.scale ((H.slopeHere true).lower (by omega))
    have hu : Live D (k+2) (fun p => upStart t c (F p) (S p) (d p)) z :=
      (high.sub low).scale ((H.gapHere.lower (by omega)).inv H.sep)
    cases b
    · exact hu
    · exact hp.sub hu
  let a b p := transmit t c (F p) (S p) (d p) b
  have hs b := send_ok (k := k+2) (by omega) (H.eqn.lower (by omega))
    ((H.phase b).lower (by omega)) (h.w b).neg (hg b) (H.streams b)
  have ha b : Live D (k+2) (a b) (join t z) := (hs b).1
  -- Regularity of all new defects (two derivatives in reserve).
  have hd' := hd.lower (show k+1 ≤ _ by omega)
  have hb' := hb.lower (show k ≤ _ by omega)
  have hc := H.depth.lower (show k+2 ≤ _ by omega)
  have ht b := (((ha b).lower (show k+1 ≤ _ by omega)).dx 0).slice
  refine ⟨(hd'.mid hc hb').add (h.rest.lower (by omega)), hd.tail hb',
    (hd'.slow hb').sub ((ht false).add (ht true)),
    fun b => (ha b).wave (H.eqn.lower (by omega)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [advance, addLayer]
    split
    · exact (h.amp.add (ha false)).lower (by omega)
    · simp only [add_zero]; exact h.amp.lower (by omega)
  · intro edge
    filter_upwards [h.edgeV edge, hd.edge edge] with y e hd s r
    change d y.1 y.2 = 0 at hd
    simp [advance, addLayer, e, onSlice, hit, hd]
  · intro edge
    filter_upwards [h.edgeU edge, eventually_all.mpr fun b => (ha b).edge edge] with y e hz s r
    change ∀ b, transmit t c (F y.1) (S y.1) (d y.1) b y.2 = 0 at hz
    simp [advance, addLayer, e, hit, hz]
  · have hj := join_cont t z
    filter_upwards [h.base, hj.eventually h.air, H.near, moment,
      (hd.reg.lower (show 4 ≤ _ by omega)).near,
      hj.eventually (Here.nearFrozen (fun b => (ha b).reg) (show 1 ≤ _ by omega))]
      with y base air H ok data amp
    exact base.improve hm air (H.depth.freeze.lower (by decide)) data.freeze
      (fun i => ((H.phase i).lower (show 1 ≤ _ by decide)).freeze) amp
      H.restrict.self_of_nhds ok.1 ok.2 (transmit_position ..) (transmit_velocity _ _ _ _ _ _ H.sep)
  · filter_upwards [h.air, H.waves, eventually_all.mpr (fun b => (hs b).2),
      Here.nearFrozen H.phase (show 5 ≤ _ by decide),
      Here.nearFrozen (fun b => (ha b).reg) (show 5 ≤ _ by omega)]
      with y air w move phase amp
    exact air.improve hm phase amp (w false).good (fun b => (w b).eikonal) move

/-! ## Symbol right inverse and iteration -/

def dual (ξ : X 3) : X 3 := (ξ ⬝ᵥ ξ)⁻¹ • ξ

theorem dot_dual {ξ : X 3} (h : ξ ≠ 0) : dual ξ ⬝ᵥ ξ = 1 := by
  rw [dual, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (mt dotProduct_self_eq_zero.mp h)]

theorem dual_reg {ξ : X 3} (h : ξ ≠ 0) : CAt ⊤ dual ξ := by
  unfold dual; est; exact mt dotProduct_self_eq_zero.mp h

/-- Right inverse to `mark ξ`, valued in symmetric matrix pairs. -/
def clearMark (ξ : X 3) (v : HK.Y) : Duo :=
  ((fun i j => v.1 * dual ξ i * dual ξ j),
    (fun i j => v.2 i * dual ξ j + v.2 j * dual ξ i - (v.2 ⬝ᵥ ξ) * dual ξ i * dual ξ j))

theorem clearMark_zero (ξ : X 3) : clearMark ξ 0 = 0 := by
  simp [clearMark]; rfl

theorem clearMark_spec {ξ : X 3} (h : ξ ≠ 0) (v : HK.Y) :
    symmetricVal (clearMark ξ v) ∧ mark ξ (clearMark ξ v) = v := by
  have hd := dot_dual h
  unfold dotProduct at hd
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, Prod.ext ?_ (funext fun i => ?_)⟩
  all_goals
    dsimp only [mark, clearMark, Mat.mv, Mat.bil, dotProduct]
    tens_ring [hd]

theorem clearMark_reg {ξ : X 3} (h : ξ ≠ 0) (v : HK.Y) :
    CAt ⊤ (Function.uncurry clearMark) (ξ, v) := by
  have hd : CAt ⊤ (fun q => dual q.1) (ξ, v) := contDiffAt_fst.thenPost (dual_reg h)
  unfold Function.uncurry clearMark dotProduct
  unfold CAt at *
  fun_prop

def offset (c : X 3 → ℝ) (S : Sheet) : PairFn :=
  fun x => clearMark (gradCov c x) (- S.e x)

def raise (t : ℝ) (c : X 3 → ℝ) (F : Frame) (m : ℕ) (S : Sheet) : Sheet :=
  advance t c F m S (offset c S)

theorem Ready.raise [CompleteSpace P] (h : Ready D (k+2) t c F m S z)
    (H : SetUp t c F z) (bounds : 3 ≤ k ∧ k ≤ 10 ∧ m ≤ 2) :
    Ready D k t c F (m+1) (fun p => raise t c (F p) m (S p)) z := by
  refine h.next H bounds (d := fun p => offset c (S p)) ⟨?_, ?_⟩
    (H.near.mono fun _ h => clearMark_spec h.ne _)
  · have hh := (H.depth.grad.lower (show k+2 ≤ _ by omega)).prodMk h.e.neg.reg
    exact hh.thenPost ((clearMark_reg H.ne _).lower le_top)
  · intro edge
    filter_upwards [h.e.edge edge] with y hy
    change (S y.1).e y.2 = 0 at hy
    simp [Function.uncurry, offset, hy, clearMark_zero]

/-- The sheet of order three, built from a seed in the kernel
of the principal constraint symbol. -/
def series (t : ℝ) (c : X 3 → ℝ) (F : Frame) (d : PairFn) : Sheet :=
  raise t c F 2 (raise t c F 1 (advance t c F 0 blank d))

theorem series_ready [CompleteSpace P] (H : SetUp t c F z)
    {d : PairFn} (hd : CAt 9 d z.2)
    (hm : ∀ᶠ x in 𝓝 z.2, symmetricVal (d x) ∧ mark (gradCov c x) (d x) = 0)
    (he : D → d =ᶠ[𝓝 z.2] 0) :
    Ready D 3 t c F 3 (fun p => series t c (F p) d) z := by
  have hd' : Live D 9 (fun _ => d) z :=
    ⟨Here.fixed hd, fun h => continuousAt_snd.eventually (he h)⟩
  have h1 := ready_blank.next (k := 7) H (by decide) hd'
    ((continuousAt_snd.eventually hm).mono fun _ h => by simpa [blank])
  have h2 := h1.raise (k := 5) H (by decide)
  exact (h2.raise H (by decide) : _)

theorem series_amp (t c F d x) :
    (series t c F d).amp (X.cons t x) = upStart t c F blank d x := by
  simp [series, raise, advance, addLayer, transmit, send_init, start, blank]

/-! ## Choosing the seed

We require a nonvanishing condition (Kick) on the velocity
setter, applied to a pair of rank-one seeds from vectors b, b'
orthogonal to the slice frequency. Testing on b and b' themselves
will witness independence on the kernel of the principal phase covector.
-/

def square (b : X 3) : M := fun i j => b i * b j

def read (b : X 3) : T →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Mat.bil (unpack v) (X.cons 0 b) (X.cons 0 b)
      map_add' := fun v w => Mat.add_bil (unpack v) (unpack w) _ _
      map_smul' := fun r v => Mat.smul_bil r (unpack v) _ _ }

def readDet (b b' : X 3) (v v' : T) : ℝ :=
  read b v * read b' v' - read b' v * read b v'

def Kick (B : Setters) (ξ : X 3) : Prop :=
  ∃ b b', b ⬝ᵥ ξ = 0 ∧ b' ⬝ᵥ ξ = 0 ∧
    readDet b b' (B.vel (0, 0, square b)) (B.vel (0, 0, square b')) ≠ 0

theorem read_cont : Continuous (fun z : X 3 × T => read z.1 z.2) := by
  have hb : Continuous (fun z : X 3 × T => X.cons 0 z.1) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_fst)
  exact (Mat.smooth_bil.continuous.comp
    ((unpackL.continuous.comp continuous_snd).prodMk (hb.prodMk hb)) : _)

def side (b ξ : X 3) : X 3 := b - (b ⬝ᵥ ξ) • dual ξ

theorem side_reg (b) {ξ} (h : ξ ≠ 0) : CAt ⊤ (side b) ξ := by
  unfold side; est [dual_reg h]

theorem side_dot (b) {ξ} (h : ξ ≠ 0) : side b ξ ⬝ᵥ ξ = 0 := by
  rw [side, sub_dotProduct, smul_dotProduct, dot_dual h, smul_eq_mul, mul_one, sub_self]

/-- Leading data amplitude in the kernel of the symbol.
`side` projects b to pair to zero with the frequency (so at the base point
we use b itself); w will be a cutoff. -/
def seed (c : X 3 → ℝ) (b : X 3) (w : X 3 → ℝ) : PairFn :=
  fun x => (0, w x • square (side b (gradCov c x)))

theorem seed_kernel (b : X 3) (w : X 3 → ℝ) (x : X 3) (h : gradCov c x ≠ 0) :
    symmetricVal (seed c b w x) ∧ mark (gradCov c x) (seed c b w x) = 0 := by
  have hd := side_dot b h
  unfold dotProduct at hd
  refine ⟨⟨fun _ _ => rfl, fun i j => ?_⟩, Prod.ext ?_ (funext fun i => ?_)⟩
  all_goals
    simp only [mark, seed, square, Mat.mv, Mat.bil, Pi.smul_apply, smul_eq_mul, Prod.fst_zero,
      Prod.snd_zero, Pi.zero_apply]
    tens_ring [hd]

theorem seeded [CompleteSpace P] (H : SetUp t c F z)
    (b) {w} (hw : CAt 9 w z.2) (he : D → w =ᶠ[𝓝 z.2] 0) :
    Ready D 3 t c F 3 (fun p => series t c (F p) (seed c b w)) z := by
  have hg : CAt 9 (gradCov c) z.2 :=
    (H.depth.grad.lower (show 9 ≤ _ by decide)).freeze
  refine series_ready H ?_
    ((hg.continuousAt.eventually_ne H.ne).mono (fun _ => seed_kernel _ _ _)) ?_
  · have hs := hg.thenPost ((side_reg b H.ne).lower le_top)
    have hq : CAt 9 square (side b (gradCov c z.2)) := by
      unfold CAt square; fun_prop
    exact contDiffAt_const.prodMk (hw.smul (hs.thenPost hq))
  · exact fun d => (he d).mono fun _ (h : w _ = 0) => by simp [seed, h]

theorem upStart_seed (b : X 3) (w : X 3 → ℝ) (x : X 3) (F : Frame)
    (hb : b ⬝ᵥ gradCov c x = 0) (hw : w x = 1) :
    upStart t c F blank (seed c b w) x = (gap t F x)⁻¹ • (F.B x).vel (0, 0, square b) := by
  simp [upStart, high, sharp, seed, hw, side, hb, blank, setX]
  rfl

/-- An independence test on the slice persists nearby. -/
theorem Ready.polar {S'} (h : Ready D 3 t c F 3 S z) (h' : Ready D 3 t c F 3 S' z)
    (H : SetUp t c F z) {b b'} (hb : b ⬝ᵥ gradCov c z.2 = 0)
    (hb' : b' ⬝ᵥ gradCov c z.2 = 0)
    (hn : readDet b b' ((S z.1).amp (X.cons t z.2)) ((S' z.1).amp (X.cons t z.2)) ≠ 0) :
    ∀ᶠ y in 𝓝 (join t z), Polar ((F y.1).f false) (S y.1).amp (S' y.1).amp y.2 := by
  let g (y : P × X 4) := (gradCov ((F y.1).f false) y.2).tail
  have hg : Tendsto g (𝓝 (join t z)) (𝓝 (gradCov c z.2)) := by
    rw [← H.trace false]
    exact X.continuous_tail.continuousAt.comp ((H.phase false).grad.continuousAt)
  have e {b S} (hb : b ⬝ᵥ gradCov c z.2 = 0) (h : Ready D 3 t c F 3 S z) :
      Tendsto (fun y => read (side b (g y)) ((S y.1).amp y.2))
        (𝓝 (join t z)) (𝓝 (read b ((S z.1).amp (X.cons t z.2)))) := by
    have hs := (side_reg b H.ne).continuousAt.tendsto.comp hg
    rw [show side b (gradCov c z.2) = b by simp [side, hb]] at hs
    have he := (read_cont.tendsto _).comp (hs.prodMk_nhds h.amp.reg.continuousAt.tendsto)
    exact he
  have he := ((e hb h).mul (e hb' h')).sub ((e hb' h).mul (e hb h'))
  filter_upwards [hg.eventually (eventually_ne_nhds H.ne),
    he.eventually (eventually_ne_nhds hn)] with y hy he
  have hs c : fderiv ℝ ((F y.1).f false) y.2 (X.cons 0 (side c (g y))) = 0 := by
    rw [dgrad, dotProduct_comm, X.dot_tail, X.cons_zero, zero_mul, zero_add, X.tail_cons]
    exact side_dot _ hy
  exact ⟨_, _, hs b, hs b', he⟩

/-! ## Rolling onto the torus -/

omit [NormedSpace ℝ P] in
theorem prejoin (t : ℝ) (z : P × X 3) :
    Tendsto (fun y => (y.1, X.tail y.2)) (𝓝 (join t z)) (𝓝 z) := by
  simpa [join] using!
    (continuous_fst.prodMk (X.continuous_tail.comp continuous_snd)).tendsto (join t z)

private theorem freeze_near {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {Q : A × B → Prop} {z : A × B} (h : ∀ᶠ y in 𝓝 z, Q y) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ x in 𝓝 y.2, Q (y.1, x) :=
  h.eventually_nhds.mono fun _ h => (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

open Metric

/-- A patch in which to run the recurrence. -/
structure Patch where
  o : X 3
  dom : Set (X 3)
  sub : dom ⊆ ball o 3
  open_dom : IsOpen dom

namespace Patch
variable (K : Patch)

def tile (f : X 3 → E) := roll (K.dom.indicator f)

/-- Periodic extension of the profiles. Leave phase and amplitude unchanged. -/
def packet (F : Frame) (S : Sheet) : Packet where
  plus := F.f false
  back := F.f true
  amplitude := S.amp
  v s r := K.tile (S.v s r)
  u s r y := K.tile (slice (S.u s r) (y 0)) y.tail
  per _ _ := per_roll _
  cyclic _ _ t y k := by
    simp only [slice, X.tail_cons]
    exact per_roll _ _ _

omit [NormedSpace ℝ E] in
theorem tile_eq (f : X 3 → E) {x} (h : x ∈ ball K.o 3.2) :
    K.tile f x = K.dom.indicator f x :=
  rolled ((support_indicator_subset ..).trans K.sub) h

omit [NormedSpace ℝ E] in
theorem inside (f : X 3 → E) {x} (h : x ∈ K.dom) : K.tile f x = f x := by
  rw [K.tile_eq f (zone_sub _ (small_zone _ (K.sub h))), indicator_of_mem h]

theorem sameV (F S s) {x} (hx : x ∈ K.dom) :
    ∀ᶠ y in 𝓝 x, ∀ r, S.v s r y = (K.packet F S).v s r y :=
  (K.open_dom.eventually_mem hx).mono fun _ hy _ => (K.inside _ hy).symm

theorem sameU (F S s) {x : X 4} (hx : x.tail ∈ K.dom) :
    ∀ᶠ y in 𝓝 x, ∀ r, S.u s r y = (K.packet F S).u s r y := by
  filter_upwards [(X.continuous_tail.tendsto x).eventually (K.open_dom.eventually_mem hx)]
    with y hy r
  simp [packet, K.inside _ hy, slice]

section
variable {F : Frame} {S : Sheet} {U : Set (X 3)} {x : X 3} {y : X 4}

theorem launch (hx : x ∈ K.dom) (h : ∀ᶠ z in 𝓝 x, Base t c F 3 S z)
    (hc : CAt 3 c x) (he : CAt 2 S.e x) (hr : CAt 2 S.rest x)
    (hv : CAt 3 S.seam x) (neg : ∀ y ∈ U, c y < 0) :
    Launch U t F.B (K.packet F S) x := by
  refine ⟨fun s => (Base.sliceOK h hc he hr hv s).congr (K.sameV F S _ hx)
    (K.sameU F S _ (by simpa)), ?_⟩
  intro hu s r hr hs
  have neg : c '' U ⊆ Iic 0 := image_subset_iff.mpr (fun y hy => (neg y hy).le)
  have hn : c x ≤ 0 := closure_minimal neg isClosed_Iic (mem_closure_image hc.continuousAt hu)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (hn.trans_lt (sub_pos.mpr hs))),
    h, K.sameV F S s hx] with y hy h e
  exact (e r).symm.trans (h.mask s r hr hy)

theorem sight {g : X 4 → Mat 4} (hy : y.tail ∈ K.dom) (h : Air F 3 S y)
    (hp : Rising g (F.f false) y) (hb : Rising g (fun z => -F.f true z) y)
    (ph : ∀ b, F.f b (X.cons t y.tail) = c y.tail) :
    Sight t c g (K.packet F S) y := by
  refine ⟨⟨hp, hb⟩, fun s =>
    ⟨(h.faint s).congr (K.sameU F S _ hy), fun hne i j =>
      (h.limit s hne i j).congr fun r => pds_congr _ ((K.sameU F S s hy).mono fun _ h => h r)⟩, ?_⟩
  rintro rfl
  rw [X.cons_tail] at ph
  exact ⟨ph _, ph _⟩

end

omit [NormedSpace ℝ E] in
theorem outside {A : Type} {l : Filter A} {r : A → X 3} {x : X 3}
    {v : A → ℝ → ℝ → X 3 → E} (hx : x ∈ zone K.o) (hr : Tendsto r l (𝓝 x))
    (zero : x ∈ closure K.dom → ∀ᶠ z in l, ∀ s t, v z s t (r z) = 0) :
    ∀ᶠ z in l, ∀ s t, 0 = K.tile (v z s t) (r z) := by
  have zz : ∀ᶠ z in l, r z ∈ K.dom → ∀ s t, v z s t (r z) = 0 := by
    by_cases h : x ∈ closure K.dom
    · exact (zero h).mono fun _ hz _ => hz
    · exact (hr.eventually (isClosed_closure.isOpen_compl.eventually_mem h)).mono
        fun _ hn hm => (hn (subset_closure hm)).elim
  filter_upwards [zz, hr.eventually (isOpen_ball.eventually_mem (zone_sub _ hx))]
    with z hz hb s t
  rw [K.tile_eq _ hb, eq_comm]
  exact indicator_apply_eq_zero.mpr fun h => hz h s t

/-- The rolled packet passes both tests: across the boundary it has zero germ. -/
theorem flies {U : Set (X 3)} (neg : ∀ y ∈ U, c y < 0)
    (hz : z.2 ∈ zone K.o)
    (ready : z.2 ∈ closure K.dom →
      SetUp t c F z ∧ Ready (z.2 ∉ K.dom) 3 t c F 3 S z) :
    (∀ᶠ y in 𝓝 z, Launch U t (F y.1).B (K.packet (F y.1) (S y.1)) y.2) ∧
    (∀ᶠ y in 𝓝 (join t z), Airborne (F y.1).L (K.packet (F y.1) (S y.1)) y.2) := by
  have tail := (continuous_snd.tendsto _).comp (prejoin t z)
  by_cases hi : z.2 ∈ K.dom
  · obtain ⟨H, h⟩ := ready (subset_closure hi)
    have dom := K.open_dom.eventually_mem hi
    constructor
    · filter_upwards [freeze_near h.base, H.near, h.e.reg.near,
        h.rest.reg.near, h.seam.reg.near, continuousAt_snd.eventually dom]
        with y hb H e r s hy
      exact K.launch hy hb (H.depth.freeze.lower (by decide)) (e.freeze.lower (by decide))
        (r.freeze.lower (by decide)) s.freeze neg
    · filter_upwards [freeze_near h.air, Here.nearFrozen H.phase (show 3 ≤ _ by decide),
        Here.nearFrozen (fun b => (h.w b).reg) le_rfl, tail.eventually dom]
        with y h hf hw hy s
      exact (Air.waveOK h hf hw s).congr (K.sameU _ _ _ hy)

  -- Edge or exterior.
  have v : ∀ᶠ y in 𝓝 z, ∀ s r, 0 = (K.packet (F y.1) (S y.1)).v s r y.2 :=
    K.outside hz continuousAt_snd fun hc => (ready hc).2.edgeV hi
  have u : ∀ᶠ y in 𝓝 (join t z), ∀ s r, 0 = (K.packet (F y.1) (S y.1)).u s r y.2 := by
    apply K.outside hz tail
    intro hc
    simpa [slice] using (ready hc).2.edgeU hi
  constructor
  · filter_upwards [freeze_near v, (join_cont t z).eventually (freeze_near u)] with y hv hu
    exact ⟨fun s => SliceOK.zero.congr (hv.mono fun _ e => e s) (hu.mono fun _ e => e s),
      fun _ s r _ _ => hv.mono fun _ e => (e s r).symm⟩
  · exact (freeze_near u).mono fun _ h s => WaveOK.zero.congr (h.mono fun _ e => e s)

end Patch

/-- Pulse construction on a sufficiently small patch about x. -/
theorem blueprint [CompleteSpace P] {g : P → X 4 → Mat 4}
    {U : Set (X 3)} {p : P} {o x : X 3}
    (hx : x ∈ Metric.ball o 3) (neg : ∀ y ∈ U, c y < 0)
    (H : SetUp t c F (p, x))
    (kick : Kick ((F p).B x) (gradCov c x))
    (temp : ∀ᶠ y in 𝓝 (p, X.cons t x), Temporal (g y.1 y.2))
    (rel : ∀ q y, ((F q).L y).p = wpOf (g q y)) :
    ∃ pkt : X 3 → P → Packet,
      (∀ b q, (pkt b q).plus = (F q).f false ∧ (pkt b q).back = (F q).f true) ∧
      (∀ b y, y ∈ zone o →
        (∀ᶠ z in 𝓝 (p, y), Launch U t (F z.1).B (pkt b z.1) z.2) ∧
        (∀ᶠ z in 𝓝 (p, X.cons t y), Airborne (F z.1).L (pkt b z.1) z.2)) ∧
      (∀ b, ∀ᶠ z in 𝓝 (p, X.cons t x), Sight t c (g z.1) (pkt b z.1) z.2) ∧
      ∃ b b', ∀ᶠ z in 𝓝 (p, X.cons t x),
        Polar (pkt b z.1).plus (pkt b z.1).amplitude (pkt b' z.1).amplitude z.2 := by
  obtain ⟨D, ⟨hi, openD⟩, sub⟩ := (hasBasis_opens_closure x).mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hx)
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually H.near))
  let K : Patch := ⟨o, D, fun _ h => (sub (subset_closure h)).1, openD⟩
  have dom := openD.eventually_mem hi
  obtain ⟨w, supp, _, hw, _, one⟩ := exists_contDiff_tsupport_subset
    (n := 9) (openD.mem_nhds hi)
  let sheets b p := series t c (F p) (seed c b w)
  have ready b y (hy : y ∈ closure D) :
      SetUp t c F (p, y) ∧ Ready (y ∉ D) 3 t c F 3 (sheets b) (p, y) :=
    ⟨(sub hy).2, seeded (sub hy).2 b hw.contDiffAt fun h =>
      notMem_tsupport_iff_eventuallyEq.mp (fun hy => h (supp hy))⟩
  have hr b := (ready b x (subset_closure hi)).2
  refine ⟨fun b q => K.packet (F q) (sheets b q), fun _ _ => ⟨rfl, rfl⟩,
    fun b y hy => K.flies (z := (p, y)) neg hy (ready b y), ?_, ?_⟩
  · intro b
    filter_upwards [temp, H.waves, (hr b).air,
      (prejoin t (p, x)).eventually (H.restrict.and (continuousAt_snd.eventually dom))]
      with y t n h hy
    rw [rel] at n
    exact K.sight hy.2 h ((n false).up t) ((n true).down t) hy.1
  · obtain ⟨b, b', hb, hb', hk⟩ := kick
    refine ⟨b, b', ?_⟩
    dsimp only [Patch.packet]
    refine (hr b).polar (hr b') H hb hb' ?_
    unfold sheets
    rw [series_amp, series_amp, upStart_seed _ _ _ _ hb one, upStart_seed _ _ _ _ hb' one]
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero H.sep)) hk)
    simp only [readDet, map_smul, smul_eq_mul]
    ring

end Construction

/-! ## Optical phases -/

/-- The sign chooses which branch we get for the pulled phase. -/
def source (c : X 3 → ℝ) (e : Bool) (x : X 3) : Ray.Phase 3 :=
  (x, sign e • gradCov c x)

theorem sign_ne (e) : sign e ≠ 0 := by cases e <;> simp [sign]

theorem cov_sign (q e ξ) :
    sign e • cov q e (sign e • ξ) = cov q true ξ := by
  cases e <;> simp [sign, cov_flip]

variable {G : X 4 → Mat 4} {e : Bool}

theorem source_reg {x} (hc : CAt 30 c x) : CAt 20 (source c e) x :=
  contDiffAt_id.prodMk ((gradCov_reg (k := 20) (hc.lower (by decide))).const_smul (sign e))

/-- Pull the initial phase along the congruence. -/
theorem characteristic {g : X 4 → X 3} {y : X 4}
    (hf : Ray.Flows G 0 t (y 0) (source c e (g y)))
    (ht : Temporal (G y))
    (hits : ∀ᶠ z in 𝓝 y, (Ray.flow G 0 t (z 0) (source c e (g z))).1 = z.tail)
    (hg : DifferentiableAt ℝ g y)
    (hc : CAt 30 c (g y)) :
    Null (wpOf (G y)) e (c ∘ g) y := by
  let p := (Ray.flow G 0 t (y 0) (source c e (g y))).2
  have dc := hc.diff (by decide)
  refine ⟨ht.wpOf_good, dc.comp y hg, sign e • p,
    smul_ne_zero (sign_ne _) hf.good.snd_ne,
    dotProduct_eq _ _ fun v => ?_⟩
  have ds := hg.thenPost ((source_reg (e := e) hc).diff (by decide))
  have contact := Ray.contact_slice differentiableAt_id ds hf hits v
  rw [← dgrad, fderiv_comp y dc hg, ContinuousLinearMap.comp_apply, dgrad]
  change _ = cov (wpOf (G y)) e (sign e • p) ⬝ᵥ v
  apply mul_left_cancel₀ (sign_ne e)
  simp only [← smul_eq_mul (sign e), ← smul_dotProduct]
  rw [cov_sign, cov, ht.root_wpOf]
  rw [fderiv_id] at contact
  exact contact.symm

variable {Mtx : P → X 4 → Mat 4} {p : P} {x : X 3}

/-- Extend noncritical slice data c to a local optical phase, smoothly (C²⁰) with parameter. -/
theorem optics [CompleteSpace P] (e : Bool)
    (hc : CAt 30 c x) (hne : gradCov c x ≠ 0)
    (hm : Here 21 Mtx (p, X.cons t x))
    (ht : ∀ᶠ y in 𝓝 (p, X.cons t x), Temporal (Mtx y.1 y.2)) :
    ∃ f, Here 20 f (p, X.cons t x) ∧
      (∀ᶠ y in 𝓝 (p, x), f y.1 (X.cons t y.2) = c y.2) ∧
      ∀ᶠ y in 𝓝 (p, X.cons t x), Null (wpOf (Mtx y.1 y.2)) e (f y.1) y.2 := by
  let z := (p, X.cons t x)
  let run (y : P × X 4) b :=
    Ray.flow (Mtx y.1) 0 t (y.2 0) (source c e b)
  have hs := source_reg (e := e) hc
  have ht₀ := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ht
  have base : Ray.Good (Mtx p) 0 t (source c e x) :=
    Ray.good_null.mpr ⟨⟨hm.freeze.lower (by decide), ht₀⟩, smul_ne_zero (sign_ne e) hne⟩
  -- Flow with parameters near the zero-length ray.
  have data (u) (hu : u ∈ uIcc t t) :
      Ray.event u (Ray.flow (Mtx p) 0 t u (source c e x)) = X.cons t x := by
    rw [uIcc_self, mem_singleton_iff] at hu
    rw [hu, Ray.flow_self]; rfl
  have reg := Ray.flow_reg_param (k := 20) (G := Mtx) (μ := fun _ => 0)
    (by decide) base.flows (fun u hu => by rw [data u hu]; exact hm)
    (fun _ _ => contDiffAt_const)
  have near := Ray.eventually_flows (G' := Mtx) (μ' := fun _ => 0) base.flows
    (fun u hu => by rw [data u hu]; exact joint_of_contDiffAt (hm.of_le (by decide)))
    (fun _ _ => joint_const)
    (fun u hu => by rw [data u hu]; exact ht.mono fun _ h => h.isMetric.symm)
  have param : CAt 20
      (fun w => (w.1.1, t, w.1.2 0, source c e w.2)) (z, x) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_const.prodMk
      ((contDiffAt_pi.mp contDiffAt_fst.snd 0).prodMk (contDiffAt_snd.thenPost hs)))
  have shoot : CAt 20 (fun w => (run w.1 w.2).1 - X.tail w.1.2) (z, x) :=
    (param.thenPost reg).fst.sub (contDiffAt_fst.snd.thenPost (X.tailL 3).contDiff.contDiffAt)
  -- Solve for the foot of a ray landing at y.
  have self a : (run z a).1 - z.2.tail = a - x := by
    simp only [run, z, source, X.cons_zero, X.tail_cons, Ray.flow_self]
  obtain ⟨g, hg, hx, land, -⟩ := shoot.implicit_solution (by decide) (by
    simp only [self, fderiv_sub_const, fderiv_fun_id]
    exact ⟨.refl .., rfl⟩)
  simp only [self, sub_self, sub_eq_zero] at land
  let f p y := c (g (p, y))
  have gt : Tendsto g (𝓝 z) (𝓝 x) := hx ▸ hg.continuousAt
  refine ⟨f, hg.thenPost_eq (hc.lower (by decide)) hx, ?_, ?_⟩
  · filter_upwards [(join_cont t (p, x)).eventually land] with y hy
    simp only [run, join, source, X.cons_zero, Ray.flow_self, X.tail_cons] at hy
    exact congrArg c hy
  · filter_upwards [(tendsto_id.prodMk_nhds gt).eventually
        (param.continuousAt.eventually near),
      ht, freeze_near land, hg.ev_nat, gt.eventually (hc.eventually (by decide))]
      with y flows ty hit gy cy
    exact characteristic (g := fun b => g (y.1, b)) flows ty hit
      ((Here.freeze (u := fun p b => g (p, b)) gy).diff (by decide)) cy

/-! ## Slice polarization

In our setup (`settings`), `Kick` reduces to an algebraic calculation.
Test the velocity by spatial pairs and vary encoded K along two rank-one
directions. We choose b and b+d with d nonzero metric-orthogonal to b,
giving independent variations.
-/

theorem read_pack (b : X 3) (a : Mat 4) :
    read b (pack a) = a.slice.bil b b := by
  rw [← Mat.bil_slice]
  change Mat.bil (unpack (pack a)) _ _ = _
  simp only [Mat.bil, unpack_pack, show (ER.half : ℝ) = 1/2 by simp [ER.half]]
  tens_ring

theorem read_aux (b : X 3) (w : X 4) :
    read b (Raw.symMul dtCov w) = 0 := by
  rw [Raw.symMul, read_pack]; simp [Mat.bil, Mat.slice, dtCov]

theorem read_velocity (b g dg k a) :
    read b (velocity g dg k a) =
      (2 * Mat.lapse (unpack g)) * (k.bil b b - (sliceK g (Fin.cons 0 dg) a).bil b b) := by
  simp only [velocity, map_sub, read_pack, Mat.slice_adm, map_smul, read_aux,
    mul_zero, sub_zero, Mat.smul_bil, Mat.sub_bil, smul_eq_mul]

theorem read_k (a b : X 3) (H K : M) (h : H.PosDef) (r : ℝ) :
    (HK.decK H (K + r • square b)).bil a a =
      (HK.decK H K).bil a a + r * ((HK.decH H).bil a b ^ 2 -
        (HK.decH H).bil a a * (HK.decH H).bil b b / 2) := by
  have m := (HK.posDef_decH h).isMetric
  simp only [HK.decK, Mat.bil, Mat.mm, Mat.trace, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, square]
  tens_ring [m.symm, Mat.mm_inv_sum m.det]

theorem kick (Λ : ℝ) (ξ : X 3) (z : Fiber) (h : z.1.PosDef) :
    Kick (settings Λ z) ξ := by
  let g := HK.decH z.1
  let l := Mat.lapse (unpack (place z.1))
  have test (a b : X 3) :
      read a ((settings Λ z).vel (0, 0, square b)) =
        l * (2 * (g.bil a b)^2 - g.bil a a * g.bil b b) := by
    have hf := (speed_reg h).diff (by simp)
    have hd := (read a).hasFDerivAt.comp_hasDerivAt 0 (hf.along_line (0, 0, square b))
    refine hd.unique ((hasDerivAt_affine (read a (speed z)) _ _).congr_of_eventuallyEq ?_)
    refine Eventually.of_forall fun r => ?_
    simp [speed, read_velocity, read_k _ _ _ _ h, g, l]
    ring
  let L : X 3 →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip ξ
  obtain ⟨b, hb, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [X]))
  let M := L.prod ((dotProductBilin ℝ ℝ).flip (g.mv b))
  obtain ⟨d, hd, hdn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) (by simp [X]))
  change b ⬝ᵥ ξ = 0 at hb
  change (d ⬝ᵥ ξ, d ⬝ᵥ g.mv b) = (0, 0) at hd
  rw [Prod.mk.injEq, ← Mat.bil_eq_dot] at hd
  refine ⟨b, b + d, hb, by rw [add_dotProduct, hb, hd.1, zero_add], ?_⟩
  have pg : g.PosDef := HK.posDef_decH h
  have pb := pg.pos b hn
  have pd := pg.pos d hdn
  have pl : 0 < l := (place_temporal h).lapse_pos
  refine ne_of_eq_of_ne ?_ (show 4 * l^2 * (g.bil b b)^3 * g.bil d d ≠ 0 by positivity)
  simp only [readDet, test, Mat.bil_add_left, Mat.bil_add_right, pg.symm.bil b d, hd.2]
  ring

/-! ## Combining the ingredients

Although the original evolution is only C¹ in the knob, the
fields it produces have high regularity. We take these fields
as independent parameters to get high regularity of all inputs
to `Pulse`. The parameter thus includes the spacetime shape
(after torus extension) and a field of initial jets.
-/

abbrev Params (n : ℕ) := Shape × Fk (n+1) Fiber

theorem settings_tuned (Λ : ℝ)
    {a : P × X 3} {v : P × X 3 → Fiber} (j : CAt 20 v a)
    (h : (v a).1.PosDef) :
    Tuned 20 (fun p x => settings Λ (v (p, x))) a := by
  have hn : CAt ⊤ (Function.uncurry (HK.N Λ)) (v a) :=
    (contDiffAt_const.prodMk (contDiffAt_id (x := v a))).thenPost
      (HK.smooth_N h.det_pos Λ _)
  exact ⟨j.thenPost (hn.fderiv_right (by decide)),
    j.fst.thenPost ((place_reg h).fderiv_right (by decide)),
    j.thenPost ((speed_reg h).fderiv_right (by decide))⟩

/-- Produce true variations with optical asymptotics (`Steering`).
Depth function c noncritical at the observation point and negative on U;
U and the point contained in a common ball of radius 3. -/
public theorem steering {Λ t : ℝ} {n : ℕ} {U : Set (X 3)}
    (A : Generator Λ t n U) (c : X 3 → ℝ) (x : X 3)
    (hc : CAt 30 c x) (hn : fderiv ℝ c x ≠ 0) (neg : ∀ y ∈ U, c y < 0)
    (hr : ∃ o, U ⊆ Metric.ball o 3 ∧ x ∈ Metric.ball o 3) :
    Steering A c x := by
  obtain ⟨o, hU, hx⟩ := hr
  have : Fact ((↑(4:ℕ):ℝ)/2 < ↑(60:ℕ)) := ⟨by norm_num⟩
  have hne : gradCov c x ≠ 0 := by
    intro e
    apply hn
    ext
    rw [dgrad, e, zero_dotProduct]
    rfl
  let param (q) : Params n := (A.out q, valJet (A.enc q))
  have hp : ContinuousAt param 0 := (A.reg _ A.zero).continuousAt.prodMk
    (valJet.continuous.continuousAt.comp (A.working _ A.zero).reg.continuousAt)
  let mtx (p : Params n) := p.1.g
  let z := (param 0, X.cons t x)
  have ht : Temporal (mtx z.1 z.2) :=
    (A.ready _ A.zero _ (show t ∈ A.I from mem_of_mem_nhds A.nhds)).temp
  have inner : CAt 40 (fun y => (y.1.1, y.2)) z :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have reg : Here 21 mtx z :=
    (inner.thenPost Shape.joint_g.contDiffAt).of_le (by decide)
  have temp : ∀ᶠ y in 𝓝 z, Temporal (mtx y.1 y.2) :=
    (inner.thenPost Shape.joint.contDiffAt).continuousAt.eventually
      (open_temporal.eventually_mem ht)
  choose f hf seam null using (fun e => optics (t := t) e hc hne reg temp)
  let F (p : Params n) : Frame := ⟨settings Λ ∘ p.2, p.1.linear Λ, (f · p)⟩
  have pd : ((param 0).2 x).1.PosDef := ((A.working _ A.zero).good x).1
  have setup : SetUp t c F (param 0, x) := by
    refine ⟨?_, ?_, hf, eventually_all.mpr seam, eventually_all.mpr null⟩
    · have hle := Nat.succ_le_succ ((show 20 ≤ 190 by decide).trans A.large)
      have ev := smooth_eval (E := Fiber) (gt_embed_add hle)
      have j : CAt 20 (fun y => y.1.2.val y.2) (param 0, x) :=
        (contDiffAt_snd.thenPost ev.contDiffAt).clm_apply contDiffAt_fst.snd
      exact settings_tuned Λ j pd
    · exact (inner.thenPost (Shape.joint_linear Λ _ _ ht)).of_le (by decide)
  obtain ⟨pkt, phases, flies, view, b, b', pol⟩ := blueprint (g := mtx) hx neg setup (kick _ _ _ pd)
    temp (fun _ _ => rfl)
  have pt {d : ℕ} (y : X d) :
      Tendsto (fun z => (param z.1, z.2)) (𝓝 (0, y)) (𝓝 (param 0, y)) :=
    (hp.tendsto.comp (continuous_fst.tendsto (0, y))).prodMk_nhds (continuous_snd.tendsto _)
  have beam b := steering_of_packets (A := A) hx hU (pkt b ∘ param)
    (fun y hy => (pt y).eventually (flies b y hy).1)
    (fun y hy => (pt (X.cons t y)).eventually (flies b y hy).2)
    ((pt (X.cons t x)).eventually (view b))
  obtain ⟨W, hW, h⟩ := beam b
  obtain ⟨W', hW', h'⟩ := beam b'
  obtain ⟨D, hD, Z, hZ, hp⟩ := mem_nhds_prod_iff.mp ((pt (X.cons t x)).eventually pol)
  refine ⟨W ∩ (W' ∩ Z), inter_mem hW (inter_mem hW' hZ), ?_⟩
  filter_upwards [h, h', hD] with q h h' hd
  exact ⟨_, _, ⟨h.1.mono inter_subset_left,
    h'.1.mono (inter_subset_right.trans inter_subset_left),
    (phases b' _).1.trans (phases b _).1.symm, (phases b' _).2.trans (phases b _).2.symm,
    fun y hy => @hp (q,y) ⟨hd, hy.2.2⟩⟩,
    fun y hy => h.2 y hy.1⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Pulse
