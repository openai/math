module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.ControlLoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Circuit badge

At a single geometric site: successful smooth relay tests with uniform cost,
with kernels really giving retarded phase readings. This warrant will suffice for
the macro phase-feedback solve in a WKB construction.

## A finite cabinet of devices with echoes

Low definitions for certifying smooth circuit behavior on a fixed test (PRS IV.C).
Each echo kernel will capture an exact retarded interaction, possibly tapered in the
distant future. We always use a **finite** sum of kernels here; the window size will
be fixed only when synthesizing actual wave solutions.

The wiring includes a choice whether to use the border; this adds one state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Stab.Port.Control Stab.Port.Control.Loop Ultra
open MeasureTheory Filter
open scoped ContDiff FastInstances Topology

/-! ## A smooth angular test -/

private def box (x : ℝ) : ℝ := Real.smoothTransition (2 - x ^ 2)

/-- A smooth desk cutoff equal to one on the unit ball. -/
def clip (l : Desk) : ℝ := box l.1 * box (l.2 0) * box (l.2 1)

private theorem box_one {x : ℝ} (hx : ‖x‖ ≤ 1) : box x = 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [Real.norm_eq_abs, sq_abs, one_pow] at h
  exact Real.smoothTransition.one_of_one_le (by linarith only [h])

private theorem box_zero {x : ℝ} (hx : 2 < ‖x‖) : box x = 0 := by
  have h := pow_le_pow_left₀ (by norm_num) hx.le 2
  rw [Real.norm_eq_abs, sq_abs] at h
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [h])

theorem clip_one {l : Desk} (hl : ‖l‖ ≤ 1) : clip l = 1 := by
  have h₁ := (norm_fst_le l).trans hl
  have h₂ (i : Fin 2) := (norm_le_pi_norm l.2 i).trans ((norm_snd_le l).trans hl)
  rw [clip, box_one h₁, box_one (h₂ 0), box_one (h₂ 1), one_mul, one_mul]

theorem clip_cd : ContDiff ℝ ∞ clip := by
  have hc : ContDiff ℝ ∞ box :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow 2))
  unfold clip
  exact ((hc.comp contDiff_fst).mul
    (hc.comp ((contDiff_apply ℝ ℝ _).comp contDiff_snd))).mul
    (hc.comp ((contDiff_apply ℝ ℝ _).comp contDiff_snd))

theorem clip_support : Function.support clip ⊆ Metric.closedBall 0 2 := by
  intro l hl
  have h {x} (hx : box x ≠ 0) : ‖x‖ ≤ 2 :=
    le_of_not_gt (fun e => hx (box_zero e))
  obtain ⟨h₀, h₁⟩ := mul_ne_zero_iff.mp (show clip l ≠ 0 from hl)
  obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.mp h₀
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le (h h₂) ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_)
  intro i
  fin_cases i
  · exact h h₃
  · exact h h₁

theorem clip_compact : HasCompactSupport clip :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) clip_support

private def skyTest (w : V 2) : ℝ := w 0 * w 1

/-- Fixed choice of smooth desk function with mixed sky derivative one at center.
It only has to take its prescribed physical values on the duty. -/
def stamp (l : Desk) : ℝ := clip l * skyTest l.2

private theorem skyTest_cd : ContDiff ℝ ∞ skyTest :=
  (contDiff_apply ℝ ℝ _).mul (contDiff_apply ℝ ℝ _)

theorem stamp_cd : ContDiff ℝ ∞ stamp :=
  clip_cd.mul (skyTest_cd.comp contDiff_snd)

theorem stamp_compact : HasCompactSupport stamp :=
  clip_compact.mul_right

private theorem skyTest_mixed : mixed skyTest = 1 := by
  have d₁ : pd 1 skyTest = fun w => w 0 := by
    funext w
    have hp (i : Fin 2) : DifferentiableAt ℝ (fun z : V 2 => z i) w :=
      ((contDiff_apply ℝ ℝ i (n := 1)).differentiable one_ne_zero).differentiableAt
    unfold skyTest
    rw [pd_fun_mul (hp 0) (hp 1), pd_proj, pd_proj, ite_eq_right (by decide),
      ite_eq_left rfl, zero_mul, zero_add, mul_one]
  have hc : ContDiffAt ℝ 2 skyTest (0 : V 2) :=
    skyTest_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
  rw [mixed, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ skyTest) 0 (Pi.single 0 1) (Pi.single 1 1) = 1
  rw [← pd_pd_eq hc, d₁, pd_proj, ite_eq_left rfl]

theorem stamp_mixed : mixed (fun w => stamp (0, w)) = 1 := by
  have he : (fun w => stamp (0, w)) =ᶠ[𝓝 (0 : V 2)] skyTest := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : V 2) zero_lt_one] with w hw
    rw [stamp, clip_one, one_mul]
    rw [Prod.norm_def]
    exact max_le (norm_zero.le.trans zero_le_one) (mem_closedBall_zero_iff.mp hw)

  unfold mixed
  rw [(he.iteratedFDeriv (𝕜 := ℝ) (n := 2)).eq_of_nhds]
  exact skyTest_mixed

/-! ## Wiring -/

@[expose] section

/-- Array of kernels; `k i j e` reads on echo `e` of port `i` an emission at port `j`.
The zero-echo kernel on the diagonal operates from earlier proper time to later. -/
abbrev Kernels (ι : Type) := ι → ι → ℕ → Desk × Desk → ℝ

variable {ι : Type}

/-- Direct self kernel. -/
def earlyKernel (k : Kernels ι) (i : ι) : Cross := fun l => k i i 0 l

/-- Indices in the smoothed cross-interaction. -/
def crossRange (N : ℕ) (i j : ι) : Finset ℕ :=
  open scoped Classical in
  (Finset.range N).filter fun e => ¬(i = j ∧ e = 0)

theorem mem_crossRange {N : ℕ} {i j : ι} {e : ℕ} :
    e ∈ crossRange N i j ↔ e < N ∧ ¬(i = j ∧ e = 0) := by
  classical
  rw [crossRange, Finset.mem_filter, Finset.mem_range]

/-- Finite cross-interaction at the given twist. -/
def crossKernel (k : Kernels ι) (z : ℂ) (N : ℕ) (i j : ι) : Cross :=
  ∑ e ∈ crossRange N i j, (z ^ e)⁻¹ • (fun l => (k i j e l : ℂ))

/-- Positions and device settings. -/
structure Cabinet (ι : Type) where
  active : Finset ι
  pin : Option ι
  width : ι → ℝ
  h : ι → ℝ
  device : ι → Device
  beat : ℝ → ℝ

namespace Cabinet

variable (p : Cabinet ι)

/-- Gain after scaling the bare device. -/
def gain (i : ι) : ℝ := -(p.h i ^ 4)

/-- Input column profile. -/
def col (i : ι) : Desk → ℝ :=
  open scoped Classical in
  if p.pin = some i then stamp else 0

/-- Observation of the emitted densities. In border mode this pins a moment
at a single port. -/
def obs (Z : ι → Desk → ℝ) : ℝ :=
  match p.pin with
  | none => 0
  | some i => (p.gain i)⁻¹ * ∫ l, stamp l * Z i l

/-- Clock width equals sky cap width. The beat is common in rescaled time. -/
def jack (k : Kernels ι) (i : ι) : Jack where
  L := p.device i
  h := p.h i
  δ := p.width i
  r := p.width i
  g := p.gain i
  c := p.beat
  S := earlyKernel k i

/-- The board for the smooth loop. The one-dimensional "state" is just
the possible defect. -/
def board (k : Kernels ι) (z : ℂ) (N : ℕ) : Board ι Unit where
  active := p.active
  jack := p.jack k
  K := crossKernel k z N
  C i _ l := p.col i l
  E _ i := (-(p.gain i : ℂ)⁻¹) • (fun l => (p.col i l : ℂ))
  D _ _ := match p.pin with
    | none => 1
    | some _ => 0

/-- Ordinary finite-order certificate, uniform over chosen station settings.
The conclusion `margin` will be used to force defect signs. The bracket size
`C` and order `j` do not have to dominate inverse *device widths*. -/
structure Cert (k : Kernels ι) (z : ℂ) (N j : ℕ) (C : ℝ) (M : ℂ → Prop) : Prop where
  card : (p.active.card : ℝ) ≤ C
  pin {i : ι} : p.pin = some i →
    i ∈ p.active ∧ p.gain i ≠ 0 ∧ |(p.gain i)⁻¹| ≤ C
  h (i : ι) : i ∈ p.active → |p.h i| ≤ C
  ready : (p.board k z N).Ready C 1
  early (i : ι) : i ∈ p.active → ∀ x, jnorm j (earlyKernel k i) x ≤ C
  cross (i : ι) : i ∈ p.active → ∀ i' ∈ p.active,
    ∀ x, jnorm j (crossKernel k z N i i') x ≤ C
  good : ∃ B : ℝ, |B| ≤ C ∧ ∃ η, (p.board k z N).Good B η
  margin : p.pin ≠ none → ∀ y q, (p.board k z N).Plays 0 1 y q → M (q ())

end Cabinet
end

end
end

/-! ## Site warrants -/

@[expose] public section
noncomputable section

open Stab.Port.Control Replay

/-- Canonical device and beat through the circuit. -/
structure Supply where
  device : ℝ → Device
  beat : ℝ → ℝ

structure Supply.Good (d : Supply) : Prop where
  clock : Device.Duty d.beat
  spec (r : ℝ) : 0 < r → r ≤ 1 →
    (d.device r).Nice r ∧ (d.device r).Test (-1) d.beat r

/-- Cabinet, independent of the spectral parameter. -/
def install (l : Supply) (s : Site) (n : ℕ) (d : Bool → ℝ) (side border : Bool) :
    Cabinet UnitID where
  active := s.fund side
  pin := if border then some ⟨⟨n, 0, false⟩, side, false⟩ else none
  width := s.width
  h := s.power d
  device i := l.device (s.width i)
  beat := l.beat

/-- Taper squared as used in actual retarded windows. -/
def fade (s : Site) (i : UnitID) (t : ℝ) : ℝ := (veil (i.slot + s.wait i) t)^2

structure Sends (P : Signal.Forecast) (s : Site) (side : Bool)
    (R : ℝ) (k : Kernels UnitID) : Prop where
  aperture (i : UnitID) : i ∈ s.fund side → duty (s.width i) (s.width i) ⊆ Metric.ball 0 R
  sends (j i : UnitID) (e : ℕ) : j ∈ s.fund side → i ∈ s.fund side →
    Signal.Sends (s.way.met side) P
      (s.node i) (s.node (j.shift (e * s.ticks))) (decide (j = i ∧ e = 0))
      (fade s i) R (k j i e)

/-- Ordinary certificate at order `j`. Applies on separating bands and
the bordered interval when the site and amplitudes fit the test criterion.
The successful interaction kernels work for *all* finite lag window lengths from two on. -/
def Tested (n : ℕ) (t : unitInterval) (j : ℕ) (D C : ℝ) (s : Site)
    (P : Bool → Signal.Forecast) : Prop :=
  ∀ (d : Bool → ℝ) (side border : Bool) (z : ℂ), Test n s.ticks t D s.height d border z →
    ∃ R : ℝ, ∃ k, Sends (P side) s side R k ∧
      ∀ l : Supply, l.Good → ∀ N, 2 ≤ N →
        (install l s n d side border).Cert k z N j C (Margin s.ticks D z)

/-- The relay-test warrant in both chambers of the site. -/
def Badge (n : ℕ) (t : unitInterval) (j : ℕ) (D C : ℝ) (s : Site) : Prop :=
  Tested n t j D C s (fun b => Boiler.Pof b s.g s.T)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit
