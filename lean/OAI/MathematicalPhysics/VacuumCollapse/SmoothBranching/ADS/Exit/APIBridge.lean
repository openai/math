module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchUpdate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The exit slab in propagation out of the core

ADd3–ADe, also the analogous exit in ADS.

This file fixes the overlap region between the compact-conformal part and
the long-leg wave propagation. In the exit slab:

* Coordinates are Cartesian (`Canvas`, **core units** with time centered
  at the origin). The construction is always outward-oriented, so here
  “future” may mean towards the physical past.
* Times from R to 4R (marker at 2R). R is infinite; it can be taken quite
  small relative to the later scales.
* Full spatial disk through the conformal boundary, or the portion through
  a prescribed retarded time window, with margins.
* A solution in this chart, with conormal bounds to initialize propagation.
  At the marker we can cut into two pieces on opposite sides. We retain
  spacelike chart collars for joining these.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- A radiation window; fixed geometry as scales vary. -/
structure Band where
  /-- When true, propagate on full disks, not just in the window. -/
  full : Bool
  /-- In the early agreement collar with the exterior. -/
  early : ℝ
  /-- Upper end (with additional room of order `gap` for estimates). -/
  hi : V 3 → ℝ
  gap : ℝ

/-- Exit chart. -/
structure Cabin where
  R : ℝ
  /-- Compact representative (through the wall). -/
  g : Rep

/-- Retarded time, core Cartesian coordinates. -/
def ret (p : V 4) : ℝ := p 0 - rad (sp p)

namespace Band

variable (b : Band)

structure Ok : Prop where
  pos : 0 < b.gap
  small : b.gap ≤ 1
  cd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ b.hi x
  dir_eq : ∀ x, b.hi (dir x) = b.hi x
  before : ∀ x, x ≠ 0 → b.early + 10 ≤ b.hi x

/-- When applying long-range estimates, translate time to have t−r≥1. -/
def shift : ℝ := 1 - b.early

def shifted (p : V 4) : V 4 := p + tx b.shift 0

def unshifted (p : V 4) : V 4 := p + tx (-b.shift) 0

/-- The part seen up to the indicated retarded time.
At large times the vertex is automatically excluded. -/
def test (extra : ℝ) (p : V 4) : Prop :=
  ret p ≤ b.hi (dir (sp p)) + extra

def zone (extra : ℝ) (p : V 4) : Prop :=
  b.full = true ∨ b.test extra p

end Band

/-! ## The exit chart -/

/-- Radiation measurement on the physical representative (in core units).
Projection onto the transverse screen removes longitudinal terms. -/
def screenSignal (g : Rep) (p : V 4) : Mat 3 3 :=
  rad (sp p) • scrTF (dir (sp p)) (pd 0 g p)

/-- Density readout for a full-disk propagation. Use at unit angles. -/
def rawExitDensity (R early : ℝ) (g : Rep) (θ : V 3) : ℝ :=
  ∫ u in early..R / 20, scrSq (screenSignal g (tx (2 * R) ((2 * R - u) • θ)))

/-- Compare the signal against prescribed news given as a function
of retarded time and unit angle. -/
def signalError (g : Rep) (news : V 4 → Mat 3 3) (p : V 4) : Mat 3 3 :=
  screenSignal g p - news (tx (ret p) (dir (sp p)))

section Slab

variable [Request] [Design]

namespace Cabin

variable [Moment] (c : Cabin)

def physical : Rep := Canvas.phys m c.g

/-- Same, in time-shifted coordinates. -/
def lrG (b : Band) : Rep := Canvas.shift (-b.shift) c.physical

def slab (b : Band) : Set (V 4) :=
  {p ∈ Canvas.ball m | p 0 ∈ Icc c.R (4 * c.R) ∧ b.zone (8 * b.gap) p}

def seam (b : Band) : Set (V 4) :=
  {p ∈ Canvas.ball m | p 0 = 2 * c.R ∧ b.zone (4 * b.gap) p}

/-- Update the exterior (in macro coordinates), keeping the core. -/
def over (y : Rep) (p : V 4) : Mat 4 4 :=
  if m * rad (sp p) ≤ 300 * r0 then c.g p else y (m • p)

def port (b : Band) (y : Rep) : Port where
  W := Canvas.wall m (c.over y)
  S := c.seam b
  t p := p 0 - 2 * c.R

def signal : V 4 → Mat 3 3 := screenSignal c.physical

def gapFun (news : V 4 → Mat 3 3) (p : V 4) : Mat 3 3 :=
  c.signal p - news (tx (ret p) (dir (sp p)))

def density (b : Band) : V 3 → ℝ := rawExitDensity c.R b.early c.physical

/-- The exit chart has been continued through the whole slab of interest.
Agreement on the early collar is exact as germs (including at boundary points). -/
structure Ok (b : Band) (k : ℕ∞ω) (ext : Rep) : Prop where
  R_pos : 0 < c.R
  valid : ∀ p ∈ c.slab b, ∀ᶠ q in 𝓝[Canvas.ball m] p, Canvas.Valid m k c.g q
  agree : ∀ p ∈ c.slab b, ret p ≤ b.early + 3 →
    c.g =ᶠ[𝓝 p] Canvas.dilate m ext

end Cabin

/-! ## Estimates -/

variable [Scene]

/-- The exit radius dominates h-polynomial losses; the launch radius in
macro units remains tiny even allowing R-polynomial losses. -/
structure GoodR (R : Hy ℝ) : Prop where
  positive : Ev (0 < R)
  large : 1 ≺[Budget.poly 0 h⁻¹] R
  small : r0 ≺[Budget.poly 0 R] 1

open Past

/-- Degree-one future decay of the metric deviation, degree-two for
the wave gauge field. Here chart derivatives are conormal derivatives
(geometric-scale derivatives tangential to the cone; retarded derivatives
weighted on the retarded distance scale). -/
def ExitBounds (k : ℕ∞ω) (b : Band) (R : Hy ℝ) (g : Hy Rep)
    (p : Hy (V 4)) : Prop :=
  let γ : Hy Rep := Canvas.shift (-b.shift) g
  ∀ n : ℕ, (n : ℕ∞ω) + 1 ≤ k →
    JetAt (.poly 0 h⁻¹) n R⁻¹ (LR.dev γ ∘ LR.chart (b.shifted p)) 0 ∧
    JetAt (.poly 0 h⁻¹) n (R⁻¹ ^ 2) (LR.H γ ∘ LR.chart (b.shifted p)) 0

/-- Readiness for further propagation. `ext` is a possibly varying exterior
representative, in macro units. -/
structure Ready (k : ℕ∞ω) (ext : Hy Rep) (b : Band) (c : Hy Cabin) : Prop where
  band_ok : b.Ok
  low : 100 ≤ k
  high : k ≤ ∞
  radius : GoodR c.R
  ok : Ev (c.Ok b k ext)
  bounds : ∀ p : Hy (V 4), Ev (p ∈ c.slab b) → Ev (b.early ≤ ret p) →
    ExitBounds k b c.R c.physical p

/-- The error in the radiation measurement tends to zero in conormal jets. -/
def ClearSignal (k : ℕ∞ω) (b : Band) (g : Hy Rep)
    (news : V 4 → Mat 3 3) (p : Hy (V 4)) : Prop :=
  ∀ n : ℕ, (n : ℕ∞ω) + 1 ≤ k → ∃ a : Hy ℝ, a ≺ 1 ∧
    LR.J n a (signalError g news ∘ b.unshifted) (b.shifted p)

/-- Emits the prescribed radiation throughout the window (and through
the exit slab). Absence of radiation very early is controlled separately
by exact agreement with the exterior. -/
def Emits (k : ℕ∞ω) (b : Band) (c : Hy Cabin)
    (news : V 4 → Mat 3 3) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ c.slab b) → Ev (b.early ≤ ret p) →
    Ev (b.test (8 * b.gap) p) → ClearSignal k b c.physical news p

/-- Also allow a family over a parameter set. This form is for
a smooth, full-disk propagation. -/
structure FleetReady {I : Type*} [TopologicalSpace I] (U : Set I)
    (ext : Hy Rep) (b : Band) (R : Hy ℝ) (c : Hy (I → Cabin)) : Prop where
  full : b.full = true
  common : Ev (∀ x ∈ U, (c x).R = R)
  ready : ∀ x : Hy I, Ev (x ∈ U) → Ready ∞ ext b (c x)
  cont : Ev (∀ x ∈ U, ∀ p ∈ (c x).slab b,
    TendsCAt ∞ (𝓝[U] x) (fun y => (c y).g) (c x).g p)

/-! ## Lowering regularity -/

variable {k k' : ℕ∞ω} {b : Band} {ext : Hy Rep} {c : Hy Cabin} {news : V 4 → Mat 3 3}

theorem ExitBounds.of_le {R : Hy ℝ} {g : Hy Rep} {p : Hy (V 4)} (a : ExitBounds k b R g p)
    (hle : k' ≤ k) :
    ExitBounds k' b R g p :=
  fun n hn => a n (hn.trans hle)

theorem Ready.of_le (a : Ready k ext b c) (hk : 100 ≤ k') (hle : k' ≤ k) :
    Ready k' ext b c where
  band_ok := a.band_ok
  low := hk
  high := hle.trans a.high
  radius := a.radius
  ok := by
    filter_upwards [a.ok] with i ai
    exact ⟨ai.R_pos, fun p hp => (ai.valid p hp).mono fun _ hq =>
      hq.of_le ((show (2 : ℕ∞ω) ≤ 100 by norm_num).trans hk) hle, ai.agree⟩
  bounds := fun p hp hu => (a.bounds p hp hu).of_le hle

theorem Emits.of_le (a : Emits k b c news) (hle : k' ≤ k) :
    Emits k' b c news :=
  fun p hp hu ht n hn => a p hp hu ht n (hn.trans hle)

end Slab

/-! ## Elementary geometry -/

theorem ret_tx (t : ℝ) (x : V 3) : ret (tx t x) = t - rad x := by
  rw [ret, tx_zero, sp_tx]

theorem continuous_ret : Continuous ret :=
  (continuous_apply 0).sub (continuous_rad.comp continuous_sp)

namespace Band

variable (b : Band) (p : V 4)

theorem sp_shifted : sp (b.shifted p) = sp p := by
  rw [shifted, sp_add, sp_tx, add_zero]

theorem time_shifted : b.shifted p 0 = p 0 + b.shift :=
  congrArg (p 0 + ·) (tx_zero _ _)

theorem ret_shifted : ret (b.shifted p) = ret p + b.shift := by
  rw [ret, sp_shifted, time_shifted, ret]
  exact add_sub_right_comm ..

theorem sp_unshifted : sp (b.unshifted p) = sp p := by
  rw [unshifted, sp_add, sp_tx, add_zero]

theorem time_unshifted : b.unshifted p 0 = p 0 - b.shift :=
  congrArg (p 0 + ·) (tx_zero _ _)

theorem ret_unshifted : ret (b.unshifted p) = ret p - b.shift := by
  rw [ret, sp_unshifted, time_unshifted, ret]
  exact sub_right_comm ..

theorem unshifted_shifted : b.unshifted (b.shifted p) = p := by
  rw [← tx_sp (b.unshifted _), time_unshifted, sp_unshifted, time_shifted, sp_shifted,
      add_sub_cancel_right, tx_sp]

theorem shifted_unshifted : b.shifted (b.unshifted p) = p := by
  rw [← tx_sp (b.shifted _), time_shifted, sp_shifted, time_unshifted, sp_unshifted,
      sub_add_cancel, tx_sp]

variable {b p}

theorem test.mono {A B : ℝ} (h : b.test A p) (hle : A ≤ B) : b.test B p :=
  le_trans h (by gcongr)

theorem zone.mono {A B : ℝ} (h : b.zone A p) (hle : A ≤ B) : b.zone B p :=
  h.imp_right (fun h => h.mono hle)

theorem Ok.bdd (h : b.Ok) : ∃ C, ∀ x, |b.hi x| ≤ C := by
  have hc : ContinuousOn b.hi {x | rad x = 1} := by
    intro x hx
    have hne : x ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm hx))
    exact (h.cd x hne).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_rad_eq 1).exists_bound_of_continuousOn hc
  refine ⟨max C |b.hi 0|, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · exact le_max_right ..
  rw [← h.dir_eq x, ← Real.norm_eq_abs]
  exact le_max_of_le_left (hC _ (rad_dir hne))

/-- Compactness restricted to the band, at late times. -/
theorem Ok.compact_zone (h : b.Ok) {C A : ℝ} (hi : ∀ x, b.hi x ≤ C)
    {K : Set (V 4)} (hK : IsCompact K) (late : ∀ q ∈ K, C + A < q 0) :
    IsCompact {q ∈ K | b.zone A q} := by
  by_cases hf : b.full = true
  · simpa only [zone, hf, true_or, and_true, ofPred_mem_eq] using hK
  let U := {q ∈ K | ret q ≤ C + A}
  have hc : ContinuousOn (fun q => b.hi (sp q) + A) U := by
    intro q hq
    have hq' : q 0 - rad (sp q) < q 0 := lt_of_le_of_lt hq.2 (late q hq.1)
    have cd := h.cd _ (rad_pos_iff.mp (sub_lt_self_iff _ |>.mp hq'))
    exact ((cd.continuousAt.comp continuous_sp.continuousAt).add
      continuousAt_const).continuousWithinAt
  have he : {q ∈ K | b.zone A q} = {q ∈ U | ret q ≤ b.hi (sp q) + A} := by
    ext q
    simp only [mem_ofPred_eq, zone, test, or_iff_right hf, h.dir_eq]
    exact ⟨fun hq => ⟨⟨hq.1, hq.2.trans (by gcongr; apply hi)⟩, hq.2⟩,
      fun hq => ⟨hq.1.1, hq.2⟩⟩
  rw [he]
  have hU : IsClosed U :=
    hK.isClosed.isClosed_le continuous_ret.continuousOn continuousOn_const
  exact hK.of_isClosed_subset (hU.isClosed_le continuous_ret.continuousOn hc)
    (fun _ hq => hq.1.1)

end Band

variable [Request] [Design]

namespace Cabin

section

variable [Moment] {c : Cabin} {y : Rep} {p : V 4}

theorem over_inner (hp : m * rad (sp p) < 300 * r0) :
    c.over y =ᶠ[𝓝 p] c.g := by
  have hc : ContinuousAt (fun q => m * rad (sp q)) p :=
    (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hp)] with q hq using ite_eq_left (le_of_lt hq)

theorem over_outer (hp : 300 * r0 < m * rad (sp p)) :
    c.over y =ᶠ[𝓝 p] Canvas.dilate m y := by
  have hc : ContinuousAt (fun q => m * rad (sp q)) p :=
    (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with q hq using ite_eq_right (not_le_of_gt hq)

theorem over_congr (he : c.g =ᶠ[𝓝 p] Canvas.dilate m y) :
    c.over y =ᶠ[𝓝 p] c.g ∧ c.over y =ᶠ[𝓝 p] Canvas.dilate m y := by
  have e : c.over y =ᶠ[𝓝 p] c.g := he.mono fun q hq => by
    simp only [over, hq, Canvas.dilate, ite_self]
  exact ⟨e, e.trans he⟩

theorem seam_subset {b : Band} (hR : 0 ≤ c.R) (hgap : 0 ≤ b.gap) :
    c.seam b ⊆ c.slab b := by
  rintro q ⟨hq, ht, hz⟩
  refine ⟨hq, ?_, hz.mono (by gcongr; norm_num)⟩
  rw [ht]
  constructor <;> linarith only [hR]

end

end Cabin

/-- The marker port can also be used with a changed exterior (contract;
after diagonalization). -/
class ReadyAPI [Scene] : Prop where
  update {k : ℕ∞ω} {ext : Hy Rep} {b : Band} {c : Hy Cabin}
    (h : Ready k ext b c) :
    Ev (∀ y, Move ext y →
      (Cabin.Ok ⟨c.R, c.over y⟩ b k y) ∧ (c.port b y).Ok k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
