module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Profile
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Program
public import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Tropical.DiffRules.Diff

/-!
# Clock centers

Fix a gate `a`. To make a pulse centered at `c ≥ a`, use the
flag-shifted reference frame and its clock T. Allow centers a
little past finish, extending the clock linearly; refer such
centers to the geometry at finish. Here we quantify separation,
set the two tangent slopes and construct the compactifying
change of variables for each center. Then we compare to the ideal
pulse under a condition that both tangent slopes are snapped,
and prove localization at this level (`axial_cell` and `mixed_cell`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

namespace Program

open scoped Rates

section
variable (P : Program)

abbrev U := P.s.run.U
abbrev Ω := P.s.run.Ω
abbrev z (c) := min c P.s.run.finish
def endTime := P.s.run.finish + 1
abbrev centers (a) := Icc a P.endTime
def early (a) := a - P.s.run.gap

/-- Paying for time variation both to center and to its clipped value. -/
def spread (c t) := max (max ‖c - t‖ ‖t - P.z c‖) ‖P.L‖⁻¹

theorem spread_low (c t) :
    ‖c - t‖ ≤ P.spread c t ∧ ‖t - P.z c‖ ≤ P.spread c t ∧ ‖P.L‖⁻¹ ≤ P.spread c t := by
  unfold spread
  refine ⟨?_, ?_, ?_⟩ <;> trop []

variable (x : AsymptoticVector3)

def η (t) := (P.ref x t).shape.η
def r (t) := (P.ref x t).shape.r
def Q (t) := (P.ref x t).shape.Q
def D (t) := (P.ref x t).D
def T := (P.start x).clock

/-- Extended clock, linear continuation matching speed at finish. -/
def clock (c) := P.T x (P.z c) + (c - P.z c) * P.Q x (P.z c)

theorem z_of_le {c} (hc : c ≤ P.s.run.finish) : P.z c = c := min_eq_left hc
theorem z_of_ge {c} (hc : P.s.run.finish ≤ c) : P.z c = P.s.run.finish := min_eq_right hc

theorem clock_of_le {c} (hc : c ≤ P.s.run.finish) : P.clock x c = P.T x c := by
  simp [clock, P.z_of_le hc]

/-- Clock centered at c, in units of R/L. -/
def span (c t R) := P.L * (P.T x t - P.clock x c) / R

abbrev u (c t) := P.span x c t (P.r x (P.z c))

def pack (c t) := Profile.pack (P.u x c t)

/-- Decay factor of this passage. -/
def short (c t) := Profile.h (P.pack x c t)

def lens (c : 𝓡) : Lens := ⟨P.r x (P.z c), P.short x c⟩

/-- Freeze ratio at observation time, to get a simple
change-of-variable in center time. -/
abbrev frozen (t c) := P.span x c t (P.r x t)

/-- Idealized squared profile times clock speed factor,
normalized (up to tails) by `Profile.mass`. -/
def envelope (t c) :=
  (P.L * P.Q x (P.z c) / P.r x t) * Profile.pulse (P.frozen x t c) ^ 2

def peak (c) := P.η x (P.z c) + P.L * P.clock x c

/-- First slope (relative to the shifted flag): centers the passage. -/
def aim (c) := -(P.peak x c)⁻¹
/-- Second slope: makes the normalized tangent parameter nearly 1. -/
def follow (c) := P.aim x c - P.aim x c ^ 2 * P.r x (P.z c)

/-- Cell eligible at x,c. -/
structure Snap (c) (i : Cell) : Prop where
  mem : i ∈ P.g.keys
  first : ‖P.b i - P.aim x c‖ ≤ (‖P.L‖ ^ 10)⁻¹
  second : ‖(P.l.b i.2 - P.slope) - P.follow x c‖ ≤ (‖P.L‖ ^ 10)⁻¹

end

variable [p : Params]

/-- Centering hypotheses on one program: valid geometry and
ideal line, gate and price separation. The budget B covers the
degraded geometry **around and after the gate**, not necessarily
earlier; the pulse parameter L dominates any losses here. -/
structure Centered (P : Program) (a : 𝓡) (B : ℝ) : Prop where
  good : P.Good
  line : (Profile.ideal P.c P.d).Good Profile.I
  gate : ∃ q, P.s.run.Gate a q ∧ cost (q + 0.05) ≤ B
  ok : cost 308 ≤ B ∧ B ^ 1000000 < ‖P.L‖

namespace Centered
variable {P : Program} {a : 𝓡} {B : ℝ} (h : P.Centered a B) {c t : 𝓡}
include h

theorem run : P.s.run.Good := h.good.scene.run

theorem stop : a ≤ P.s.run.finish :=
  let ⟨_, g, _⟩ := h.gate
  (h.run.right g).le

theorem end_le : a ≤ P.endTime :=
  h.stop.trans (le_add_of_nonneg_right zero_le_one)

theorem zleft (hc : c ∈ P.centers a) : a ≤ P.z c :=
  le_min hc.1 h.stop

theorem zmem (hc : c ∈ P.centers a) : P.z c ∈ P.U :=
  let ⟨_, g, _⟩ := h.gate
  h.run.ord.out (h.run.gate g) h.run.finish ⟨h.zleft hc, min_le_right ..⟩

theorem early : P.early a ≤ a := sub_le_self _ h.run.gap_pos.le

theorem launch : P.s.run.launch < P.early a :=
  let ⟨_, g, _⟩ := h.gate
  g.start

theorem ze (hc : c ∈ P.centers a) : P.early a ≤ P.z c := h.early.trans (h.zleft hc)

omit p h in
theorem zgap (hc : c ∈ P.centers a) : ‖c - P.z c‖ ≤ 1 := by
  rcases le_total c P.s.run.finish with d | d
  · simp [z, d]
  · rw [P.z_of_ge d]
    exact (norm_mono (sub_nonneg.mpr d) (sub_le_iff_le_add'.mpr hc.2)).trans norm_one.le

theorem dist (hc : c ∈ P.centers a) (ht : t ∈ P.U) : ‖c - t‖ ≤ 1 := by
  rw [← sub_add_sub_cancel c (P.z c)]
  trop [zgap hc, h.run.dist_le (h.zmem hc) ht]

theorem shallow (ht : t ∈ P.U) (he : P.early a ≤ t) : P.s.run.depth t ≤ B :=
  let ⟨_, g, e⟩ := h.gate
  (h.run.after g ht he).trans e

variable [Separated p] {x : AsymptoticVector3} (hx : x ∈ P.Ω)
include hx

theorem tick : Tick P.s.run (P.shifted.seat x) := h.good.shifted.tick hx

theorem rpos (ht : t ∈ P.U) : 0 < P.r x t := (h.tick hx).seat.r_pos ht
theorem Qpos (ht : t ∈ P.U) : 0 < P.Q x t := (h.tick hx).seat.Q_pos ht

theorem runit (ht : t ∈ P.U) : ‖P.r x t‖ ≤ cost 308 :=
  ((h.tick hx).ratio_bound ht).trans (by tfast)

theorem bounds (ht : t ∈ P.U) :
    ‖P.r x t‖ ≤ B ∧ ‖P.D x t‖ ≤ B ∧ ‖P.Q x t‖ ≤ B ∧
      ‖P.η x t‖ ≤ B ∧ ‖P.T x t‖ ≤ B := by
  have e := (h.good.poise hx).at_time ht
  refine ⟨(h.runit hx ht).trans h.ok.1, e.D.trans ?_, e.Q.trans ?_, e.η.trans ?_,
    ((h.tick hx).clock_bound ht).trans ?_⟩ <;> trop [e.depth, h.ok]

theorem bottom (ht : t ∈ P.U) (he : P.early a ≤ t) :
    (B ^ 8)⁻¹ ≤ ‖P.r x t‖ ∧ (B ^ 8)⁻¹ ≤ ‖P.D x t‖ ∧ (B ^ 8)⁻¹ ≤ ‖P.Q x t‖ := by
  have e := (h.good.poise hx).at_time ht
  refine ⟨le_trans ?_ e.r_low, le_trans ?_ e.D_low, le_trans ?_ e.Q_low⟩ <;>
    trop [e.depth, h.ok, h.shallow ht he]

theorem ni_Q : NearlyInternalOn (P.Q x) P.U := (h.tick hx).seat.shape.fst.fst.ni
theorem ni_T : NearlyInternalOn (P.T x) P.U := (h.tick hx).seat.time.ni

theorem speed (ht : t ∈ P.U) : HasDerivWithinAt (P.T x) (P.Q x t) P.U t :=
  ((h.tick hx).seat.time_deriv ht).hasDerivWithinAt

theorem mono : StrictMonoOn (P.T x) P.U := (h.tick hx).seat.time_strict

theorem Tdiff {s} (hs : s ∈ P.U) (ht : t ∈ P.U) :
    intervalIntegral s t (P.Q x) = P.T x t - P.T x s :=
  ((h.tick hx).seat.elapsed hs ht).symm

theorem Tlip {s} (hs : s ∈ P.U) (ht : t ∈ P.U) :
    ‖P.T x t - P.T x s‖ ≤ ‖t - s‖ * B := by
  have d := h.run.ord.uIcc_subset hs ht
  rw [← h.Tdiff hx hs ht]
  exact norm_intervalIntegral_le ((h.ni_Q hx).mono d) (fun _ hu => (h.bounds hx (d hu)).2.2.1)

theorem ni_clock : NearlyInternalOn (P.clock x) (P.centers a) :=
  let z' : NearlyInternalOn P.z (P.centers a) := NearlyInternalOn.id.min (.const _)
  ((h.ni_T hx).comp z' (fun _ => h.zmem)).add
    ((NearlyInternalOn.id.sub z').mul ((h.ni_Q hx).comp z' (fun _ => h.zmem)))

theorem clock_speed (hc : c ∈ P.centers a) :
    HasDerivWithinAt (P.clock x) (P.Q x (P.z c)) (P.centers a) c := by
  have e (b) (hb : b ∈ P.centers a) : P.clock x b =
      P.T x P.s.run.finish + intervalIntegral P.s.run.finish b (fun v => P.Q x (P.z v)) := by
    rcases le_total b P.s.run.finish with d | d
    · have bm := h.zmem hb
      rw [P.z_of_le d] at bm
      rw [P.clock_of_le x d,
        intervalIntegral_congr (g := P.Q x), h.Tdiff hx h.run.finish bm]
      · abel
      intro v hv
      rw [uIcc_of_ge d] at hv
      dsimp only
      rw [P.z_of_le hv.2]
    · rw [clock, P.z_of_ge d, intervalIntegral_congr (g := fun _ => P.Q x P.s.run.finish),
        intervalIntegral_const, smul_eq_mul]
      intro v hv
      rw [uIcc_of_le d] at hv
      dsimp only
      rw [P.z_of_ge hv.1]
  have z' : NearlyInternalOn P.z (P.centers a) := NearlyInternalOn.id.min (.const _)
  have n := (h.ni_Q hx).comp z' (fun _ => h.zmem)
  have f : P.s.run.finish ∈ P.centers a := ⟨h.stop, le_add_of_nonneg_right zero_le_one⟩
  exact ((hasDerivWithinAt_intervalIntegral ordConnected_Icc n f hc).const_add _).congr e (e c hc)

variable (hc : c ∈ P.centers a)
include hc

theorem drift (ht : t ∈ P.U) :
    ‖P.r x t - P.r x (P.z c)‖ ≤ B * ‖t - P.z c‖ ∧
    ‖P.D x t - P.D x (P.z c)‖ ≤ B * ‖t - P.z c‖ ∧
    ‖P.η x t - P.η x (P.z c)‖ ≤ B * ‖t - P.z c‖ := by
  have g := h.tick hx
  have z := h.zmem hc
  refine ⟨h.run.lip g.seat.r ht z (fun _ _ _ hv hw => (g.poise hv hw).r.trans ?_),
    h.run.lip g.seat.shape.snd ht z (fun _ _ _ hv hw => (g.poise hv hw).D.trans ?_),
    h.run.lip g.seat.shape.fst.snd ht z (fun _ _ _ hv hw => (g.poise hv hw).η.trans ?_)⟩ <;>
    trop [h.run.one_le hv, h.ok]

theorem clock_bounds :
    ‖P.clock x c‖ ≤ B ∧ (B ^ 8)⁻¹ ≤ ‖P.clock x c‖ := by
  have z := h.zmem hc
  have e : 0 < P.T x (P.z c) := by
    have f : P.T x P.s.run.launch = 0 := (h.tick hx).time_start
    exact f ▸ h.mono hx h.run.launch z (h.launch.trans_le (h.ze hc))
  have g := mul_nonneg (sub_nonneg.mpr (show P.z c ≤ c from min_le_left ..))
    (h.Qpos hx z).le
  rw [clock, norm_add_of_nonneg e.le g]
  obtain ⟨q, a', w⟩ := h.gate
  refine ⟨by trop [h.bounds hx z, zgap hc, h.ok], le_max_of_le_left ?_⟩
  apply le_trans _ ((h.tick hx).time_low a' z (h.zleft hc))
  trop [h.ok, w]

theorem peak :
    ‖P.peak x c‖ ≤ B * ‖P.L‖ ∧ ‖P.L‖ / B ^ 8 ≤ ‖P.peak x c‖ := by
  unfold Program.peak
  constructor <;> trop [h.ok, h.bounds hx (h.zmem hc), h.clock_bounds hx hc]

theorem aim :
    ‖P.aim x c‖ ≤ B ^ 8 / ‖P.L‖ ∧ (B * ‖P.L‖)⁻¹ ≤ ‖P.aim x c‖ := by
  unfold Program.aim
  constructor <;> trop [h.peak hx hc, h.ok]

theorem follow : ‖P.follow x c‖ ≤ B ^ 8 / ‖P.L‖ := by
  unfold Program.follow
  trop [h.aim hx hc, h.bounds hx (h.zmem hc), h.ok]

omit hc in
/-- Can't lose clock separation by the extension: either we
straddle z, or we're testing the very small right overhang. -/
private theorem leg (ht : t ∈ P.U) :
    ‖P.T x t - P.T x (P.z c)‖ ≤ max ‖P.T x t - P.clock x c‖ ‖P.L‖⁻¹ := by
  rcases le_total c P.s.run.finish with d | d
  · rw [P.clock_of_le x d, P.z_of_le d]
    exact le_max_left ..
  rw [clock, P.z_of_ge d]
  rcases le_total t P.s.run.finish with f | f
  · apply le_max_of_le_left
    rw [norm_sub_rev, norm_sub_rev (P.T x t)]
    exact norm_mono (sub_nonneg.mpr ((h.mono hx).monotoneOn ht h.run.finish f))
      (sub_le_sub_right (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr d) (h.Qpos hx h.run.finish).le)) _)
  · apply le_max_of_le_right
    trop [h.run.extra _ ht f, h.Tlip hx h.run.finish ht, h.ok, h.good.high]

theorem separated (ht : t ∈ P.U) :
    P.spread c t ≤ B ^ 10 * max ‖P.T x t - P.clock x c‖ ‖P.L‖⁻¹ := by
  have z := h.zmem hc
  have d : ‖t - P.z c‖ ≤ B ^ 10 * ‖P.T x t - P.T x (P.z c)‖ := by
    apply ((h.tick hx).inverse (Route.at_depth z) ht).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    trop [h.ok, h.shallow z (h.ze hc), (h.run.depth _ z).1]
  have e : (c - P.z c) * P.Q x (P.z c) =
      P.T x t - P.T x (P.z c) - (P.T x t - P.clock x c) := by
    rw [clock]; ring
  unfold spread
  rw [← sub_sub_sub_cancel_right c t (P.z c)]
  trop [h.leg hx (c := c) ht, d, h.bottom hx z (h.ze hc), h.ok, congrArg (‖·‖) e]

omit hx in
theorem spread (ht : t ∈ P.U) : P.spread c t ≤ 1 := by
  unfold Program.spread
  trop [h.dist hc ht, h.run.dist_le ht (h.zmem hc), h.good.low]

theorem far (ht : t ∈ P.U) {R : 𝓡} (hr : R ≠ 0) (rb : ‖R‖ ≤ B) :
    ‖Profile.h (Profile.pack (P.span x c t R))‖ * P.spread c t ≤ B ^ 12 / ‖P.L‖ := by
  rw [Profile.norm_h, span]
  trop [h.separated hx hc ht, h.ok, norm_pos_iff.mpr hr, rb]

/-- Decay factor pays for time variation. Decisive when the
final bound must be integrable in the center even after multiplying
by a factor comparable to L for axial pulse normalization. -/
theorem localize (ht : t ∈ P.U) :
    ‖P.short x c t‖ * P.spread c t ≤ B ^ 12 / ‖P.L‖ :=
  let z := h.zmem hc
  h.far hx hc ht (h.rpos hx z).ne' (h.bounds hx z).1

theorem early_short (ht : t ∈ P.U) (he : t ≤ P.early a) :
    ‖P.short x c t‖ ≤ B ^ 14 / ‖P.L‖ := by
  have e := norm_mono h.run.gap_pos.le
    (show P.s.run.gap ≤ c - t from le_sub_comm.mp
      (he.trans (sub_le_sub_right hc.1 _)))
  trop [e, h.run.gap, h.localize hx hc ht, P.spread_low c t, h.ok]

theorem u_nonpos (ht : t ∈ P.U) (he : t ≤ P.z c) :
    P.u x c t ≤ 0 := by
  have z := h.zmem hc
  have e : P.T x t ≤ P.clock x c :=
    le_add_of_le_of_nonneg ((h.mono hx).monotoneOn ht z he)
      (mul_nonneg (sub_nonneg.mpr (min_le_left ..)) (h.Qpos hx z).le)
  unfold u span
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h.good.pos.le (sub_nonpos.mpr e)) (h.rpos hx z).le

theorem span_nonneg (ht : t ∈ P.U) (hd : c ≤ P.s.run.finish) (he : c ≤ t)
    {R : 𝓡} (hR : 0 ≤ R) : 0 ≤ P.span x c t R := by
  have z := h.zmem hc
  rw [P.z_of_le hd] at z
  rw [span, P.clock_of_le x hd]
  exact div_nonneg (mul_nonneg h.good.pos.le
    (sub_nonneg.mpr ((h.mono hx).monotoneOn z ht he))) hR

theorem wide (ht : t ∈ P.U) (hd : ‖P.s.run.gap‖ ≤ ‖c - t‖) :
    ‖P.L‖ / B ^ 14 ≤ ‖P.span x c t (P.r x t)‖ := by
  unfold span
  trop [hd, h.separated hx hc ht, P.spread_low c t, h.run.gap, h.ok,
    norm_pos_iff.mpr (h.rpos hx ht).ne', (h.bounds hx ht).1]

omit hc in
theorem left_span (ht : t ∈ P.U) (he : a + P.s.run.gap ≤ t) :
    0 ≤ P.span x a t (P.r x t) ∧ ‖P.L‖ / B ^ 14 ≤ ‖P.span x a t (P.r x t)‖ := by
  have m : a ∈ P.centers a := left_mem_Icc.mpr h.end_le
  constructor
  · exact h.span_nonneg hx m ht h.stop ((le_add_of_nonneg_right h.run.gap_pos.le).trans he)
      (h.rpos hx ht).le
  · apply h.wide hx m ht
    rw [norm_sub_rev]
    exact norm_mono h.run.gap_pos.le (le_sub_iff_add_le'.mpr he)

omit hc in
theorem right_span (ht : t ∈ P.U) :
    P.span x P.endTime t (P.r x t) ≤ 0 ∧
      ‖P.L‖ / B ^ 14 ≤ ‖P.span x P.endTime t (P.r x t)‖ := by
  have f := h.run.finish
  have p := h.Qpos hx f
  constructor
  · rw [span, clock, endTime, P.z_of_ge (le_add_of_nonneg_right zero_le_one),
      add_sub_cancel_left, one_mul]
    apply div_nonpos_of_nonpos_of_nonneg _ (h.rpos hx ht).le
    apply mul_nonpos_of_nonneg_of_nonpos h.good.pos.le
    rw [sub_nonpos]
    rcases le_total t P.s.run.finish with d | d
    · exact le_add_of_le_of_nonneg ((h.mono hx).monotoneOn ht f d) p.le
    · rw [← sub_le_iff_le_add']
      apply le_of_lt (col_lt p.le ?_)
      trop [h.run.extra _ ht d, h.Tlip hx f ht, h.bottom hx f (h.early.trans h.stop),
        h.ok, h.good.high]
  · apply h.wide hx (right_mem_Icc.mpr h.end_le) ht
    rw [endTime, show P.s.run.finish + 1 - t = 1 - (t - P.s.run.finish) by ring]
    rcases le_total t P.s.run.finish with d | d
    · have w : 1 ≤ 1 - (t - P.s.run.finish) := by
        rw [sub_eq_add_neg]
        exact le_add_of_nonneg_right (neg_nonneg.mpr (sub_nonpos.mpr d))
      trop [norm_mono zero_le_one w, h.run.gap]
    · trop [h.run.extra _ ht d, h.run.gap]

omit hc

theorem ni_frozen (t) : NearlyInternalOn (P.frozen x t) (P.centers a) :=
  ((NearlyInternalOn.const _).mul ((NearlyInternalOn.const _).sub (h.ni_clock hx))).div_const _

theorem ni_envelope (t) : NearlyInternalOn (P.envelope x t) (P.centers a) :=
  let n := (h.ni_Q hx).comp (NearlyInternalOn.id.min (.const _)) (fun _ => h.zmem)
  (((NearlyInternalOn.const _).mul n).div_const _).mul
    ((Profile.pulse_ni.comp (h.ni_frozen hx t) (mapsTo_univ ..)).pow _)

theorem area (t) :
    intervalIntegral a P.endTime (P.envelope x t) =
      Profile.mass (P.frozen x t P.endTime) (P.frozen x t a) := by
  have sub : uIcc a P.endTime ⊆ P.centers a := (uIcc_of_le h.end_le).subset
  have d (c) (hc : c ∈ uIcc a P.endTime) :
      HasDerivWithinAt (P.frozen x t) (P.L * (-P.Q x (P.z c)) / P.r x t)
        (uIcc a P.endTime) c :=
    ((((h.clock_speed hx (sub hc)).const_sub _).const_mul _).div_const _).mono sub
  rw [Profile.mass, intervalIntegral_symm (Profile.pulse_ni.pow _)]
  rw [← intervalIntegral_substitution ordConnected_univ (Profile.pulse_ni.pow 2)
    ((h.ni_frozen hx t).mono sub) (mapsTo_univ ..) d,
    ← neg_inj, neg_neg, ← intervalIntegral_neg ((h.ni_envelope hx t).mono sub)]
  exact intervalIntegral_congr (fun c _ => by rw [envelope, smul_eq_mul]; ring)

variable (ht : t ∈ P.U)
include ht

/-- The moving envelope has nearly fixed mass, once its peak
is sufficiently inside the center interval. -/
theorem normalize (he : a + P.s.run.gap ≤ t) :
    ‖intervalIntegral a P.endTime (P.envelope x t) - Profile.mass (-P.L) P.L‖ ≤
      B ^ 14 / ‖P.L‖ := by
  rw [h.area hx t, ← inv_div]
  have l := h.left_span hx ht he
  have r := h.right_span hx ht
  exact Profile.compare (by trop [h.ok]) h.good.pos (by trop [h.ok]) r.1 r.2 l.1 l.2

include hc

theorem move_pack :
    ‖Profile.pack (P.frozen x t c) - P.pack x c t‖ ≤ B ^ 22 / ‖P.L‖ := by
  -- Need replace r_t even if tiny. Factor
  -- frozen(t)-u = frozen(t)*(r_z-r_t)/r_z.
  have z := h.zmem hc
  have p := h.rpos hx ht
  have q := h.rpos hx z
  have e : P.frozen x t c - P.u x c t =
      P.frozen x t c * -(P.r x t - P.r x (P.z c)) / P.r x (P.z c) := by
    unfold frozen u span
    rw [neg_sub, mul_sub _ _ (P.r x t), sub_div,
      mul_div_cancel_right₀ _ q.ne', div_mul_cancel₀ _ p.ne']
  have d : 0 ≤ P.frozen x t c * P.u x c t := by
    unfold frozen u span
    rw [div_mul_div_comm]
    exact div_nonneg (mul_self_nonneg _) (mul_pos p q).le
  rw [pack, Profile.pack_diff d, e, Profile.norm_h]
  change _ * ‖P.short x c t‖ ≤ _
  trop [h.localize hx hc ht, (h.drift hx hc ht).1, P.spread_low c t, h.bottom hx z (h.ze hc), h.ok]

theorem frozen_bound :
    ‖Profile.pulse (P.frozen x t c)‖ * P.spread c t ≤ B ^ 12 / ‖P.L‖ := by
  have e : ‖Profile.h (Profile.pack (P.frozen x t c))‖ * P.spread c t ≤ B ^ 12 / ‖P.L‖ :=
    h.far hx hc ht (h.rpos hx ht).ne' (h.bounds hx ht).1
  trop [e, h.ok, P.spread_low c t, Profile.pulse_decay
    (P.frozen x t c), Profile.norm_h (P.frozen x t c)]

theorem move_pulse :
    ‖Profile.pulse (P.frozen x t c) - Profile.pulse (P.u x c t)‖ ≤ B ^ 22 / ‖P.L‖ :=
  (Profile.lip Profile.tuned (Profile.pack_mem _) (Profile.pack_mem _)).trans
    (h.move_pack hx hc ht)

end Centered

/-! ## Single-passage approximation -/

section
omit p
variable (P : Program) (x : AsymptoticVector3) (c : 𝓡) (i : Cell)

abbrev passage := P.line x i (P.lens x c)

/-- Axial density per unit of target and center (before partition
of unity and division by pulse mass). -/
def lamp :=
  (P.L * P.Q x (P.z c) / P.r x (P.z c)) *
    (P.D x (P.z c) ^ 2 * (P.b i ^ 4 * P.r x (P.z c) ^ 2))

/-- Density for the mixed step. -/
def spark := -(P.b i ^ 3) * P.r x (P.z c) ^ 2

def beam (t) :=
  P.D x (P.z c) ^ 2 *
    ((P.b i ^ 4 * P.r x (P.z c) ^ 2) * level P.s (P.sleeve.quad i) (t, x))

abbrev out (t) := phi ((P.passage x c i).out t)

theorem passage_beat (t) :
    (P.passage x c i).beat.j t =
      (P.L * P.Q x t / P.r x (P.z c)) * (P.short x c t) ^ 2 := rfl

theorem passage_seed (t) :
    (P.passage x c i).seed t =
      let f := P.η x t + P.L * P.T x t
      let k := P.short x c t
      ((-P.b i * k * f, -P.b i * k * P.r x t),
       (k * (f + (P.b i)⁻¹) / P.r x (P.z c), k * P.r x t / P.r x (P.z c))) := rfl

theorem passage_a :
    (P.passage x c i).a =
      (P.l.b i.1 - P.l.b i.2) / (P.b i ^ 2 * P.r x (P.z c)) := rfl

end

namespace Centered
variable [Separated p] {P : Program} {a : 𝓡} {B : ℝ}
  (h : P.Centered a B) {x : AsymptoticVector3} (hx : x ∈ P.Ω)
  (c : 𝓡)
include h hx

theorem ni_u : NearlyInternalOn (P.u x c) P.U :=
  ((NearlyInternalOn.const _).mul ((h.ni_T hx).sub (.const _))).div_const _

theorem ni_pack : NearlyInternalOn (P.pack x c) P.U :=
  Profile.pack_ni.comp (h.ni_u hx c) (mapsTo_univ ..)

theorem ni_short : NearlyInternalOn (P.short x c) P.U :=
  Profile.hni.comp (h.ni_pack hx c) (mapsTo_univ ..)

theorem ni_seed (i) : NearlyInternalOn (P.passage x c i).seed P.U := by
  have f : NearlyInternalOn (fun t => P.η x t + P.L * P.T x t) P.U :=
    (h.tick hx).seat.shape.fst.snd.ni.add ((NearlyInternalOn.const _).mul (h.ni_T hx))
  have r : NearlyInternalOn (P.r x) P.U := (h.tick hx).seat.r.ni
  have k := h.ni_short hx c
  have l := (NearlyInternalOn.const (-P.b i)).mul k
  rw [funext (P.passage_seed x c i)]
  exact ((l.mul f).prod (l.mul r)).prod
    (((k.mul (f.add (.const _))).div_const _).prod
      ((k.mul r).div_const _))

variable {c} (hc : c ∈ P.centers a)
include hc

/-- Ribbon beat is a pullback, up to a small omitted initial segment. -/
theorem transport (i) :
    Transport Profile.beat (P.passage x c i).beat Profile.I P.U (P.pack x c)
      (B ^ 100 / ‖P.L‖) where
  good := Profile.good
  ord := h.run.ord
  start := h.run.launch
  ni_j := by
    rw [funext (P.passage_beat x c i)]
    exact (((NearlyInternalOn.const _).mul (h.ni_Q hx)).div_const _).mul ((h.ni_short hx c).pow 2)
  nonneg t ht := by
    rw [passage_beat]
    exact mul_nonneg (div_nonneg (mul_pos h.good.pos (h.Qpos hx ht)).le
      (h.rpos hx (h.zmem hc)).le) (sq_nonneg _)
  ni := h.ni_pack hx c
  maps _ _ := Profile.pack_mem _
  stretch := by
    refine ⟨fun t => P.short x c t ^ 2 / Profile.j (P.pack x c t) *
      (P.L * P.Q x t / P.r x (P.z c)), fun t ht => ?_, fun t _ => ?_⟩
    · have e : HasDerivWithinAt (P.u x c) (P.L * P.Q x t / P.r x (P.z c)) P.U t :=
        (((h.speed hx ht).sub_const _).const_mul _).div_const _
      exact (Profile.pack_deriv _).comp_hasDerivWithinAt _ e
    · rw [passage_beat, show Profile.beat.j = Profile.j from rfl]
      dsimp only
      rw [mul_right_comm, div_mul_cancel₀ _ (Profile.jpos (P.pack x c t)).ne', mul_comm]
  early := by
    apply (Profile.arch Profile.left (Profile.pack_mem _)).trans
    rw [show (P.passage x c i).beat.start = P.s.run.launch from rfl,
      Profile.neg (Profile.pack_mem _)
      (Profile.pack_neg (h.u_nonpos hx hc h.run.launch (h.launch.le.trans (h.ze hc))))]
    exact (h.early_short hx hc h.run.launch h.launch.le).trans (by trop [h.ok])
  tiny := by trop [h.ok]

variable {i : Cell} (hi : P.Snap x c i)
include hi

theorem b :
    ‖P.b i‖ ≤ B ^ 8 / ‖P.L‖ ∧ (B * ‖P.L‖)⁻¹ ≤ ‖P.b i‖ := by
  constructor <;> trop [h.aim hx hc, hi.first, h.ok]

theorem clear : P.Clear i (P.lens x c) where
  b := norm_pos_iff.mp (by trop [h.b hx hc hi, h.ok])
  r := (h.rpos hx (h.zmem hc)).ne'
  h {t} _ := by
    change Profile.h (Profile.pack (P.u x c t)) ≠ 0
    exact norm_pos_iff.mp (by trop [Profile.norm_h (P.u x c t)])

theorem mistune : ‖(P.b i)⁻¹ + P.peak x c‖ ≤ ‖P.L‖⁻¹ := by
  have a := h.aim hx hc
  have e : (P.aim x c)⁻¹ = -P.peak x c := by simp [Program.aim]
  rw [← sub_neg_eq_add, ← e,
    inv_sub_inv (h.clear hx hc hi).b (norm_pos_iff.mp (by trop [a, h.ok]))]
  have m := hi.first
  rw [norm_sub_rev] at m
  trop [a, h.b hx hc hi, m, h.ok]

/-- Second slope implements ideal tangent parameter. -/
theorem tangent :
    ‖(P.passage x c i).a - 1‖ ≤ ‖P.L‖⁻¹ := by
  have z := h.zmem hc
  have e : P.l.b i.1 - P.l.b i.2 - P.b i ^ 2 * P.r x (P.z c) =
      P.b i - P.aim x c -
        ((P.l.b i.2 - P.slope) - P.follow x c) -
        (P.b i - P.aim x c) * (P.b i + P.aim x c) * P.r x (P.z c) := by
    unfold Program.b Program.follow; ring
  rw [passage_a, div_sub_one (mul_ne_zero (pow_ne_zero _ (h.clear hx hc hi).b)
    (h.rpos hx z).ne'), e]
  trop [h.ok, h.b hx hc hi, h.aim hx hc, hi.first, hi.second, h.bottom hx z (h.ze hc),
    h.bounds hx z]

variable {t} (ht : t ∈ P.U)
include ht

private theorem slip :
    ‖P.short x c t * (P.η x t + P.L * P.T x t + (P.b i)⁻¹ -
        P.L * (P.T x t - P.clock x c))‖ ≤ B ^ 15 / ‖P.L‖ := by
  have d : P.η x t + P.L * P.T x t + (P.b i)⁻¹ - P.L * (P.T x t - P.clock x c) =
      P.η x t - P.η x (P.z c) + ((P.b i)⁻¹ + P.peak x c) := by unfold Program.peak; ring
  have u : ‖P.short x c t‖ ≤ 1 := Profile.hn (Profile.pack_mem _)
  rw [d]
  trop [u, h.ok, h.drift hx hc ht, h.localize hx hc ht, P.spread_low c t, h.mistune hx hc hi]

theorem seedY :
    ‖((P.passage x c i).seed t).2 - (Profile.seed (P.pack x c t)).2‖ ≤
      B ^ 30 / ‖P.L‖ := by
  rw [passage_seed, Prod.norm_def]
  have z := h.zmem hc
  simp only [Prod.fst_sub, Prod.snd_sub, Profile.seed, pack, Profile.pack_l]
  have q := h.bottom hx z (h.ze hc)
  apply max_le
  · rw [u, span, div_mul_eq_mul_div, mul_comm (P.L * _), div_sub_div_same]
    change ‖(P.short x c t * _ - P.short x c t * _) / _‖ ≤ _
    rw [← mul_sub]
    trop [q, h.slip hx hc hi ht, h.ok]
  · change ‖_ - P.short x c t‖ ≤ _
    rw [div_sub' (h.rpos hx z).ne', mul_comm (P.r x (P.z c)), ← mul_sub]
    trop [(h.drift hx hc ht).1, q, h.localize hx hc ht, P.spread_low c t, h.ok]

theorem seed_err :
    ‖(P.passage x c i).seed t - Profile.seed (P.pack x c t)‖ ≤ B ^ 100 / ‖P.L‖ := by
  have e : ((P.passage x c i).seed t).1 - (Profile.seed (P.pack x c t)).1 =
      (-P.b i * P.r x (P.z c)) • ((P.passage x c i).seed t).2 := by
    rw [passage_seed, Profile.seed, ← short]
    have r := (h.rpos hx (h.zmem hc)).ne'
    have b := (h.clear hx hc hi).b
    apply Prod.ext <;>
      simp only [Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] <;>
      rw [mul_assoc _ (P.r x (P.z c)), mul_div_cancel₀ _ r, ← mul_assoc]
    · rw [mul_add _ _ (P.b i)⁻¹, mul_right_comm _ _ (P.b i)⁻¹, neg_mul (P.b i) (P.b i)⁻¹,
        mul_inv_cancel₀ b, neg_one_mul, sub_eq_add_neg]
    · rw [sub_zero]
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, e]
  have m : ‖Profile.seed (P.pack x c t)‖ ≤ 1 := Profile.calm.bound _ (Profile.pack_mem _)
  trop [h.seedY hx hc hi ht, m, h.ok, h.b hx hc hi, h.bounds hx (h.zmem hc)]

omit ht in
/-- The two normalized lines meet the pullback stability hypotheses. -/
theorem shadow :
    Shadow (Profile.ideal P.c P.d) (P.passage x c i)
      Profile.I P.U (P.pack x c) (B ^ 100 / ‖P.L‖) where
  line := h.line
  map := h.transport hx hc i
  seed := h.ni_seed hx c i
  err _ ht := h.seed_err hx hc hi ht
  a := (h.tangent hx hc hi).trans (by trop [h.ok])
  c := by change ‖P.c - P.c‖ ≤ _; rw [sub_self, norm_zero]; trop [h.ok]
  d := by change ‖P.d - P.d‖ ≤ _; rw [sub_self, norm_zero]; trop [h.ok]
  e := by
    change ‖P.rest + P.order.vort x / P.L - P.rest‖ ≤ _
    rw [add_sub_cancel_left]
    trop [h.ok, h.good.order.vort.bound hx]

/-! ### Axial pulse, early depths

The shadow estimate alone doesn't pay for a factor 1/D
as early depths increase. On that portion we can estimate
the seed H directly, and all kicks are small and speed
is low because we are far from the center.
-/

omit hi in
private theorem early_j (he : t ≤ P.early a) :
    ‖(P.passage x c i).beat.j t‖ ≤ B ^ 50 / (‖P.L‖ * P.s.run.depth t ^ 4) := by
  rw [passage_beat]
  have z := h.zmem hc
  have e := (h.good.poise hx).at_time ht
  have q : ‖P.Q x t‖ ≤ (cost 307 ^ 2) ^ 4 / P.s.run.depth t ^ 4 := e.Q
  trop [h.ok, q, e.depth, h.early_short hx hc ht he, h.bottom hx z (h.ze hc)]

private theorem early_phi (he : t ≤ P.early a) :
    ‖P.out x c i t‖ ≤ B ^ 51 / (‖P.L‖ * P.s.run.depth t ^ 3) := by
  have g := (h.shadow hx hc hi).good
  have e := (h.good.poise hx).at_time ht
  have R := e.depth
  apply (g.phi_early ht).trans
  apply max_le
  · have m : ‖P.T x t‖ ≤ cost 307 ^ 8 / P.s.run.depth t ^ 4 :=
      (h.tick hx).time_bound (Route.at_depth ht)
    rw [passage_seed, η, r]
    dsimp only
    trop [m, R, e.η, e.r, h.ok, h.b hx hc hi, h.early_short hx hc ht he]
  · apply h.run.intervalIntegral_bound g.beat.ni h.run.launch ht
    intro v hv
    have d : v ≤ P.early a := by
      rcases mem_uIcc.mp hv with o | o
      · exact o.2.trans he
      · exact o.2.trans h.launch.le
    exact (h.early_j hx hc (h.run.ord.uIcc_subset h.run.launch ht hv) d).trans
      (by trop [h.run.earlier (Route.at_depth ht) hv, R, h.ok])

private theorem base_ax :
    ‖(P.b i ^ 4 * P.r x (P.z c) ^ 2) * level P.s (P.sleeve.quad i) (t, x)
      - (P.out x c i t / P.D x t) ^ 2‖ ≤ (cost 363)⁻¹ :=
  h.good.ax hx (h.clear hx hc hi) hi.mem ht (h.runit hx (h.zmem hc))

private theorem dim (he : t ≤ P.early a) :
    ‖P.beam x c i t‖ ≤ B ^ 110 / ‖P.L‖ ^ 2 := by
  have e := (h.good.poise hx).at_time ht
  have u : 1 / ((cost 307 ^ 2) ^ 2 * P.s.run.depth t) ≤ ‖P.D x t‖ := e.D_low
  unfold beam
  trop [e.depth, u, h.base_ax hx hc hi ht, h.early_phi hx hc hi ht he,
    h.ok, h.bounds hx (h.zmem hc), h.good.high]

/-! ### Main pulse on the axial row -/

section
variable (hc' : P.c = -1) (hd : P.d = Profile.key)
include hc' hd

private theorem out :
    ‖P.out x c i t - Profile.pulse (P.frozen x t c)‖ ≤ B ^ 100 / ‖P.L‖ := by
  have m := h.shadow hx hc hi
  rw [hc', hd] at m
  have e : ‖P.out x c i t - Profile.pulse (P.u x c t)‖ ≤ _ := m.tracks ht
  rw [← sub_sub_sub_cancel_right _ _ (Profile.pulse (P.u x c t))]
  trop [e, h.ok, h.move_pulse hx hc ht]

open scoped DiffRules

private theorem bright (he : P.early a ≤ t) :
    ‖P.D x (P.z c) * (P.out x c i t / P.D x t) - Profile.pulse (P.frozen x t c)‖ ≤
      B ^ 112 / ‖P.L‖ := by
  have f := h.frozen_bound hx hc ht
  have q := h.bottom hx ht he
  have n : P.D x t ≠ 0 := norm_pos_iff.mp (by trop [q, h.ok])
  have lip := (h.drift hx hc ht).2.1
  rw [norm_sub_rev] at lip
  rw [← mul_div_assoc, div_sub' n]
  trop [h.out hx hc hi ht hc' hd, lip, f, h.bounds hx (h.zmem hc), q, h.ok, P.spread_low c t]

private theorem bright_sq (he : P.early a ≤ t) :
    ‖P.beam x c i t - Profile.pulse (P.frozen x t c) ^ 2‖ * P.spread c t ≤
      B ^ 230 / ‖P.L‖ ^ 2 := by
  have e :
      ‖(P.D x (P.z c) * (P.out x c i t / P.D x t)) ^ 2 - Profile.pulse (P.frozen x t c) ^ 2‖ *
        P.spread c t ≤ B ^ 230 / ‖P.L‖ ^ 2 := by
    rw [sq_sub_sq]
    trop [h.bright hx hc hi ht hc' hd he, h.frozen_bound hx hc ht,
      h.spread hc ht, h.ok, P.spread_low c t]
  rw [mul_pow] at e
  unfold beam
  rw [← sub_add_sub_cancel _ (P.D x (P.z c) ^ 2 * (P.out x c i t / P.D x t) ^ 2), ← mul_sub]
  trop [h.base_ax hx hc hi ht, h.good.high, h.ok, h.bounds hx (h.zmem hc),
    h.spread hc ht, P.spread_low c t, e]

/-- Localized approximation of weighted axial cell by the
ideal squared pulse. Comparing density per center here (includes
large factors to integrate against the target). -/
theorem axial_cell {wz wt : 𝓡} (hwz : ‖wz‖ ≤ B)
    (hlip : ‖wt - wz‖ ≤ B * ‖t - P.z c‖) (hoff : t ≤ P.early a → wt = 0) :
    ‖c - t‖ * ‖(wz * P.lamp x c i) * level P.s (P.sleeve.quad i) (t, x) -
      wt * P.envelope x t c‖ ≤ B ^ 300 / ‖P.L‖ := by
  have e : (wz * P.lamp x c i) * level P.s (P.sleeve.quad i) (t, x) -
      wt * P.envelope x t c =
      P.L * P.Q x (P.z c) *
        ((wz / P.r x (P.z c)) * P.beam x c i t -
          (wt / P.r x t) * Profile.pulse (P.frozen x t c) ^ 2) := by
    rw [lamp, beam, envelope]
    ring
  have z := h.zmem hc
  have n := h.bottom hx z (h.ze hc)
  have q := h.bounds hx z
  rw [e]
  rcases le_total t (P.early a) with d | d
  · rw [hoff d, zero_div, zero_mul, sub_zero]
    trop [hwz, h.dim hx hc hi ht d, h.dist hc ht, q, n, h.ok]
  have y : ‖wz / P.r x (P.z c) - wt / P.r x t‖ ≤ B ^ 20 * P.spread c t := by
    rw [norm_sub_rev]
    trop [hwz, hlip, (h.drift hx hc ht).1, P.spread_low c t, q, n, h.bottom hx ht d, h.ok]
  trop [y, hwz, P.spread_low c t, n, q, h.ok, h.frozen_bound hx hc ht,
    h.bright_sq hx hc hi ht hc' hd d]

end

/-! ### Mixed step -/

omit hi in
private theorem cold (hc' : c ≤ P.s.run.finish)
    {v : 𝓡} (hv : (c ≤ t ∧ v = Profile.M) ∨ (t ≤ c ∧ v = 0)) :
    ‖(Profile.ideal 0 0).step (P.pack x c t) - v‖ ≤ ‖P.short x c t‖ := by
  rcases hv with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · apply Profile.step_pos
    exact h.span_nonneg hx hc ht hc' d (h.rpos hx (h.zmem hc)).le
  · rw [sub_zero]
    apply Profile.step_neg
    exact h.u_nonpos hx hc ht (by rwa [P.z_of_le hc'])

/-- Localized approximation by step times flag; includes light
part controlled by decay and inertia part going through `Profile`. -/
theorem mixed_cell (hq : P.Quiet) (hc' : c ≤ P.s.run.finish)
    {v : 𝓡} (hv : (c ≤ t ∧ v = Profile.M) ∨ (t ≤ c ∧ v = 0)) :
    ‖c - t‖ * ‖P.spark x c i • column P.s (P.sleeve.lin i) (t, x) -
      v • flagVec (P.ref x t)‖ ≤ B ^ 200 / ‖P.L‖ := by
  have z := h.zmem hc
  have sh := h.shadow hx hc hi
  rw [hq.1, hq.2] at sh
  let m := P.passage x c i
  let l := (P.ref x t).D⁻¹ • (P.focus x i (P.lens x c)).light m.out t
  have low : ‖l‖ ≤ cost 308 * ‖P.short x c t‖ :=
    h.good.light hx ht _ (sh.good.out.bound _ ht) (sh.good.snd ht) _ _
  have base :
      ‖P.spark x c i • column P.s (P.sleeve.lin i) (t, x) -
        (l + m.step t • flagVec (P.ref x t))‖ ≤ (cost 363)⁻¹ :=
    h.good.mix hx (h.clear hx hc hi) hi.mem ht (h.runit hx z) hq
  rw [← sub_add_sub_cancel _ (l + m.step t • flagVec (P.ref x t)),
    add_sub_assoc, ← sub_smul,
    ← sub_add_sub_cancel (m.step t) ((Profile.ideal 0 0).step (P.pack x c t))]
  trop [base, low, h.good.high, h.ok, h.good.flagBound hx ht, sh.step ht,
    h.localize hx hc ht, P.spread_low c t, h.dist hc ht, h.cold hx hc ht hc' hv]

end Centered

end Program

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
