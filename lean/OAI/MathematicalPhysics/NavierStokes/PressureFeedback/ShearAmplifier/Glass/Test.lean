module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Footage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.Peak
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Pane
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory

/-!
# Clock-axis test

Paper III §RL. Explicit waveform used with the aperture oracle.
Applied in either inclination; first along a single path (either
retarded or advanced). The endpoint variation primitive has a
controlled sign ultimately by comparison **in order**, even where the
test itself is tiny.

* Nominal wires and terminal focus
* Test age and waveform
* Scalar pulse calculation through the focused path
* Survival of the sign through both slots
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

-- Calibrate lemmas under common hypotheses throughout each stage.

open Trip Beam GramTriple Loom

/-! ### Nominal wire -/

variable [Scale]

section
open PlaneKinematics.Shape (hor_agrees clock_agrees)

variable [Params] [Trip] {e : 𝓡}

lemma tape_launch : launch ∈ tape := ⟨le_rfl, launch_finish⟩
lemma tape_finish : finish ∈ tape := ⟨launch_finish, le_rfl⟩
lemma tape_ord : tape.OrdConnected := ordConnected_Icc

abbrev finalWatch := Icc gate finish
lemma watch_tape : finalWatch ⊆ tape := Icc_subset_Icc_left launch_gate

def endpoint (side : Bool) := if side then finish else launch

lemma end_mem (side) : endpoint side ∈ tape := by
  unfold endpoint
  split
  · exact tape_finish
  · exact tape_launch

namespace Fix

variable (d : Fix)

def wire : Wire := ⟨launch, d.b, d.L, d.C⟩

/-- Terminal reading precomposed with the whole wire. -/
def hear [Terminal] (side : Bool) : Hearing := fun g v =>
  Terminal.hear d.focus gate finish (d.wire.state g) side (d.wire.test (endpoint side) g v)

/-- Nominal tip test with actual intermediate shapes. -/
def testP (e : 𝓡) (v : Test) (t : 𝓡) :=
  d.pivot.drotate (d.g₁ t) (Shape.hor d.L e v t)

def test₂ (e : 𝓡) (v : Test) (t : 𝓡) :=
  d.tip.drotate (d.gK t) (Shape.hor d.C e (d.testP e v) t)

variable [HarmonicTransfer.FarApart]

namespace Law

variable {d} (H : d.Law)
include H

omit [HarmonicTransfer.FarApart] in
lemma center : d.f ∈ tape := wide_tape H.f_wide
lemma pre : gate ≤ d.f - 4 * Terminal.window :=
  gate_le.trans (stay.trans (pre_reset H.time))
lemma post : d.f + 4 * Terminal.window ≤ finish := focus_post H.time

/-- Terminal trial: a tiny perturbation of the chosen reference state is permitted. -/
lemma terminal {s : 𝓡 → State} (ni : NearlyInternalOn s finalWatch)
    (close : ∀ t ∈ finalWatch, ‖s t - d.state t‖ ≤ (cap 800.1)⁻¹) :
    Terminal.Late d.focus gate finish s :=
  ⟨H.pre, H.post, Trip.short, ni, d.state,
    H.profile (watch_tape.trans route) (fun _ ht => ht.1), close⟩

omit [HarmonicTransfer.FarApart] in
lemma lens_eq : EqOn d.g₁ (d.wire.lens (d.o.g α)) tape := fun _ ht => H.paid (route ht)

omit [HarmonicTransfer.FarApart] in
lemma pivot_eq : EqOn d.gP (fun t => d.pivot.rotate (d.wire.lens (d.o.g α) t)) tape :=
  fun _ ht => (H.spun (route ht)).trans (congrArg _ (H.lens_eq ht))

lemma kick_eq : EqOn d.gK (d.wire.kick (d.o.g α)) tape :=
  fun _ ht => (H.tapped (route ht)).trans (hor_agrees tape_ord tape_launch H.pivot_eq d.C ht)

lemma final_eq : EqOn d.g₂ (d.wire.shape (d.o.g α)) tape :=
  fun _ ht => (H.unveiled (route ht)).trans (congrArg d.tip.rotate (H.kick_eq ht))

lemma state_eq : EqOn d.state (d.wire.state (d.o.g α)) tape :=
  fun _ ht => Prod.ext (H.final_eq ht) (clock_agrees tape_ord tape_launch H.final_eq ht)

lemma test_eq (he : e ∈ tape) (v) :
    EqOn (d.test₂ e v) (d.wire.test e (d.o.g α) v) tape := by
  have p : EqOn (d.testP e v)
      (fun t => d.pivot.drotate (d.wire.lens (d.o.g α) t) (Shape.hor d.L e v t)) tape := by
    intro u hu
    simp only [testP, H.lens_eq hu]
  intro t ht
  rw [test₂, H.kick_eq ht, hor_agrees tape_ord he p d.C ht]
  rfl

lemma nominal : Terminal.Late d.focus gate finish (d.wire.state (d.o.g α)) := by
  have watch := H.profile (watch_tape.trans route) (fun _ ht => ht.1)
  refine H.terminal (watch.ni.congr ?_) ?_
  · exact H.state_eq.symm.mono watch_tape
  · intro t ht
    rw [← H.state_eq (watch_tape ht), sub_self]
    trop []

end Law
end Fix

end

/-! ### Test call -/

/-- The data for a call to the terminal, independent of site. -/
structure Call where
  θ : Fin 2
  side : Bool
  bump : 𝓡 → 𝓡
  j : ℕ

namespace Call
variable (c : Call)

/-- Sign from the center toward the endpoint. -/
def facing : 𝓡 := if c.side then 1 else -1

lemma sign_facing : c.facing = 1 ∨ c.facing = -1 := by unfold facing; split <;> simp

def polarity := c.facing ^ c.j
def orientation := -c.facing * c.polarity

lemma facing_abs : |c.facing| = 1 := by rcases c.sign_facing with h | h <;> simp [h]
lemma polarity_abs : |c.polarity| = 1 := by simp [polarity, c.facing_abs]
lemma orientation_abs : |c.orientation| = 1 := by simp [orientation, c.polarity_abs, c.facing_abs]

@[scoped trop_rule] lemma facing_norm : ‖c.facing‖ = 1 := by
  rw [← norm_abs_eq_norm, c.facing_abs, norm_one]

@[scoped trop_rule] lemma polarity_norm : ‖c.polarity‖ = 1 := by
  rw [← norm_abs_eq_norm, c.polarity_abs, norm_one]

/-- Fixed waveform before scaling. -/
def note (x : 𝓡) := c.bump (c.facing * x) * x ^ c.j

lemma regular (B : Toot c.bump) : Regular c.note :=
  (B.reg.comp ((RegularOn.const _).mul RegularOn.id) (mapsTo_univ ..)).mul (RegularOn.id.pow _)

end Call

variable [p : Params]

def slant (k : Fin 2) := α + (k.val : 𝓡) * α

lemma view (k) : Sight (slant k) := .digit k

lemma mounted (e : AsymptoticVector2) (k) :
    mount e (slant k) = (mount e α).rotate (inclination k) :=
  (rotate_mount e α _).symm

lemma Beam.slanted (b : Beam) (k) (t) :
    b.tri (slant k) t = (b.tri α t).rotate (inclination k) := by
  rw [tri, mounted, rotate_push]; rfl

namespace Call
variable (c : Call)

abbrev a := slant c.θ
abbrev sensor := (inclination c.θ).inv

lemma det : c.sensor.det = 1 := (Flag.inv_det _).trans (det_incl _)

variable [Trip]
abbrev start := endpoint c.side
lemma tip : c.start ∈ tape := end_mem _

end Call

/-! ### Age geometry -/

lemma accent_pos : 0 < accent := cpowN_pos _

namespace Fix
open Call
variable (d : Fix) (c : Call)

/-- Age relative to focus on the half-segment. -/
def age (t) := c.facing * (t - d.f)

/-- Time at age z windows. -/
def ago (z : 𝓡) := d.f + c.facing * (z * accent)

lemma age_ago (z) : d.age c (d.ago c z) = z * accent := by
  rcases c.sign_facing with h | h <;> simp [ago, age, h]

omit p in
lemma age_center : d.age c d.f = 0 := by simp [age]

omit p in
/-- Age is an affine parameter with unit speed in absolute value. -/
lemma age_between (a b t) :
    t ∈ uIcc a b ↔ d.age c t ∈ uIcc (d.age c a) (d.age c b) := by
  rcases c.sign_facing with h | h
  · simp [age, h, mem_uIcc]
  · simp only [age, h, neg_one_mul, mem_uIcc, neg_le_neg_iff, sub_le_sub_iff_right]
    exact or_comm.trans (or_congr and_comm and_comm)

variable [Trip] {t s : 𝓡}

open Spin (rho)

abbrev span := uIcc c.start d.f

lemma hears (ht : t ∈ Terminal.during d.focus gate finish c.side) : t ∈ d.span c := by
  have m := watch_tape ht.1
  have f : listens d.f c.side t := ht.2
  unfold listens at f
  unfold span Call.start endpoint
  split at f
  · rename_i e
    rw [ite_eq_left e]
    exact mem_uIcc.mpr (.inr ⟨f.le, m.2⟩)
  · rename_i e
    rw [ite_eq_right e]
    exact mem_uIcc.mpr (.inl ⟨m.1, f.le⟩)

variable [HarmonicTransfer.FarApart]

namespace Law

variable {d c} (H : d.Law)
include H

omit [HarmonicTransfer.FarApart] in
lemma segment (c) : d.span c ⊆ tape := tape_ord.uIcc_subset c.tip H.center

omit [HarmonicTransfer.FarApart] in
lemma path (c) : d.span c ⊆ road := (H.segment c).trans route

lemma age_start (c) : 4 * accent ≤ d.age c c.start := by
  unfold age facing Call.start endpoint
  split
  · rw [one_mul, le_sub_iff_add_le']
    exact H.post
  · rw [neg_one_mul, neg_sub, le_sub_comm]
    exact launch_gate.trans H.pre

lemma in_span : t ∈ d.span c ↔ d.age c t ∈ Icc 0 (d.age c c.start) := by
  have z : 0 ≤ d.age c c.start := le_trans (mul_nonneg (by norm_num) accent_pos.le) (H.age_start c)
  rw [span, d.age_between c, age_center, uIcc_of_ge z]

lemma absolute (ht : t ∈ d.span c) : d.age c t = |t - d.f| := by
  rw [← abs_of_nonneg (H.in_span.mp ht).1, age, abs_mul, c.facing_abs, one_mul]

lemma ago_mem (c) {z} (hz : z ∈ Icc 0 4) : d.ago c z ∈ d.span c := by
  rw [H.in_span, age_ago]
  exact ⟨mul_nonneg hz.1 accent_pos.le,
    (mul_le_mul_of_nonneg_right hz.2 accent_pos.le).trans (H.age_start c)⟩

lemma past (hs : s ∈ d.span c) (older : d.age c t ≤ d.age c s) :
    s ∈ uIcc c.start t := (d.age_between c ..).mpr (mem_uIcc.mpr (.inr ⟨older, (H.in_span.mp hs).2⟩))

lemma prior (ht : t ∈ d.span c) (hs : s ∈ uIcc c.start t) :
    s ∈ d.span c ∧ d.age c t ≤ d.age c s := by
  have h := (d.age_between c ..).mp hs
  rw [uIcc_of_ge (H.in_span.mp ht).2] at h
  exact ⟨uIcc_subset_uIcc left_mem_uIcc ht hs, h.1⟩

end Law

abbrev On (t) := t ∈ d.span c ∧ d.age c t ≤ 3 * accent
abbrev Quiet (t) := t ∈ d.span c ∧ 3 * accent ≤ d.age c t

omit [HarmonicTransfer.FarApart] in
lemma on_or_quiet (ht : t ∈ d.span c) : d.On c t ∨ d.Quiet c t :=
  (le_total _ _).imp (And.intro ht) (And.intro ht)

def entry := d.ago c 3

namespace Law

variable {d c} (H : d.Law)
include H

lemma enters (c) : d.On c (d.entry c) ∧ d.Quiet c (d.entry c) :=
  have h := H.ago_mem c (show (3 : 𝓡) ∈ Icc 0 4 by constructor <;> norm_num)
  ⟨⟨h, (age_ago ..).le⟩, ⟨h, (age_ago ..).ge⟩⟩

lemma duty (ht : d.On c t) : ‖t - d.f‖ ≤ ‖accent‖ := by
  have le := norm_le_of_abs_le ((H.absolute ht.1).symm.trans_le ht.2)
  trop [le]

lemma from_entry (ht : d.On c t) (hs : s ∈ uIcc (d.entry c) t) :
    d.On c s ∧ s ∈ uIcc c.start t := by
  have x := (d.age_between c ..).mp hs
  rw [entry, age_ago, uIcc_of_ge ht.2] at x
  have m := uIcc_subset_uIcc (H.enters c).1.1 ht.1 hs
  exact ⟨⟨m, x.2⟩, H.past m x.1⟩

lemma brief (ht : d.On c t) : ‖t - d.entry c‖ ≤ ‖accent‖ := by
  rw [← sub_sub_sub_cancel_right _ _ d.f]
  trop [H.duty ht, H.duty (H.enters c).1]

lemma hush (ht : d.Quiet c t) (hs : s ∈ uIcc c.start t) : d.Quiet c s :=
  have x := H.prior ht.1 hs
  ⟨x.1, ht.2.trans x.2⟩

lemma active (ht : d.On c t) : gate ≤ t := by
  refine H.pre.trans (sub_le_comm.mp ?_)
  exact ((neg_sub _ _).symm.trans_le (neg_le_abs _)).trans
    (((H.absolute ht.1).symm.trans_le ht.2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) accent_pos.le))

omit [HarmonicTransfer.FarApart] in
lemma record (ht : d.On c t) : t ∈ road := H.path _ ht.1

lemma silent_dial {f v} (dial : Dial f v) (start : f c.start = 0)
    (mute : ∀ u, d.Quiet c u → v u = 0) (h : d.Quiet c t) : f t = 0 := by
  obtain ⟨u, hu, e⟩ := dial.step (route c.tip) (H.path _ h.1)
  rwa [start, mute _ (H.hush h hu), zero_mul, sub_zero] at e

/-- Primitive of localized rates only pays a window length.
The sample lies earlier on the retarded or advanced run. -/
lemma sample {f v} (dial : Dial f v) (start : f c.start = 0)
    (mute : ∀ u, d.Quiet c u → v u = 0) (ht : t ∈ d.span c) :
    ‖f t‖ = 0 ∨ d.On c t ∧ ∃ u ∈ uIcc c.start t, d.On c u ∧
      ‖f t‖ ≤ ‖v u‖ * ‖accent‖ := by
  rcases d.on_or_quiet c ht with h | h
  · obtain ⟨u, hu, e⟩ := dial.step (H.record (H.enters c).1) (H.record h)
    rw [H.silent_dial dial start mute (H.enters c).2, sub_zero] at e
    have fromEntry := H.from_entry h hu
    exact Or.inr ⟨h, u, fromEntry.2, fromEntry.1, by rw [e]; trop [H.brief h]⟩
  · exact Or.inl (by simp [H.silent_dial dial start mute h])

end Law

/-! ### Waveform -/

def width := (d.o.g c.a d.f).Q * accent

/-- Sensor-clock waveform for the given site. -/
def tone (z : 𝓡) : 𝓡 :=
  let y := (z - d.o.T c.a d.f) / d.width c
  (d.o.g c.a d.f).r / d.width c * c.bump (if c.side then y else -y) * y ^ c.j

def y (t) := (d.o.T c.a t - d.o.T c.a d.f) / d.width c
def dial (t) := c.facing * d.y c t

def source (t) := d.tone c (d.o.T c.a t)

omit [HarmonicTransfer.FarApart] in
lemma tone_eq : d.tone c = fun z =>
    (d.o.g c.a d.f).r / d.width c * c.note ((z - d.o.T c.a d.f) / d.width c) := by
  funext z
  simp only [tone, note, facing, mul_assoc]
  split <;> simp

omit [HarmonicTransfer.FarApart] in
lemma source_eq (t) : d.source c t =
    (d.o.g c.a d.f).r / d.width c * c.bump (d.dial c t) * d.y c t ^ c.j := by
  simp only [source, tone_eq, note, dial, y, mul_assoc]

/-- Shape arithmetic on the waveform (also useful for family regularity). -/
def impulse (t) := 2 * (d.o.g c.a t).D * deriv (d.tone c) (d.o.T c.a t)
def push (t) := (d.o.g c.a t).Q * intervalIntegral c.start t (d.impulse c)
def height (t) := intervalIntegral c.start t (d.push c)

def sway (t) := (d.o.g c.a t).η * d.height c t -
  intervalIntegral c.start t (fun s => (d.o.g c.a s).η * d.push c s)

/-- Shape tangent generated by the waveform per VI. -/
def pulse (t : 𝓡) : Shape :=
  (((d.o.g c.a t).Q * d.height c t, d.sway c t), 0)

/-- Return to the strong inclination. -/
def beginTest (t) := c.sensor.drotate (d.o.g c.a t) (d.pulse c t)

/-- Sign anchor; no waveform derivative. -/
def base (t) := 2 * (d.o.g c.a t).D * d.source c t
def anchor (t) := intervalIntegral c.start t (d.base c)

namespace Law

variable {d c} (H : d.Law)
include H

omit [HarmonicTransfer.FarApart] in
lemma width_pos (c) : 0 < d.width c :=
  mul_pos ((H.true.moves c.a).pos _ H.f_mem).1 accent_pos

lemma ordered (ht : t ∈ d.span c) (hs : s ∈ uIcc c.start t) :
    d.dial c t ≤ d.dial c s := by
  have x := H.prior ht hs
  obtain ⟨u, hu, E⟩ := H.true.clock (a := c.a) |>.step (H.path _ ht) (H.path _ x.1)
  have m := subroad (H.path _ ht) (H.path _ x.1) hu
  rw [← sub_nonneg]
  convert mul_nonneg (div_nonneg (H.true.forward c.a _ m) (H.width_pos c).le)
    (sub_nonneg.mpr x.2) using 1
  rw [dial, dial, y, y, ← mul_sub, ← sub_div, sub_sub_sub_cancel_right, E, age, age]
  ring

lemma age_dial (ht : t ∈ d.span c) : 0 ≤ d.dial c t := by
  have z : d.dial c d.f = 0 := by simp [dial, y]
  exact z.symm.trans_le (H.ordered right_mem_uIcc ht)

lemma steady_Q (a) (ht : t ∈ road) (dur : ‖t - d.f‖ ≤ ‖accent‖) :
    ‖(d.o.g a t).Q‖ = ‖(d.o.g a d.f).Q‖ ∧
    ‖(d.o.g a t).Q - (d.o.g a d.f).Q‖ ≤ spn (-1) * ‖(d.o.g a d.f).Q‖ := by
  have k := H.true.Q_dial (a := a) |>.relative H.f_mem ht (m := cap 351)
    (by tfast) (by trop [dur]) (fun _ hu => by
      have m := subroad H.f_mem ht hu
      trop [H.true.rates a m, (H.true.day _ m).strain])
  exact ⟨k.1, by trop [k, dur]⟩

lemma passes (ht : d.On c t) :
    |d.dial c t - d.age c t / accent| < 1 / 100 := by
  obtain ⟨u, hu, E⟩ := H.true.clock (a := c.a) |>.step H.f_mem (H.record ht)
  have dif := H.steady_Q c.a (subroad H.f_mem (H.record ht) hu)
    ((col_step hu).trans (H.duty ht))
  refine col_abs_lt (by norm_num) ?_
  rw [dial, y, E, age, width, show _ * _ - _ / accent =
      c.facing * (((d.o.g c.a u).Q - (d.o.g c.a d.f).Q) / (d.o.g c.a d.f).Q) *
        ((t - d.f) / accent) from ?_]
  · trop [dif, H.duty ht]
  · field_simp [accent_pos.ne', ((H.true.moves c.a).pos _ H.f_mem).1.ne']

lemma passes_band (ht : d.On c t) (band : d.age c t ∈ Icc (1.45 * accent) (1.55 * accent)) :
    d.dial c t ∈ Icc 1.4 1.6 := by
  have lo := (le_div_iff₀ accent_pos).mpr band.1
  have hi := (div_le_iff₀ accent_pos).mpr band.2
  have cmp := abs_lt.mp (H.passes ht)
  rw [lt_sub_iff_add_lt, sub_lt_iff_lt_add] at cmp
  constructor
  · exact (le_trans (by norm_num) (add_le_add_right lo _)).trans cmp.1.le
  · exact cmp.2.le.trans ((add_le_add_right hi _).trans (by norm_num))

lemma length_on (a) (ht : d.On c t) :
    ‖(d.o.g a t).D‖ = ‖(d.o.g a d.f).D‖ := by
  refine H.true.D_dial.flat H.f_mem (H.record ht) (m := cap 351) (by tfast)
    (by trop [H.duty ht]) ?_
  intro u hu
  have m := subroad H.f_mem (H.record ht) hu
  trop [H.true.rates a m, (H.true.day _ m).strain]

lemma height_on (a) (ht : d.On c t) :
    ‖(d.o.g a t).r‖ = ‖(d.o.g a d.f).r‖ := by
  rw [norm_r, norm_r, H.length_on a ht, (H.steady_Q a (H.record ht) (H.duty ht)).1]

variable (B : Toot c.bump)
include B

lemma source_quiet (ht : d.Quiet c t) : d.source c t = 0 := by
  have later : t ∈ uIcc c.start (d.entry c) :=
    H.past ht.1 ((d.age_ago c 3).trans_le ht.2)
  have le := H.ordered (H.enters c).1.1 later
  obtain ⟨x, _⟩ := abs_lt.mp (H.passes (H.enters c).1)
  rw [entry, age_ago, mul_div_cancel_right₀ _ accent_pos.ne'] at x
  have z : c.bump (d.dial c t) = 0 := by
    by_contra nz
    rw [entry] at le
    have hit := (B.support _ nz).2
    tiny_linarith (α := 𝓡)
  rw [source_eq, z, mul_zero, zero_mul]

lemma base_sign (ht : t ∈ d.span c) :
    0 ≤ c.polarity * d.base c t := by
  rw [base, source_eq, mul_left_comm c.polarity,
    mul_left_comm c.polarity, polarity, ← mul_pow, ← dial]
  have rd := ((H.true.moves c.a).pos _ (H.path _ ht)).2
  have rp := (H.true.moves c.a).r_pos H.f_mem
  have w := H.width_pos c
  have y := H.age_dial ht
  have b := (B.values (d.dial c t)).1
  positivity

lemma base_size (ht : d.On c t) :
    ‖d.base c t‖ * ‖accent‖ = ‖c.bump (d.dial c t)‖ := by
  by_cases nz : c.bump (d.dial c t) = 0
  · simp [base, source_eq, nz]
  obtain ⟨lo, hi⟩ := B.support _ nz
  have y : ‖d.y c t‖ = 1 := by
    have a := norm_mono zero_le_one lo
    have b := norm_mono (zero_le_one.trans lo) hi
    rw [dial] at a b
    trop [a, b]
  obtain ⟨q, d0⟩ := (H.true.moves c.a).pos _ H.f_mem
  rw [base, source_eq, width, norm_mul, norm_mul _ (_ ^ c.j), norm_pow, y, one_pow]
  trop [H.length_on c.a ht, norm_pos_iff.mpr q.ne', norm_pos_iff.mpr d0.ne']

section

omit [HarmonicTransfer.FarApart]

lemma tone_regular : Regular (d.tone c) := by
  have y : Regular (fun x => (x - d.o.T c.a d.f) / d.width c) :=
    (RegularOn.id.sub (.const _)).div (.const _) (fun _ _ => (H.width_pos c).ne')
  rw [tone_eq]
  exact (RegularOn.const _).mul ((c.regular B).comp y (mapsTo_univ ..))

lemma source_reg : RegularOn (d.source c) road :=
  (H.tone_regular B).comp (H.true.moves _).T_reg (mapsTo_univ ..)

lemma base_reg : RegularOn (d.base c) road :=
  ((RegularOn.const _).mul (H.true.moves _).D_reg).mul (H.source_reg B)

lemma impulse_reg : RegularOn (d.impulse c) road := by
  have der : Regular (deriv (d.tone c)) := by
    rw [deriv_as_dirDerivWithin]
    exact (H.tone_regular B).cd uniqueDiffOn_univ _
  exact ((RegularOn.const _).mul (H.true.moves _).D_reg).mul
    (der.comp (H.true.moves _).T_reg (mapsTo_univ ..))

lemma push_reg : RegularOn (d.push c) road :=
  (H.true.moves _).Q_reg.mul (reg_intervalIntegral (H.impulse_reg B) (route c.tip))

lemma height_reg : RegularOn (d.height c) road := reg_intervalIntegral (H.push_reg B) (route c.tip)

lemma sway_reg : RegularOn (d.sway c) road :=
  ((H.true.moves _).η_reg.mul (H.height_reg B)).sub
    (reg_intervalIntegral ((H.true.moves _).η_reg.mul (H.push_reg B)) (route c.tip))

/-! ### The sign anchor -/

lemma dial_anchor : Dial (d.anchor c) (d.base c) :=
    dial_intervalIntegral (H.base_reg B).ni (route c.tip)

end

lemma gain (ht : t ∈ d.span c) (hs : s ∈ uIcc c.start t) :
    c.orientation * d.anchor c s ≤ c.orientation * d.anchor c t := by
  have p := H.prior ht hs
  obtain ⟨u, hu, e⟩ := (H.dial_anchor B).step (H.path _ p.1) (H.path _ ht)
  rw [← sub_nonneg, ← mul_sub, e]
  have sign := H.base_sign B (uIcc_subset_uIcc p.1 ht hu)
  convert mul_nonneg sign (sub_nonneg.mpr p.2) using 1
  rw [orientation, age, age]
  ring

lemma aligned (ht : t ∈ d.span c) : 0 ≤ c.orientation * d.anchor c t := by
  simpa [anchor, intervalIntegral_same] using H.gain B ht left_mem_uIcc

lemma increasing (ht : t ∈ d.span c) (hs : s ∈ uIcc c.start t) :
    ‖d.anchor c s‖ ≤ ‖d.anchor c t‖ := by
  have m := norm_mono (H.aligned B (H.prior ht hs).1) (H.gain B ht hs)
  unfold orientation at m
  trop [m]

lemma base_quiet (u) (h : d.Quiet c u) : d.base c u = 0 := by
  rw [base, H.source_quiet B h, mul_zero]

lemma silent (ht : d.Quiet c t) : d.anchor c t = 0 :=
  H.silent_dial (H.dial_anchor B) (intervalIntegral_same ..) (H.base_quiet B) ht

lemma anchor_bound (ht : t ∈ d.span c) : ‖d.anchor c t‖ ≤ 1 := by
  rcases H.sample (H.dial_anchor B) (intervalIntegral_same ..)
    (H.base_quiet B) ht with z | ⟨_, u, _, on, e⟩
  · trop [z]
  · obtain ⟨x, y⟩ := B.values (d.dial c u)
    trop [norm_mono x y, H.base_size B on, e]

/-- Full signal in the gap: one sweep of a subband in units of
`accent`, where the bump is full. -/
lemma anchor_unit (ht : t ∈ d.span c) (near : d.age c t ≤ 0.75 * accent) :
    ‖d.anchor c t‖ = 1 := by
  let mono {a b} (h : a ≤ b) := mul_le_mul_of_nonneg_right h accent_pos.le
  have l := H.ago_mem c (show (1.45 : 𝓡) ∈ Icc 0 4 by constructor <;> norm_num)
  have r := H.ago_mem c (show (1.55 : 𝓡) ∈ Icc 0 4 by constructor <;> norm_num)
  obtain ⟨u, hu, e⟩ := (H.dial_anchor B).step (H.path _ l) (H.path _ r)
  have band := (d.age_between c ..).mp hu
  rw [age_ago, age_ago, uIcc_of_le (mono (by norm_num))] at band
  have on : d.On c u := ⟨uIcc_subset_uIcc l r hu, band.2.trans (mono (by norm_num))⟩
  have price := H.base_size B on
  rw [B.plateau _ (H.passes_band on band), norm_one] at price
  have a := H.increasing B ht (H.past l (near.trans (by rw [age_ago]; exact mono (by norm_num))))
  have b := H.increasing B ht (H.past r (near.trans (by rw [age_ago]; exact mono (by norm_num))))
  rw [show d.ago c 1.55 - d.ago c 1.45 = c.facing * (accent / 10) by unfold ago; ring] at e
  trop [price, congrArg norm e, a, b, H.anchor_bound B ht]

end Law

/-- Error in the inner primitive after the boundary term. -/
def err (t) := intervalIntegral c.start t (d.impulse c) - 2 / (d.o.g c.a t).r * d.source c t

namespace Law

variable {d c} (H : d.Law)
include H

variable (B : Toot c.bump)
include B

omit [HarmonicTransfer.FarApart] in
lemma err_reg : RegularOn (d.err c) road :=
  (reg_intervalIntegral (H.impulse_reg B) (route c.tip)).sub
    (((RegularOn.const _).div (H.true.moves _).r_reg
      (fun _ ht => ((H.true.moves _).r_pos ht).ne')).mul (H.source_reg B))

omit [HarmonicTransfer.FarApart] in
/-- Differentiated integration-by-parts identity; cancels the high
impulse against the source derivative. -/
lemma err_dot (ht : t ∈ road) :
    HasDerivAt (d.err c)
      (rho (d.o.g c.a t) (d.o.v c.a t) / (d.o.g c.a t).Q * d.base c t) t := by
  have rolls := H.true.rolls c.a
  have dT : HasDerivAt (d.o.T c.a) (d.o.g c.a t).Q t := rolls.T_dial.dot _ ht
  have src : HasDerivAt (d.source c)
      (deriv (d.tone c) (d.o.T c.a t) * (d.o.g c.a t).Q) t :=
    (((H.tone_regular B).diff.differentiableAt Filter.univ_mem).hasDerivAt).comp _ dT
  refine ((derive_intervalIntegral (H.impulse_reg B).ni (route c.tip) ht).sub
    (((hasDerivAt_const _ (2 : 𝓡)).div (rolls.r_dot ht)
      (rolls.r_pos ht).ne').mul src)).congr_deriv ?_
  obtain ⟨q, p⟩ := rolls.pos _ ht
  dsimp only [Pi.div_apply]
  rw [impulse, base, Shape.r]
  field_simp [q.ne', p.ne']
  ring

omit B in
lemma quiet_start : d.Quiet c c.start :=
  ⟨left_mem_uIcc, (mul_le_mul_of_nonneg_right (by norm_num : (3 : 𝓡) ≤ 4)
    accent_pos.le).trans (H.age_start c)⟩

lemma err_start : d.err c c.start = 0 := by
  rw [err, intervalIntegral_same, H.source_quiet B H.quiet_start, mul_zero, sub_zero]

/-- Even far out in the tail we have a *relative* bound: comparison
against an integrand of one sign up to the evaluation time. -/
lemma error_bound (ht : t ∈ d.span c) :
    ‖d.err c t‖ ≤ cap 351 / ‖(d.o.g c.a d.f).Q‖ * ‖d.anchor c t‖ := by
  have reg : RegularOn (deriv (d.err c)) road := by
    rw [deriv_as_dirDerivWithin]
    exact (H.err_reg B).cds_univ open_road [1]
  have sub := uIcc_subset_uIcc left_mem_uIcc ht
  have i := sub.trans (H.path c)
  have primitive : intervalIntegral c.start t (deriv (d.err c)) = d.err c t := by
    rw [intervalIntegral_eq_sub ((H.err_reg B).ni.mono i), H.err_start B, sub_zero]
    intro u hu
    rw [(H.err_dot B (i hu)).deriv]
    exact (H.err_dot B (i hu)).hasDerivWithinAt
  rw [← primitive, anchor, ← one_mul ‖intervalIntegral _ _ (d.base c)‖,
    ← c.polarity_norm, ← norm_smul, ← intervalIntegral_smul ((H.base_reg B).ni.mono i)]
  refine norm_intervalIntegral_le_norm_intervalIntegral (reg.ni.mono i)
    ((NearlyInternalOn.const _).smul ((H.base_reg B).ni.mono i)) (fun _ h => H.base_sign B (sub h))
    (by trop []) ?_
  intro u hu
  rw [(H.err_dot B (i hu)).deriv]
  rcases d.on_or_quiet c (sub hu) with h | h
  · have m := i hu
    rw [rho]
    trop [H.true.rates c.a m, (H.true.day u m).strain, (H.steady_Q c.a m (H.duty h)).1]
  · rw [H.base_quiet B _ h]
    trop []

omit B [HarmonicTransfer.FarApart] in
lemma push_diff (ht : t ∈ road) :
    d.push c t - d.base c t = (d.o.g c.a t).Q * d.err c t := by
  obtain ⟨q, p⟩ := (H.true.moves c.a).pos _ ht
  rw [push, base, err, Shape.r]
  field_simp [q.ne', p.ne']

section

omit [HarmonicTransfer.FarApart]

lemma height_dot (ht : t ∈ road) : HasDerivAt (d.height c) (d.push c t) t :=
  derive_intervalIntegral (H.push_reg B).ni (route c.tip) ht

lemma diff_dial :
    Dial (fun t => d.height c t - d.anchor c t)
      (fun t => (d.o.g c.a t).Q * d.err c t) :=
  Dial.of_deriv ((H.height_reg B).ni.sub (H.dial_anchor B).ni) fun t h => by
    rw [← H.push_diff h]
    exact (H.height_dot B h).sub (derive_intervalIntegral (H.base_reg B).ni (route c.tip) h)

lemma sway_dial :
    Dial (d.sway c) (fun t => (d.o.v c.a t).η * d.height c t) := by
  refine Dial.of_deriv (H.sway_reg B).ni ?_
  intro t ht
  have eta : HasDerivAt (fun s => (d.o.g c.a s).η) (d.o.v c.a t).η t :=
    (H.true.g_dot c.a ht).fst.snd
  refine ((eta.mul (H.height_dot B ht)).sub
    (derive_intervalIntegral ((H.true.moves _).η_reg.mul (H.push_reg B)).ni
      (route c.tip) ht)).congr_deriv ?_
  simp

end

lemma vertical (ht : t ∈ d.span c) :
    ‖d.height c t - d.anchor c t‖ ≤ spn (-1) * ‖d.anchor c t‖ := by
  have mute {u} (h : d.Quiet c u) : d.err c u = 0 := by
    have e := H.error_bound B h.1
    rw [H.silent B h] at e
    exact norm_eq_zero.mp (by trop [e])
  rcases H.sample (H.diff_dial B) (by simp [height, anchor, intervalIntegral_same])
    (fun _ h => by rw [mute h, mul_zero]) ht with z | ⟨_, u, hu, on, e⟩
  · trop [z]
  · trop [e, H.error_bound B on.1, (H.steady_Q c.a (H.record on) (H.duty on)).1, H.increasing B ht hu]

lemma lateral (ht : t ∈ d.span c) :
    ‖d.sway c t‖ ≤ ‖(d.o.g c.a t).r‖ * spn (-1) * ‖d.anchor c t‖ := by
  have mute {u} (h : d.Quiet c u) : d.height c u = 0 := by
    have e := H.vertical B h.1
    rw [H.silent B h] at e
    exact norm_eq_zero.mp (by trop [e])
  rcases H.sample (H.sway_dial B) (by simp [sway, height, intervalIntegral_same])
    (fun _ h => by rw [mute h, mul_zero]) ht with z | ⟨x, u, hu, on, e⟩
  · trop [z]
  · have m := H.record on
    trop [e, H.true.rates c.a m, (H.true.day u m).strain, H.height_on c.a x, H.height_on c.a on,
      H.vertical B on.1, H.increasing B ht hu]

end Law

/-!
### Survival through the aperture

Part of Paper III §RL. Carry the test from its chosen inclination
through to the terminal oracle in final inclination. Normalized
tangent remains near vertical throughout the active signal window.
We propagate a *relative* error against the full sign anchor.

After final spin the vertical sign has flipped, still intact. This
yields a pulse in the terminal sense.
-/

open Spin

/-- Invariant along the retarded/advanced half: a purely vertical
tangent in normalized coordinates, up to tiny **relative** errors. -/
structure Echo (g v : Test) (r : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn v road
  axis : ∀ t ∈ d.span c, (v t).D = 0
  horizontal : ∀ t ∈ d.span c, ‖phi (g t) (v t)‖ ≤ spn (-0.001) * ‖r t‖
  vertical : ∀ t ∈ d.span c, ‖rho (g t) (v t) - r t‖ ≤ spn (-0.001) * ‖r t‖

namespace Echo
variable {d c} {g v : Test} {r : 𝓡 → 𝓡} (e : d.Echo c g v r)
include e

omit [HarmonicTransfer.FarApart] in
lemma ratio (ht : t ∈ d.span c) : (v t).Q / (g t).Q = rho (g t) (v t) := by
  rw [rho, e.axis t ht, zero_div, sub_zero]

lemma level (ht : t ∈ d.span c) : ‖(v t).Q / (g t).Q‖ = ‖r t‖ := by
  rw [e.ratio ht]
  trop [e.vertical _ ht]

lemma loud (ht : t ∈ d.span c) (p : (g t).Pos) :
    ‖(v t).Q‖ = ‖r t‖ * ‖(g t).Q‖ := by
  trop [e.level ht, norm_pos_iff.mpr p.1.ne']

lemma off (ht : t ∈ d.span c) (p : (g t).Pos) (z : r t = 0) : v t = 0 := by
  refine Shape.ext ?_ ?_ (e.axis t ht)
  · rw [Shape.zero_Q, ← norm_eq_zero, e.loud ht p, z, norm_zero, zero_mul]
  · rw [Shape.zero_η, ← norm_eq_zero]
    have i := e.horizontal t ht
    rw [phi, z] at i
    trop [i, norm_pos_iff.mpr (r_pos p).ne']

lemma polarity {a : 𝓡} (ht : t ∈ d.span c) (p : (g t).Pos)
    (right : 0 ≤ a * r t) : 0 ≤ a * (v t).Q := by
  suffices 0 ≤ a * rho (g t) (v t) by
    rwa [← e.ratio ht, ← mul_div_assoc, le_div_iff₀ p.1, zero_mul] at this
  by_contra! neg
  have le := norm_mono (neg_nonneg.mpr neg.le) (le_add_of_nonneg_left right)
  rw [norm_neg, ← sub_eq_add_neg, norm_sub_rev, ← mul_sub] at le
  trop [le, e.vertical _ ht, norm_pos_iff.mpr neg.ne]

end Echo

namespace Law

variable {d c} (H : d.Law)
include H

variable (B : Toot c.bump)
include B

lemma echo_source : d.Echo c (d.o.g c.a) (d.pulse c) (d.anchor c) := by
  refine ⟨((((H.true.moves _).Q_reg.mul (H.height_reg B)).prod (H.sway_reg B)).prod
    (RegularOn.const 0)).ni, fun _ _ => rfl, ?_, ?_⟩
  · intro t ht
    change ‖d.sway c t / (d.o.g c.a t).r‖ ≤ _
    trop [H.lateral B ht]
  · intro t ht
    change ‖(d.o.g c.a t).Q * d.height c t / (d.o.g c.a t).Q - 0 / _ - d.anchor c t‖ ≤ _
    rw [zero_div, sub_zero, mul_div_cancel_left₀ _
      ((H.true.moves _).pos _ (H.path _ ht)).1.ne']
    trop [H.vertical B ht]

section

variable {g v g' : Test} (e : d.Echo c g v (d.anchor c)) (m : Moves g)
include e m

lemma rotate {f : Flag} (hf : f.det = 1) (rel : ∀ t ∈ road, g' t = f.rotate (g t))
    {s : 𝓡} (unit : ‖s‖ = 1)
    (fee : ∀ t, d.On c t → ‖cos (g t) f - s‖ ≤ spn (-0.001) ∧
      ‖sin (g t) f‖ ≤ spn (-0.001)) :
    d.Echo c g' (fun t => f.drotate (g t) (v t)) (fun t => s * d.anchor c t) := by
  refine ⟨Flag.niOn_drotate (.const _) (fun _ _ => hf) m.reg.ni m.pos e.ni,
    fun _ h => (Flag.drotate_D _ _ _).trans (e.axis _ h), ?_, ?_⟩
  · intro t ht
    have mem := H.path _ ht
    rw [rel _ mem, rotate_phi (m.pos _ mem) hf]
    rcases d.on_or_quiet c ht with h | h
    · trop [e.horizontal _ ht, e.vertical _ ht, unit, fee _ h]
    · trop [e.horizontal _ ht, e.vertical _ ht, congrArg norm (H.silent B h)]
  · intro t ht
    have mem := H.path _ ht
    rw [rel _ mem, rotate_rho (m.pos _ mem) hf,
      show ∀ a b x y z : 𝓡, a * x - z - b * y = a * (x - y) + (a - b) * y - z by intros; ring]
    rcases d.on_or_quiet c ht with h | h
    · trop [e.horizontal _ ht, e.vertical _ ht, unit, fee _ h]
    · trop [e.horizontal _ ht, e.vertical _ ht, congrArg norm (H.silent B h)]

lemma shift {L} (rel : ∀ t ∈ road, g' t = Shape.hor L launch g t)
    (fee : ∀ s t, d.On c s → d.On c t →
      ‖L‖ * ‖(g s).Q‖ / ‖(g t).r‖ ≤ spn 1.001) :
    d.Echo c g' (Shape.hor L c.start v) (d.anchor c) := by
  have tip := route c.tip
  refine ⟨Shape.niOn_hor ord tip e.ni _, ?_, ?_, ?_⟩
  · intro t ht
    rw [Shape.hor, Shape.shift_D, e.axis _ ht]
  · have dial : Dial (Shape.clock v c.start) (fun t => (v t).Q) :=
      dial_intervalIntegral (Shape.niOn_Q e.ni) tip
    have quiet (u) (h : d.Quiet c u) : (v u).Q = 0 := by
      rw [e.off h.1 (m.pos _ (H.path _ h.1)) (H.silent B h), Shape.zero_Q]
    intro t ht
    rw [rel _ (H.path _ ht), Shape.hor, Shape.hor, phi_shift]
    rcases H.sample dial (intervalIntegral_same ..) quiet ht with z | ⟨a, u, hu, b, i⟩
    · trop [z, e.horizontal _ ht]
    · rw [e.loud b.1 (m.pos _ (H.record b))] at i
      trop [i, H.increasing B ht hu, fee _ _ b a, e.horizontal _ ht]
  · intro t ht
    rw [rel _ (H.path _ ht), Shape.hor, Shape.hor, rho_shift]
    exact e.vertical _ ht

end

omit B [HarmonicTransfer.FarApart] in
lemma returned (ht : t ∈ road) (c : Call) :
    d.o.g α t = c.sensor.rotate (d.o.g c.a t) := by
  have z : d.o.g c.a t = (inclination c.θ).rotate (d.o.g α t) := by
    rw [Beam.g, a, d.o.slanted, (H.true.valid α ht).rotate_shape]; rfl
  rw [z, sensor, Flag.inv_rotate (det_incl _) ((H.true.moves α).pos t ht)]

lemma echo_in : d.Echo c (d.o.g α) (d.beginTest c) (d.anchor c) := by
  rw [show d.anchor c = (fun t => 1 * d.anchor c t) by simp]
  refine H.rotate B (H.echo_source B) (H.true.moves c.a) c.det
    (fun _ ht => H.returned ht c) norm_one ?_
  intro t ht
  have m := H.record ht
  refine phase_near ((H.true.moves _).pos _ m) c.det (by constructor <;> tfast) ?_
  have f : Sight c.a := view _
  have price := H.true.all f m
  have x : ‖c.sensor.x.2‖ ≤ ‖α‖ := by
    change ‖-((c.θ.val : 𝓡) * α)‖ ≤ _
    generalize c.θ = i
    fin_cases i <;> simp
  rw [U, show c.sensor.x.1 = 1 from rfl, Spin.V]
  trop [price.r, price.η, after_gate (H.active ht), x]

lemma echo_one : d.Echo c d.g₁ (Shape.hor d.L c.start (d.beginTest c)) (d.anchor c) := by
  refine H.shift B (H.echo_in B) (H.true.moves α) (fun _ ht => H.paid ht) ?_
  intro s t a b
  have stable := (H.steady_Q α (H.record a) (H.duty a)).1.trans
    (H.steady_Q α (H.record b) (H.duty b)).1.symm
  trop [stable, H.power, (H.true.all .base (H.record b)).D]

lemma echo_pivot : d.Echo c d.gP (d.testP c.start (d.beginTest c)) (d.anchor c) := by
  rw [show d.anchor c = (fun t => 1 * d.anchor c t) by simp]
  refine H.rotate B (H.echo_one B) H.rolls₁.toMoves d.pivot_det (fun _ => H.spun) norm_one ?_
  intro t a
  have p := H.level (H.record a) (H.active a)
  exact ⟨p.1.trans (by tfast), p.2.trans (by tfast)⟩

lemma echo_two : d.Echo c d.gK
    (Shape.hor d.C c.start (d.testP c.start (d.beginTest c))) (d.anchor c) := by
  refine H.shift B (H.echo_pivot B) H.rollsP.toMoves (fun _ => H.tapped) ?_
  intro s t a b
  have ma := H.record a
  have ga := H.active a
  trop [H.brake, H.clear_last ma (last_gate ga), H.late_r (H.record b) (H.active b), after_gate ga]

lemma echo_out : d.Echo c d.g₂ (d.test₂ c.start (d.beginTest c)) (fun t => -d.anchor c t) := by
  simp_rw [← neg_one_mul (d.anchor c _)]
  refine H.rotate B (H.echo_two B) H.rollsK.toMoves d.tip_det
    (fun _ => H.unveiled) (by simp) ?_
  intro t a
  have m := H.record a
  have x := H.track m (by trop [H.duty a])
  rw [ShearAmplifier.u] at x
  have y : ‖d.w t‖ ≤ spn (-0.002) := by trop [x, H.duty a]
  rw [(H.angle m).1, (H.angle m).2,
    show 1 - 2 / (1 + d.w t ^ 2) - -1 = 2 * d.w t ^ 2 / (1 + d.w t ^ 2) by field_simp; ring]
  constructor <;> trop [y, base_norm (d.w t)]

lemma terminal_pulse :
    Terminal.Pulse d.focus gate finish (d.wire.state (d.o.g α)) c.side
      (d.wire.test c.start (d.o.g α) (d.beginTest c)) := by
  have test := H.test_eq c.tip (d.beginTest c)
  have echo := H.echo_out B
  constructor
  · exact (echo.ni.mono (watch_tape.trans route)).congr (test.symm.mono watch_tape)
  · intro t ht long
    rw [← test (watch_tape ht.1)]
    have h := d.hears c ht
    refine echo.off h (H.rolls₂.pos t (H.path _ h)) ?_
    exact neg_eq_zero.mpr (H.silent B ⟨h, long.le.trans_eq (H.absolute h).symm⟩)
  · intro t ht
    rw [← test (watch_tape ht.1)]
    exact echo.axis t (d.hears c ht)
  · intro t ht
    have mem := watch_tape ht.1
    rw [← test mem, ← H.state_eq mem]
    have h := d.hears c ht
    have low := H.anchor_bound B h
    exact ⟨((echo.level h).trans (norm_neg _)).trans_le low,
      (echo.horizontal t h).trans (by trop [low])⟩
  · intro t ht gap
    have mem := watch_tape ht.1
    rw [← test mem, ← H.state_eq mem]
    have h := d.hears c ht
    exact ((echo.level h).trans (norm_neg _)).trans
      (H.anchor_unit B h ((H.absolute h).trans_le gap.2))
  · have unit : |-c.orientation| = 1 := by rw [abs_neg, c.orientation_abs]
    refine ⟨-c.orientation, (abs_eq zero_le_one).mp unit, ?_⟩
    intro t ht
    rw [← test (watch_tape ht.1)]
    have h := d.hears c ht
    exact echo.polarity h (H.rolls₂.pos t (H.path _ h))
      ((H.aligned B h).trans_eq (neg_mul_neg ..).symm)

end Law

variable [Terminal]

/-- Reading on the specific test. -/
def answer := d.hear c.side (d.o.g α) (d.beginTest c)

/-- Consequently both sides and both inclinations pay the same signal
price through the whole call family, up to the stated loss. -/
lemma reception [Terminal.Law] :
    ∃ h ∈ Icc (cap 800.1)⁻¹ (cap 800.1), ∀ d : Fix, d.Law → ∀ c : Call, Toot c.bump →
      Band ‖d.answer c‖ h ‖sp 0.02‖ := by
  obtain ⟨h, wide, signal⟩ := Terminal.Law.signal
  exact ⟨h, wide, fun _ H _ B => signal H.nominal (H.terminal_pulse B)⟩

end Fix

end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
