module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Screening.Synch
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CabinetEncore
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Cinema.Project
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Unroll
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthAndReplayHelpers
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory

/-!
# Replaying the deep track

`screen`: real replay, **paid** as required for ordinary
preparation, using **the same** winding schedule as the second
asymptotic playback. Cut the replay into pieces — the short
schedule where we launch, then each join — each handled by
`reel` / `read_reel` (Project).

Work with the gates as numbered by `Track`, so cutting from j
to k means going to the *shallower* gate k ≥ j. Size for this reel
is based at gate k. See `Segment`: over any sequence of whole reels,
we factor the pose cheaply via a gate, maintain a falling depth dial,
achieve pure unwinding by the end, match playback throughout.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LaunchDepth.Cinema

open Analysis.AsymptoticField LayerGeneration Set Real
open scoped FastCol FastVector Asymptotic.Hyper

/-! ## Passing to power comparisons on the real representatives -/

variable [Scale]

/-- Positive mark with given natural log of sharp size. -/
def Mark (x : RepresentativeSequence ℝ) (a : ℝ) : Prop :=
  ∃ y : 𝓡, Represents x y ∧ 0 < y ∧ ‖y‖ = exp a

namespace Mark
variable {x y : RepresentativeSequence ℝ} {a b : ℝ}

lemma pos (h : Mark x a) : Ev i, 0 < x i :=
  let ⟨_, r, p, _⟩ := h; Represents.zero.lt r p

lemma congr (h : Mark x a) (e : Ev i, x i = y i) : Mark y a :=
  let ⟨_, r, p, n⟩ := h; ⟨_, r.congr e, p, n⟩

lemma mul (h : Mark x a) (k : Mark y b) :
    Mark (fun i => x i * y i) (a + b) :=
  let ⟨_, r, p, n⟩ := h
  let ⟨_, s, q, m⟩ := k
  ⟨_, r.mul s, mul_pos p q, by rw [norm_mul, n, m, exp_add]⟩

lemma inv (h : Mark x a) : Mark (fun i => (x i)⁻¹) (-a) :=
  let ⟨_, r, p, n⟩ := h
  ⟨_, r.inv p.ne', inv_pos.mpr p, by rw [norm_inv, n, exp_neg]⟩

lemma div (h : Mark x a) (k : Mark y b) : Mark (fun i => x i / y i) (a - b) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using h.mul k.inv

lemma pow (h : Mark x a) (d : ℕ) : Mark (fun i => x i ^ d) (d * a) :=
  let ⟨_, r, p, n⟩ := h
  ⟨_, r.pow d, pow_pos p _, by rw [norm_pow, n, exp_nat_mul]⟩

lemma sqrt (h : Mark x a) : Mark (fun i => √(x i)) (a / 2) :=
  let ⟨_, r, p, n⟩ := h
  ⟨_, r.csqrt, csqrt_pos.mpr p, by rw [norm_csqrt p.le, n, exp_half]⟩

lemma le (h : Mark x a) (k : Mark y b) (g : a < b) :
    Ev i, x i ≤ y i := by
  obtain ⟨_, r, _, n⟩ := h
  obtain ⟨_, s, q, m⟩ := k
  have l := r.lt s (col_lt q.le (by rwa [n, m, exp_lt_exp]))
  exact l.mono fun _ => le_of_lt

lemma npow (a) : Mark (scalePower a) a := ⟨_, represents_cpowN a, cpowN_pos a, norm_cpowN a⟩

lemma unit {z : 𝓡} (r : Represents x z) (p : 0 < z) (n : ‖z‖ = 1) : Mark x 0 :=
  ⟨_, r, p, n.trans exp_zero.symm⟩

lemma const (c) (hc : 0 < c) : Mark (fun _ => c) 0 :=
  unit (represents_fixed c) (fixed_pos_iff.mpr hc) (norm_fixed hc.ne')

lemma one : Mark (fun _ => 1) 0 := const 1 zero_lt_one

lemma within {z : RepresentativeSequence ℝ} {d} (k : Mark z d) (h : Mark x a) (h' : Mark y b)
    (l : a < d + b) (r : b < d + a) :
    Ev i, Within (z i) (x i) (y i) :=
  (h.le (k.mul h') l).and (h'.le (k.mul h) r)

lemma log {z : 𝓡} (r : Represents x z) (p : 0 < z) : Mark x (log ‖z‖) :=
  ⟨_, r, p, (exp_log (norm_pos_iff.mpr p.ne')).symm⟩

lemma bounds {z : RepresentativeSequence ℝ} (h : Mark x a) (k : Mark y b)
    (box : Ev i, z i ∈ Icc (x i) (y i)) {r : 𝓡} (hr : Represents z r) :
    ‖r‖ ∈ Icc (exp a) (exp b) := by
  obtain ⟨_, s, p, n⟩ := h
  obtain ⟨_, t, _, m⟩ := k
  have low := s.le hr (box.mono fun _ e => e.1)
  rw [← n, ← m]
  exact ⟨norm_mono p.le low, norm_mono (p.le.trans low)
    (hr.le t (box.mono fun _ e => e.2))⟩

variable [p : Params] [Cache] [Cache.Pins]

lemma of_pin {j : ℕ} {e : ℝ}
    (h : ∀ {n b}, Pinned n b → b.tierBudget j = n ^ e) :
    Mark (fun i => (Cache.p i).tierBudget j) e :=
  (npow _).congr (Cache.Pins.has.mono fun _ pin => (h pin).symm)

lemma keel : Mark (fun i => (Cache.p i).keel) (p.S 252) :=
  of_pin Pinned.at_30000

lemma κ : Mark (fun i => (Cache.p i).κ) Expo.κ :=
  of_pin Pinned.at_160000

lemma Rs : Mark (fun i => (Cache.p i).Rs) Expo.eulerDepth :=
  of_pin Pinned.at_220000

lemma Rf : Mark (fun i => (Cache.p i).Rf) (p.B 870) :=
  of_pin Pinned.at_180000

lemma V : Mark (fun i => (Cache.p i).V) Expo.visc :=
  of_pin Pinned.at_250000

lemma geom : Mark (fun i => (Cache.p i).geom) (p.S 211) :=
  of_pin Pinned.at_110000

end Mark

open Asymptotic.Wind LocalizedVorticity.Lens Cadence BufferedCylinder

/-! ## A one-leg cost estimate -/

omit [Scale] in
lemma cheap_of_small {T : VortexWinding.Twin} {k : ℕ} (l : T.Law k) (hk : 1 ≤ k)
    (s : Excursion.Spot) {b : TierBudgets} {o : Booth} {q r : ℝ}
    (one : 1 ≤ q) (pos : 0 < r) (hi : r ≤ q) (lo : r⁻¹ ≤ q)
    (deg : (T.m : ℝ) ^ s.depth ≤ q)
    (tiny : q * q ≤ b.keel) (cost : 100 * (q * q * q) * q ≤ o.P) :
    Cheap T r b o s := by
  obtain ⟨a, c⟩ := l.cheap_knobs hk
  rw [pow_one] at a c
  have la := (pow_le_pow_left₀ l.L_pos.le a _).trans deg
  have kn := zero_le_one.trans l.K_ge
  have kc := (pow_le_pow_left₀ kn c _).trans deg
  have qn := zero_le_one.trans one
  have ge : r ≤ scale T r s := le_mul_of_one_le_right pos.le (one_le_pow₀ l.one_le_L)
  refine ⟨pos.trans_le ge, (mul_le_mul hi la (by positivity) qn).trans tiny, ?_, ?_⟩
  · exact (inv_anti₀ pos ge).trans (lo.trans ((le_mul_of_one_le_right qn one).trans tiny))
  · apply ((l.ambient_bound _).dilate one pos.ne' (by rwa [abs_of_pos pos])
      (by rwa [abs_of_pos (inv_pos.mpr pos)])).mono
    rw [mul_pow, mul_pow]
    refine le_trans ?_ cost
    gcongr

/-! ## The stack and its prices

After placement through the split, stack of zero-angle steps.
The `afterSplit` scale for the stack is of unit price. But see
`level_mark` for **depth** prices: includes the native flat depth,
for a total matching the depth of the corresponding gate. -/

-- Common context throughout the proof of the screening step.

variable [p : Params] [Roster] [Cabinet] [Record] [Day] [Hall] [Encore] [Act] [Cache]
    [LayerGeneration.Venue] [Separated p] [Stocked] [Compatible] [GridOK]

/-- Index at gate j, measured outwards from the split. -/
def idx (j : ℕ) := Act.extra' + t2.L.steps (t2.m - j)

def native := csqrt (Roster.cast.degree * kappa)

/-- Needle with empty replay fields. Stack indices needn't be strictly additive
across scales: all ordinary claims are eventually along the ultrafilter. -/
def bone (i : ℕ) : Needle where
  p := Cache.p i
  booth := Venue.booth i
  t := Cabinet.kit.T i
  w := Cabinet.kit.W i
  R0 := reprSeq native i
  d0 := reprSeq afterSplit i
  is := (idx 0).seq i
  fin := (idx nodeF).seq i
  s := reprSeq t2.launch i
  f := 0
  R := 0
  M := .refl

def base (j : ℕ) : RepresentativeSequence ℝ := fun i => (bone i).size ((idx j).seq i)

def level (j : ℕ) : RepresentativeSequence ℝ := fun i => (bone i).depth ((idx j).seq i)

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked] [Compatible] in
lemma fits_idx (j) : t2.D.s.fits (idx j) :=
  GridOK.fits_extra'.add (GridOK.timed₂.laws.fits_steps _)

omit [Cache] [Venue] [Separated p] [GridOK] in
lemma taken : t2.D.twin.Taken Cabinet.kit.T Cabinet.kit.r := by
  change Encore.deck.twin.Taken _ _
  rw [Compatible.twin]
  exact Stocked.valid.twin

omit [Record] [Separated p] [Compatible] [GridOK] in
lemma twin (i) : (bone i).t.Law (Cabinet.kit.k i) :=
  Stocked.valid.law i

omit [Separated p] in
lemma split_shot : Shot t2.D Cabinet.kit.T (fun i => (bone i).d0) afterSplit :=
  ⟨⟨_, taken⟩, represents_reprSeq _, GridOK.pos_after, GridOK.norm_after⟩

omit [Separated p] in
lemma shot (j) : Shot t2.D Cabinet.kit.T (base j) (t2.base j) := by
  refine ⟨⟨_, taken⟩, ?_, GridOK.timed₂.laws.base_pos j, GridOK.timed₂.laws.base_norm j⟩
  have e : t2.base j = afterSplit * t2.D.s.size (idx j) := by
    rw [idx, t2.D.s.size_add GridOK.fits_extra' (GridOK.timed₂.laws.fits_steps _),
      ← mul_assoc]
    rfl
  rw [e]
  exact split_shot.radius.mul (taken.size (fits_idx j) (Hyper.mk_seq _))

section

omit [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked] [Compatible]

lemma native_arg : 0 < Roster.cast.degree * kappa :=
  mul_pos (Nat.cast_pos.mpr Roster.cast.pos) (Day.deck.s.len_pos GridOK.fits_split)

lemma native_pos : 0 < native := csqrt_pos.mpr native_arg

lemma norm_native : ‖native‖ = exp (Cadence.delta / 2) := by
  rw [native, norm_csqrt native_arg.le, norm_mul, GridOK.norm_kappa,
    norm_natCast_col Roster.cast.pos.ne', one_mul, exp_half]

end

omit [Record] [Separated p] [Stocked] [Compatible] in
lemma native_mark : Mark (fun i => (bone i).R0) (Cadence.delta / 2) :=
  ⟨native, represents_reprSeq _, native_pos, norm_native⟩

omit [Record] [Stocked] [Compatible] in
lemma native_one : Ev i, 1 ≤ (bone i).R0 :=
  Mark.one.le native_mark (show 0 < p.B 800 / 2 by separate)

section

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked] [Compatible]

lemma norm_len_idx (j) :
    ‖t2.D.s.len (idx j)‖ =
      exp (0.1 * Cadence.delta) * Act.loom.turns ^ (Act.loom.passes - j) := by
  rw [idx, t2.D.s.len_add GridOK.fits_extra' (GridOK.timed₂.laws.fits_steps _),
    norm_mul, GridOK.timed₂.laws.norm_len, show ‖t2.D.s.len Act.extra'‖ = _
      from GridOK.len_extra']
  rfl

lemma turns_pos : 0 < Act.loom.turns := zero_lt_one.trans_le turns₂

lemma R_pos (j) : 0 < R₂ j := zero_lt_one.trans_le (gear₂.one_le j)

end

omit [Separated p] in
lemma level_mark (j) : Mark (level j) (log (R₂ j)) := by
  have p := t2.D.s.len_pos (fits_idx j)
  have hd : Represents (fun i => ((bone i).t.d : ℝ) ^ (idx j).seq i)
      (csqrt (t2.D.s.len (idx j))) := by
    apply (taken.len (fits_idx j) (Hyper.mk_seq _)).csqrt.congr
    filter_upwards with i
    rw [VortexWinding.Twin.m, Nat.cast_pow, pow_right_comm, sqrt_sq (by positivity)]
    rfl
  refine ⟨_, (represents_reprSeq native).mul hd, mul_pos native_pos (csqrt_pos.mpr p), ?_⟩
  rw [exp_log (R_pos _), norm_mul, norm_native, norm_csqrt p.le, norm_len_idx,
    R₂, sqrt_mul (exp_pos _).le, ← mul_assoc, ← exp_half, ← exp_add,
    show Cadence.delta / 2 + (0.1 * Cadence.delta) / 2 = rNeck by unfold rNeck; ring]

omit [Record] [Compatible] in
lemma monotone_depth : Ev i,
    (∀ j, 1 ≤ (bone i).depth j) ∧ Monotone (bone i).depth := by
  filter_upwards [native_one] with i p
  have l := twin i
  have d := (show (1 : ℝ) ≤ 3 by norm_num).trans l.d_ge
  exact ⟨fun _ => one_le_mul_of_one_le_of_one_le p (one_le_pow₀ d),
    fun _ _ le => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d le) (zero_le_one.trans p)⟩

omit [Record] [Day] [Hall] [Encore] [Act] [Cache] [Venue] [Separated p] [Compatible] [GridOK]
    p in
lemma k_large (h : ℕ) : Ev i, h ≤ Cabinet.kit.k i := by
  exact Stocked.valid.big h

variable [Routes] [Cache.Pins]

-- The number of powers for which degree beats coil costs is
-- unbounded. Fix enough to make even the accumulated cost,
-- under polynomial total-degree bound, affordably small.
omit [Record] [Compatible] [GridOK] [Routes] in
lemma slack : Ev i, ∀ j : ℕ,
    ((bone i).t.d : ℝ) ^ j ≤ (Cache.p i).V ^ 10 →
    ((bone i).t.L : ℝ) ^ j ≤ (Cache.p i).keel ∧ (bone i).t.K ^ j ≤ (Cache.p i).keel := by
  have s : 0 < p.S 252 := by separate
  obtain ⟨h, hp, high⟩ : ∃ h : ℕ, h ≠ 0 ∧
      (↑(20 : ℕ) * Expo.visc) < h * p.S 252 := by
    obtain ⟨h, l⟩ := exists_nat_gt ((↑(20 : ℕ) * Expo.visc) / p.S 252)
    exact ⟨h + 1, Nat.succ_ne_zero _, (div_lt_iff₀ s).mp (l.trans (by simp))⟩
  filter_upwards [k_large h, Mark.keel.pos, (Mark.V.pow 20).le (Mark.keel.pow h) high]
    with i le q big
  have l := twin i
  intro j depth
  have key (x : ℝ) (n : 0 ≤ x) (b : x ^ h ≤ (bone i).t.m) :
      x ^ j ≤ (Cache.p i).keel := by
    apply le_of_pow_le_pow_left₀ hp q.le
    rw [pow_right_comm]
    refine (pow_le_pow_left₀ (pow_nonneg n _) b _).trans (le_trans ?_ big)
    rw [VortexWinding.Twin.m, Nat.cast_pow, pow_right_comm,
      show 20 = 10 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) depth _
  obtain ⟨u, v⟩ := l.cheap_knobs le
  exact ⟨key _ (by positivity) u, key _ (zero_le_one.trans l.K_ge) v⟩

omit [Record] [Day] [Hall] [Encore] [Act] [Venue] [Compatible] [GridOK] [Routes] in
lemma ward_cost : Ev i, Cabinet.kit.P i ≤ (Cache.p i).keel := by
  filter_upwards [Cache.Pins.has, Stocked.valid.slow (p.S 252) (by separate)]
    with i pin le
  rw [TierBudgets.keel, pin.at_30000]
  exact (le_abs_self _).trans (show _ ≤ scalePower _ _ by simpa using le)

omit [Routes] in
lemma geo : Ev i, (bone i).GeoOK := by
  have w : 0 < p.S 252 := by separate
  have place := Mark.unit split_shot.radius split_shot.pos split_shot.norm
  have a := level_mark 0
  rw [GridOK.top₂, log_exp] at a
  have low := (log_exp _).symm.trans_le (log_le_log (exp_pos _) GridOK.f.lo)
  have high := (log_le_log (R_pos _) GridOK.f.hi).trans_eq (log_exp _)
  filter_upwards [ward_cost, slack,
    Mark.keel.within native_mark Mark.κ.sqrt (lt_add_of_pos_left _ w) (lt_add_of_pos_left _ w),
    Mark.keel.within place Mark.one (lt_add_of_pos_left _ w) (lt_add_of_pos_left _ w),
    Mark.keel.within a Mark.Rs (lt_add_of_pos_left _ w) (lt_add_of_pos_left _ w),
    Mark.keel.within (level_mark nodeF) Mark.Rf
      (high.trans_lt (by rw [add_comm]; exact add_lt_add_left (by separate) _))
      (low.trans_lt (lt_add_of_pos_left _ w))]
    with i c sl sp pl h₁ h₂
  refine ⟨⟨_, twin i⟩, ⟨_, c, Stocked.valid.real i⟩, (Stocked.valid.degree i).trans c,
    sl, ?_, pl, h₁, h₂⟩
  rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]; exact sp

/-! ### From split to gates -/

def stack (n : Hyper ℕ) (i : ℕ) := (bone i).stack (n.seq i)

def line (n : Hyper ℕ) (i : ℕ) : List Ang := List.replicate (n.seq i) 0

omit [Scale] [Roster] [Cabinet] [Record] [Day] [Hall] [Encore] [Act] [Cache] [Venue]
    [Separated p] [Stocked] [Compatible] [GridOK] [Routes] [Cache.Pins] p in
lemma line_eq (n) : Hyper.mk (line n) = zeros n := by transfer i; rfl

omit [Separated p] [Routes] [Cache.Pins] in
lemma stack_add (s t : Hyper ℕ) : Ev i,
    stack (s + t) i 1 = anchor (bone i).t ((bone i).size (s.seq i)) (line t i) 1 ∘ stack s i 1 := by
  have e : Ev i, (s + t).seq i = s.seq i + t.seq i := by
    apply Hyper.mk_eq.mp
    rw [Hyper.mk_seq]; transfer i; rfl
  filter_upwards [e, Represents.zero.lt split_shot.radius split_shot.pos] with i ei pos
  have l := twin i
  have n := l.L_pos.ne'
  simp only [stack, Needle.stack, anchor, line]
  rw [ei, VortexWinding.Twin.stack_add _ n, Motion.dilate_trans _ _ pos.ne',
    Motion.dilate_dilate _ (pow_ne_zero _ n) pos.ne', VortexWinding.Twin.ambient_zeros]
  rfl

-- via placement to the shallower root of this winding, then
-- on to gate j.
omit [Separated p] [Routes] [Cache.Pins] in
lemma emit_stack (j) {y x} (hx : VRep y x) :
    VRep (fun i => stack (idx j) i 1 (y i))
      (t2.anchor j (t2.D.anchor afterSplit 0 (zeros Act.extra') x)) := by
  have e := GridOK.fits_extra'
  have h : Shot t2.D Cabinet.kit.T (fun i => (bone i).size (Act.extra'.seq i)) t2.r :=
    ⟨⟨_, taken⟩, split_shot.radius.mul (taken.size e (Hyper.mk_seq _)),
      GridOK.timed₂.setup.pos_r, GridOK.timed₂.setup.norm_r⟩
  have v := split_shot.anchor_f (line_eq _) (by rw [zeros_length]; exact e) hx
  apply (h.anchor_f (line_eq _) (by rw [zeros_length]; exact GridOK.timed₂.laws.fits_steps _) v).congr
  filter_upwards [stack_add Act.extra' (t2.L.steps (t2.m - j))] with i ei
  rw [idx, ei, Function.comp_apply]
  simp only [anchor, line, VortexWinding.Twin.ambient_zeros]
  rfl

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked] [Compatible] [Routes]
    [Cache.Pins] in
lemma log_turns : log Act.loom.turns ≤ p.S 270 :=
  (log_le_log turns_pos GridOK.timed₂.mesh).trans_eq (log_exp _)

/-! ## Cost of a reel -/

/-- Cheap depth cap shared by all reels. -/
def limit := t2.L.d.cap

def load : RepresentativeSequence ℝ := fun i => ((bone i).t.m : ℝ) ^ limit.seq i

def speed : RepresentativeSequence ℝ := reprSeq t2.β

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked] [Compatible] [Routes]
    [Cache.Pins] in
lemma pace : Mark speed (-p.S 214) :=
  ⟨_, represents_reprSeq _, GridOK.timed₂.setup.pos_β, GridOK.timed₂.speed⟩

def minDur : RepresentativeSequence ℝ := scalePower (-p.S 213.9)

variable [Venue.Ap] [Venue.Receipt]

omit [Separated p] [Stocked] [GridOK] [Routes] in
lemma permit : Ev i,
    Permit (Cache.p i) (Venue.booth i) (minDur i) (bone i).t (Record.G i) := by
  filter_upwards [Compatible.pulse.permit, Cache.Pins.has,
    Venue.Ap.aperture, Venue.Receipt.covers] with i h pin ap cov
  exact h _ _ pin ap cov

omit [Roster] [Cabinet] [Record] [Day] [Hall] [Encore] [Act] [Separated p]
  [Stocked] [Compatible] [GridOK] [Routes] [Venue.Receipt] in
lemma cost : Mark (fun i => (Venue.booth i).P) (p.S 213.5) := by
  apply (Mark.npow _).congr
  filter_upwards [Cache.Pins.has, Venue.Ap.aperture] with i pin ap
  rw [ap.cost, pin.at_100000]
  rfl

omit [Record] [Stocked] [Compatible] [GridOK] [Routes] [Venue.Receipt] in
lemma discount : Ev i, 2 * (Venue.booth i).P ^ 3 ≤ (bone i).p.geom :=
  ((Mark.const 2 (by norm_num)).mul (cost.pow 3)).le Mark.geom (by separate)

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked]
  [Compatible] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma fits_limit : t2.D.s.fits limit := GridOK.timed₂.setup.frame.fits_dcap

omit [Separated p] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma mark_load : Mark load (3 * log Act.loom.turns) :=
  ⟨_, taken.len fits_limit (Hyper.mk_seq _), t2.D.s.len_pos fits_limit, by
    rw [limit, GridOK.timed₂.setup.frame.len_dcap, show (3 : ℝ) = ↑(3 : ℕ) by norm_num,
      exp_nat_mul, exp_log turns_pos]; rfl⟩

omit [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma load_le : Ev i, load i ≤ scalePower (p.S 260) i := by
  refine mark_load.le (Mark.npow _) ?_
  refine (mul_le_mul_of_nonneg_left log_turns (by norm_num)).trans_lt ?_
  separate

-- Pay spatial costs over this whole depth cap. See `durations` for time costs.
omit [Routes] [Venue.Receipt] in
lemma affordable (j) : Ev i, ∀ s : Excursion.Spot, s.depth ≤ limit.seq i →
    Cheap (bone i).t (base j i) (Cache.p i) (Venue.booth i) s := by
  have r := Mark.unit (shot j).radius (shot j).pos (shot j).norm
  have q := Mark.npow (p.S 260)
  have bill := ((Mark.const 100 (by norm_num)).mul ((q.mul q).mul q)).mul q
  filter_upwards [k_large 1, load_le, Mark.one.le q (by separate), r.pos,
    r.le q (by separate), r.inv.le q (by separate),
    (q.mul q).le Mark.keel (by separate), bill.le cost (by separate)]
    with i k d one pos hi lo tiny pay
  have l := twin i
  intro s depth
  exact cheap_of_small l k s one pos hi lo ((pow_le_pow_right₀ l.one_le_m depth).trans d) tiny pay

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Stocked]
  [Compatible] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma tick_bound : -p.S 260 ≤ log t2.L.tick := by
  rw [Excursion.Loom.tick, log_inv, log_pow, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left log_turns (by norm_num)).trans ?_
  separate

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Stocked]
  [Compatible] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma durations {U : Excursion.Schedule Excursion.Spot} (h : U.Performs t2.L.tick) :
    Ev i, ∀ e ∈ U.seq i, minDur i ≤ speed i * e.dur := by
  apply holds_all.mpr
  intro e
  apply holds_imp.mpr
  intro mem
  have m : Hyper.mk e ∈ U := by transfer i [mem]; exact mem
  have rp : Represents (fun i => (e i).dur) (Hyper.mk e).dur.col := by
    exact Hyper.projectsTo_mk.mp (h.upper m).moderate.represents
  apply (Mark.npow _).le (pace.mul (Mark.log rp (h.positive m)))
  exact lt_of_lt_of_le (by separate) (add_le_add le_rfl
    (tick_bound.trans (log_le_log h.min (h.lower m))))

omit [Routes] [Venue.Receipt] in
lemma affordable_word {U : Excursion.Schedule Excursion.Spot} (j) (h : U.Performs t2.L.tick)
    (up : U.UpperDepth limit) : Ev i, ∀ e ∈ U.seq i,
      Cheap (bone i).t (base j i) (Cache.p i) (Venue.booth i) e.atom ∧
        minDur i ≤ speed i * e.dur := by
  have u : Ev i, ∀ e ∈ U.seq i, e.atom.depth < limit.seq i := by
    generalize limit = n at up ⊢
    transfer i [up]; exact up
  filter_upwards [affordable j, durations h, u] with i cheap d lim
  exact fun e m => ⟨cheap _ (lim e m).le, d e m⟩

omit [Routes] [Venue.Ap] [Venue.Receipt] in
lemma sweep_cost {j k} (adj : R₂ j ≤ Act.loom.turns * R₂ k)
    {D : RepresentativeSequence ℝ} (time : Mark D (-p.S 214)) :
    Ev i, level j i ≤ (Cache.p i).geom * level k i ∧
      level j i * 100000 / D i ≤ (Cache.p i).geom * level k i := by
  have gap : log (R₂ j) ≤ log (R₂ k) + p.S 270 := by
    refine (log_le_log (R_pos j) adj).trans ?_
    rw [log_mul turns_pos.ne' (R_pos k).ne', add_comm]
    exact add_le_add le_rfl log_turns
  have top := Mark.geom.mul (level_mark k)
  refine ((level_mark j).le top ?_).and
    ((((level_mark j).mul (Mark.const 100000 (by norm_num))).div time).le top ?_)
  · rw [add_comm]
    exact gap.trans_lt (by gcongr; separate)
  · rw [add_zero, sub_lt_iff_lt_add, add_comm (p.S 211), add_assoc]
    exact gap.trans_lt (by gcongr; separate)

/-! ## Cutting the schedule -/

/-- A piece of playback: from level j (at time A) to gate k.
Anchored at stack j; over stack k, a scheduled traversal
from s steps deeper. Thus we can project it (also *over
stack k*), getting playback including positioning.
The depth cost during this piece is modeled by either level. -/
structure Cut (U : Excursion.Schedule Excursion.Spot) (j k : ℕ) (s : Hyper ℕ) (A : 𝓡) : Prop where
  adjacent : R₂ j ≤ Act.loom.turns * R₂ k
  index : idx j = idx k + s
  can : t2.D.Can (t2.base k) U t2.L.tick limit (zeros s) .nil
  time : t2.gate k = A + t2.β * U.time
  site (t) : t ∈ Icc A (t2.gate k) → (LaunchDepth.Track.site t2) 0 t ∈ Icc j k
  same (t) : t ∈ Icc A (t2.gate k) →
    t2.whole.Same ((t2.delay A (t2.D.replay (t2.base k) 0 U)).pre (t2.anchor k) (t2.inv k)) t

omit [Scale] [Roster] [Cabinet] [Record] [Day] [Hall] [Encore] [Act] [Cache] [Venue] [Separated p]
  [Stocked] [Compatible] [GridOK] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma collar_pos : 0 < Cadence.collar := exp_pos _

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p]
  [Stocked] [Compatible] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma short : Cut (t2.L.short 0) 0 0 0 t2.launch := by
  have h := GridOK.timed₂.laws
  refine ⟨le_mul_of_one_le_left (R_pos _).le turns₂, (add_zero _).symm, ?_, ?_, ?_, ?_⟩
  · rw [zeros_zero]
    exact GridOK.timed₂.setup.frame.can_short (h.base_norm _) (Nat.zero_le _)
  · rw [← h.start_zero, Track.start, sub_add_cancel]
  · intro t ht
    exact ⟨Nat.zero_le _, Routes.routes₂.site_to le_rfl (subset_thicken collar_pos ht.2)⟩
  · intro t ht
    rw [← h.start_zero]
    exact h.same_short (subset_thicken h.pause_pos ht)

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p]
  [Stocked] [Compatible] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma join {j} (hj : j < t2.m) :
    Cut (t2.L.join j) j (j + 1) (t2.L.steps 1) (t2.gate j) := by
  have h := GridOK.timed₂.laws
  refine ⟨?_, ?_, GridOK.timed₂.setup.frame.can_join (h.base_norm _) hj, h.gate_succ hj,
    ?_, fun _ m => h.same_join hj (subset_thicken h.pause_pos m)⟩
  · rw [gear₂.step hj, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (R_pos _).le
    exact (sqrt_le_left turns_pos.le).mpr (le_self_pow₀ turns₂ (by decide))
  · rw [idx, idx, add_assoc, show t2.m - j = t2.m - (j + 1) + 1 by omega, Excursion.Loom.steps_add]
  · intro t m
    exact ⟨Routes.routes₂.site_from 0 hj.le (subset_thicken collar_pos m.1),
      Routes.routes₂.site_to (Nat.zero_le _) (subset_thicken collar_pos m.2)⟩

open LayerGeneration.Unroll

abbrev Elastic (n : Needle) :=
  Unroll n n.p.geom (fun i => n.stack i 1) n.depth

structure Picture (t : 𝓡) (f v : RepresentativeSequence (R3 → R3))
    (cost : RepresentativeSequence ℝ) : Prop
    extends Readout f v (t2.whole.f t ∘ t2.D.anchor afterSplit 0 (zeros Act.extra'))
      (t2.whole.cmd t) where
  price {r : 𝓡} : Represents cost r → Within Act.loom.turns ‖r‖ (R₂ (LaunchDepth.Track.site t2 0 t))

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked]
  [Compatible] [GridOK] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma Picture.congr {t f v cost} (h : Picture t f v cost) {g w bill}
    (e : Ev i, g i = f i ∧ w i = v i ∧ bill i = cost i) :
    Picture t g w bill where
  pose hx := (h.pose hx).congr (e.mono fun _ hi => congrFun hi.1.symm _)
  velocity hx b := (h.velocity hx b).congr (e.mono fun _ hi => congrFun hi.2.1.symm _)
  price hr := h.price (hr.congr (e.mono fun _ hi => hi.2.2))

/-- Segment matches. Includes an `Unroll` frame by frame over ℝ,
with a pose cheap via an intermediate level at appropriate depth.
Also synchronized, white-box (`picture`): queried after winding
to index j, hear the same anchored motion; depth matches too up
to the factor `turns` (one-block degree). -/
structure Segment (j k : ℕ) (a z : RepresentativeSequence ℝ)
    (R : RepresentativeSequence (ℝ → ℝ)) (M : RepresentativeSequence Motion) : Prop where
  elastic : Ev i, Elastic (bone i) ((idx k).seq i) ((idx j).seq i) (a i) (z i) (R i) (M i)
  stop : Represents z (t2.gate k)
  picture {u t} : (Ev i, u i ∈ Icc (a i) (z i)) → Represents u t →
    Picture t (fun i => M i (u i) ∘ stack (idx j) i 1)
      (fun i => (M i).velocity (u i)) (fun i => R i (u i))

/-! ## Deploying a piece -/

def endTime (U : Excursion.Schedule Excursion.Spot)
    (a : RepresentativeSequence ℝ) : RepresentativeSequence ℝ :=
  fun i => finish (U.seq i) (a i) (speed i)

def ramp (j k : ℕ) (a z : RepresentativeSequence ℝ) :=
  fun i => sweep (a i) (z i) (level j i) (level k i)

def Playing (U : Excursion.Schedule Excursion.Spot) (k : ℕ) (s : Hyper ℕ)
    (a : RepresentativeSequence ℝ) (M : RepresentativeSequence Motion) : Prop :=
  Ev i, Reel (bone i).t (base k i) (Record.G i) (Cache.p i) (Venue.booth i)
    (U.seq i) (line s i) [] (a i) (speed i) (M i)

namespace Cut
variable {U : Excursion.Schedule Excursion.Spot} {j k : ℕ}
  {s : Hyper ℕ} {A : 𝓡} {a : RepresentativeSequence ℝ}
  (c : Cut U j k s A)
include c

omit [Routes] in
lemma playing (a : RepresentativeSequence ℝ) : ∃ M, Playing U k s a M := by
  unfold Playing
  apply holds_exists.mp
  have tr : Ev i, Excursion.Word.Trace (line s i) (U.seq i) [] := by
    have h := c.can.trace
    rw [← line_eq] at h
    transfer i [h]; exact h
  have pos : Ev i, 0 < (U.seq i).length := by
    have h := c.can.performs.pos
    transfer i [h]; exact h
  filter_upwards [Venue.Ap.aperture, permit, tr, pos, (Mark.npow (-p.S 213.9)).pos,
    affordable_word k c.can.performs c.can.upper]
    with i ap pmt t p d cheap
  exact reel ap.toGood pmt t p d cheap _

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked]
  [Compatible] [GridOK] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma stop (start : Represents a A) : Represents (endTime U a) (t2.gate k) := by
  rw [c.time]
  exact represents_finish c.can.performs.slow (Hyper.mk_seq _) start (represents_reprSeq _)

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked]
  [Compatible] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma duration (start : Represents a A) :
    Mark (fun i => endTime U a i - a i) (-p.S 214) := by
  have h := (c.stop start).sub start
  rw [c.time, add_sub_cancel_left] at h
  exact ⟨_, h, mul_pos GridOK.timed₂.setup.pos_β c.can.performs.time_pos,
    by rw [norm_mul, c.can.performs.norm, mul_one, GridOK.timed₂.speed]⟩

omit [Roster] [Cabinet] [Record] [Cache] [Venue] [Separated p] [Stocked]
  [Compatible] [GridOK] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma order : Ev i, (idx k).seq i ≤ (idx j).seq i := by
  change Hyper.mk (idx k).seq ≤ Hyper.mk (idx j).seq
  rw [Hyper.mk_seq, Hyper.mk_seq, c.index]; exact le_self_add

omit [Separated p] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma switch : Ev i, stack (idx j) i 1 =
    anchor (bone i).t (base k i) (line s i) 1 ∘ stack (idx k) i 1 := by
  rw [c.index]
  exact stack_add (idx k) s

variable {M : RepresentativeSequence Motion}

-- Ramp between levels through the reel; factor poses via stack k.
omit [Routes] [Venue.Receipt] in
lemma elastic (start : Represents a A) (plays : Playing U k s a M) :
    Ev i, Elastic (bone i) ((idx k).seq i) ((idx j).seq i) (a i) (endTime U a i)
      (ramp j k a (endTime U a) i) (M i) := by
  have one := Mark.one.le Mark.geom (by separate)
  filter_upwards [plays, discount, c.order, monotone_depth, c.switch, (c.duration start).pos, one,
    sweep_cost c.adjacent (c.duration start)]
    with i h cheap' le mono switch pos g bill
  have drop := sweep_drop (sub_pos.mp pos) (mono.1 _) (mono.2 le)
    (zero_le_one.trans g) bill.2
  refine ⟨le, h.paid, drop, ?_, ?_⟩
  · intro x
    change M i _ (stack (idx j) i 1 x) = _
    rw [switch, Function.comp_apply]
    have e := h.endpoint
    rw [anchor_nil] at e
    exact congrFun e _
  · intro t ht
    obtain ⟨F, f, e⟩ := h.factor ht
    obtain ⟨l, r⟩ := drop.range t
    refine ⟨_, ⟨le_rfl, le⟩,
      ⟨r.trans bill.1, l.trans (le_mul_of_one_le_left (drop.pos trivial).le g)⟩,
      F, f.mono cheap', ?_⟩
    intro x
    change M i _ (stack (idx j) i 1 x) = _
    rw [switch, Function.comp_apply]
    exact congrFun e _

-- Projection via stack k: `emit_stack` enters the reel exactly how `switch`
-- wants; `same` identifies the resulting pose with that of whole playback.
omit [Routes] in
lemma segment [Play.Laws] [VJet.ColFunctions]
    (start : Represents a A) :
    ∃ z R M, Segment j k a z R M := by
  obtain ⟨M, m⟩ := c.playing a
  have h := c.elastic start m
  have stop := c.stop start
  refine ⟨_, _, _, h, stop, ?_⟩
  intro u t hu ht
  have when : t ∈ Icc A (t2.gate k) :=
    ⟨start.le ht (hu.mono fun _ p => p.1), ht.le stop (hu.mono fun _ p => p.2)⟩
  constructor
  · rw [(c.same t when).f, (c.same t when).cmd]
    have rep := GridOK.timed₂.setup.frame.replay.replays c.can
    have read := read_reel (shot k) Compatible.pulse.toMatches c.can rep
      start (represents_reprSeq _) GridOK.timed₂.setup.pos_β m hu ht
    refine ⟨?_, fun hx => read.velocity hx⟩
    intro y x hx
    apply (read.pose (emit_stack k hx)).congr
    filter_upwards [c.switch] with i e
    rw [e]; rfl
  · intro r hr
    obtain ⟨l, b⟩ := c.site t when
    obtain ⟨lo, hi⟩ := (level_mark k).bounds (level_mark j)
      (h.mono fun i g => g.drop.range (u i)) hr
    rw [exp_log (R_pos _)] at lo hi
    exact ⟨(hi.trans c.adjacent).trans (mul_le_mul_of_nonneg_left (gear₂.anti b) turns_pos.le),
      ((gear₂.anti l).trans c.adjacent).trans (mul_le_mul_of_nonneg_left lo turns_pos.le)⟩

end Cut

/-! ## Chaining -/

omit [Scale] [Roster] [Cabinet] [Record] [Day] [Hall] [Encore] [Act] [Cache] [Venue] [Separated p]
  [Stocked] [Compatible] [GridOK] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] p in
lemma split_Icc {u a z : RepresentativeSequence ℝ}
    (hu : Ev i, u i ∈ Icc (a i) (z i)) (b : RepresentativeSequence ℝ) :
    (Ev i, u i ∈ Icc (a i) (b i)) ∨ (Ev i, u i ∈ Icc (b i) (z i)) := by
  apply holds_or.mp
  filter_upwards [hu] with i hi
  exact (le_total _ _).imp (fun h => ⟨hi.1, h⟩) (fun h => ⟨h, hi.2⟩)

omit [Record] [Separated p] [Stocked] [Compatible] [GridOK]
  [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma Segment.seq {j k a z R M} (h : Segment j k a z R M)
    {n z' S N} (f : Segment k n z z' S N) :
    Segment j n a z' (fun i => lace (R i) (S i) (level k i)) (fun i => (M i).trans (N i)) where
  elastic := by
    filter_upwards [h.elastic, f.elastic] with i x y
    exact x.seq y
  stop := f.stop
  picture hu ht := by
    rcases split_Icc hu z with l | r
    · apply (h.picture l ht).congr
      filter_upwards [f.elastic, l] with i g m
      refine ⟨?_, g.event.velocity_left _ m.2, g.drop.lace_left _ m.2⟩
      rw [g.event.left _ m.2]
    · apply (f.picture r ht).congr
      filter_upwards [h.elastic, r] with i g m
      refine ⟨?_, g.event.velocity_right _ m.1, g.drop.lace_right _ m.1⟩
      rw [g.event.right _ m.1]
      funext x
      exact congrArg _ (g.endpoint x)

lemma segments [Play.Laws] [VJet.ColFunctions]
    {j} (hj : j ≤ t2.m) :
    ∃ z R M, Segment 0 j (reprSeq t2.launch) z R M := by
  induction j with
  | zero => exact short.segment (represents_reprSeq _)
  | succ j ih =>
    have lt : j < t2.m := hj
    obtain ⟨_, _, _, x⟩ := ih lt.le
    obtain ⟨_, _, _, y⟩ := (join lt).segment x.stop
    exact ⟨_, _, _, x.seq y⟩

omit [Record] [Separated p] [Stocked] [Compatible] [Routes] [Cache.Pins] [Venue.Ap] [Venue.Receipt] in
lemma launch_lt : Ev i, 0.27 < (bone i).s := by
  apply (Represents.ofScientific ..).lt (represents_reprSeq _)
  exact lt_trans (by norm_num) GridOK.launch₂

def fill (z : RepresentativeSequence ℝ) (R : RepresentativeSequence (ℝ → ℝ))
    (M : RepresentativeSequence Motion) (i : ℕ) : Needle :=
  { bone i with f := z i, R := R i, M := M i }

omit [Routes] [Venue.Ap] [Venue.Receipt] in
lemma Segment.ok {z R M} (h : Segment 0 nodeF (reprSeq t2.launch) z R M) :
    Ev i, (fill z R M i).OK := by
  have t := GridOK.timed₂
  have hj : nodeF < t2.m := GridOK.f.lt
  have elapsed : Mark (fun i => z i - (bone i).s) (-p.S 214) :=
    ⟨_, h.stop.sub (represents_reprSeq _), sub_pos.mpr (t.laws.launch_lt hj.le),
      (t.laws.norm_launch hj.le).trans t.speed⟩
  have endLt : Ev i, z i < 0.30 := by
    apply h.stop.lt (Represents.ofScientific ..)
    calc
      _ < t2.gate t2.m := t.laws.gate_lt hj le_rfl
      _ = neck := GridOK.finish₂
      _ < 0.295 := GridOK.neck_lt
      _ < _ := by norm_num
  filter_upwards [geo, h.elastic, launch_lt, endLt, Mark.geom.inv.le elapsed (by separate)]
    with i g e s f d
  -- Same fields for the filled-in needle.
  exact ⟨{ g with }, ⟨{ e with }, s.le, d, f.le⟩⟩

end VorticityPreparation.LaunchDepth.Cinema

/-! ## Construct the needle -/

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField

open LayerGeneration Cadence LocalizedVorticity.Lens

open BufferedCylinder
open scoped FastCol

open Cinema

public theorem screen [Asymptotic.Wind.Play.API] [HarmCol] :
    WStep (Stocked Compatible GridOK Routes Cache.Pins Venue.Ap Venue.Receipt)
      (LaunchDepth.Screening LaunchDepth.Screening.Admitted : Screening.Dubbing) := by
  filter_upwards [eventually_isSeparated] with p sp
  intros
  obtain ⟨z, R, M, h⟩ := segments GridOK.f.lt.le
  let screen : LaunchDepth.Screening := ⟨fill z R M⟩
  refine ⟨screen,
    ⟨fun _ => rfl, fun _ => rfl, h.ok⟩,
    {
      s := represents_reprSeq _
      f := h.stop
      velocity := fun hu ht hx => (h.picture hu ht).velocity hx
      ward := fun _ => rfl
      d0 := represents_reprSeq _
      R0 := represents_reprSeq _
      stack := fun hu ht hx => (h.picture hu ht).pose hx
      clock := ?_
    }⟩
  intro u t r hu ht hr
  rw [mul_comm _ Act.loom.turns, mul_comm ‖r‖]
  exact (h.picture hu ht).price hr

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
