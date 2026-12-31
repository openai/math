module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamUpper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.RankEncore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.ActionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.SeamLoomRepeat
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Encore

Repeat a calibrated station; rekey an existing one.
Cf. Xm, Xo. Establishes `EncoreAPI`.

* For allocator rank at arbitrary twist, split the prescribed
  allocator outputs by a finite Fourier transform on slabs. The
  resulting twists use the shorter period, where we have rank.
* For joint rank (untwisted), solve triangularly for
  allocator, detunings, outer rows (including optional pin). For these
  last two steps we repeat short solutions. We use Hb transition
  theory and variation of pin action for the device change.
* We reuse the rank proof to retune damping or change the key.
  These are also cases where the linearized plays transport
  (`Take.Reprise`) and program devices are calibrated together.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.EncoreProof

set_option autoImplicit false

noncomputable section

section

open Finset EAlg Ha
open scoped FastInstances Weyl.Fast

/-! ### Finite Fourier decomposition for long-period twisted schedules -/

section

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {A : Module.End ℂ E}
  {x : E} {n : ℕ} {z y : ℂ}

lemma dft_component (hx : (A ^ n) x = z • x)
    (hy : y ^ n = z) (hy₀ : y ≠ 0) :
    A (∑ i ∈ range n, y⁻¹ ^ i • (A ^ i) x) =
      y • ∑ i ∈ range n, y⁻¹ ^ i • (A ^ i) x := by
  let f (i : ℕ) := y⁻¹ ^ i • (A ^ i) x
  have hf (i : ℕ) : A (f i) = y • f (i + 1) := by
    dsimp [f]
    rw [map_smul, pow_succ', pow_succ', smul_smul, mul_inv_cancel_left₀ hy₀,
      Module.End.mul_apply]
  change A (∑ i ∈ range n, f i) = y • ∑ i ∈ range n, f i
  rw [map_sum]
  simp_rw [hf, ← smul_sum]
  congr 1
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_range_sub]
  simp only [f, hx, smul_smul, inv_pow, ← hy, inv_mul_cancel₀ (pow_ne_zero _ hy₀), pow_zero,
    one_smul, Module.End.one_apply, inv_one, sub_self]

lemma dft_induction (hn : 0 < n) (hz : ‖z‖ = 1) (hx : (A ^ n) x = z • x)
    (S : Submodule ℂ E) (hm : ∀ i, (A ^ i) x ∈ S)
    (P : E → Prop) (add : ∀ u v, P u → P v → P (u + v))
    (base : ∀ y : ℂ, y ^ n = z → ‖y‖ = 1 → ∀ u ∈ S, A u = y • u → P u) :
    P x := by
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ n = z := by
    refine ⟨Complex.exp (Complex.log z / n), ?_⟩
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn₀, Complex.exp_log hz₀]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  let y (j : ℕ) := w * (ζ ^ j)⁻¹
  have split : (∑ j ∈ range n, (n : ℂ)⁻¹ • ∑ i ∈ range n, (y j)⁻¹ ^ i • (A ^ i) x) = x := by
    rw [← smul_sum, sum_comm]
    simp_rw [← sum_smul]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp only [pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
        smul_smul, inv_mul_cancel₀ hn₀, one_smul, Module.End.one_apply]
    · intro i hi hi₀
      have hiζ := hζ.pow_ne_one_of_pos_of_lt hi₀ (mem_range.mp hi)
      have hj (j : ℕ) : (y j)⁻¹ ^ i = w⁻¹ ^ i * (ζ ^ i) ^ j := by
        dsimp [y]
        rw [mul_inv, inv_inv, mul_pow, pow_right_comm ζ]
      simp_rw [hj]
      rw [← mul_sum, geom_sum_eq hiζ, pow_right_comm ζ, hζ.pow_eq_one,
        one_pow, sub_self, zero_div, mul_zero, zero_smul]
  rw [← split]
  apply sum_induction_nonempty _ P add ⟨0, mem_range.mpr hn⟩
  intro j _
  have hy : y j ^ n = z := by
    dsimp [y]
    rw [mul_pow, inv_pow, pow_right_comm ζ, hζ.pow_eq_one,
      one_pow, inv_one, mul_one, hw]
  have hy₁ : ‖y j‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp <| by
    rw [← norm_pow, hy, hz, one_pow]
  have hy₀ : y j ≠ 0 := norm_ne_zero_iff.mp (hy₁.symm ▸ one_ne_zero)
  apply base (y j) hy hy₁
  · exact S.smul_mem _ (S.sum_mem fun i _ => S.smul_mem _ (hm i))
  · rw [map_smul, dft_component hx hy hy₀, smul_comm]

end

section

local notation "CX" => Cx (Slots ℝ)
variable {d : Setup} {P : ℝ} {z : ℂ} {n : ℕ} {x : CX}

lemma repeat_validTwist (hx : d.ValidTwist P z x) (hp : d.Periodic P) (hz : z ≠ 0) (n : ℕ) :
    d.ValidTwist (n * P) (z ^ n) x where
  zero := hx.zero
  shift w i := by
    rw [hp.reps_mul, Nat.cast_mul, mul_comm (n : ℤ), hx.shifts hz, zpow_natCast]

/-- Shift by k slabs (on allocator schedules). -/
def shift (k : ℤ) : Module.End ℂ CX :=
  Cx.map (LinearMap.pi fun j => LinearMap.proj (j + k))

lemma shift_apply (k : ℤ) (x : CX) (w j) : shift k x w j = x w (j + k) := rfl

lemma pow_shift_apply (k : ℤ) (x : CX) (n : ℕ) (w j) :
    (shift k ^ n) x w j = x w (j + n * k) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, shift_apply, ih, add_assoc, Nat.cast_succ,
      add_mul, one_mul, add_comm k]

lemma induction_repeated (hn : 0 < n) (hp : d.Periodic P) (hz : ‖z‖ = 1)
    (hx : d.ValidTwist (n * P) z x)
    (Q : CX → Prop) (add : ∀ a b, Q a → Q b → Q (a + b))
    (base : ∀ y : ℂ, y ^ n = z → ‖y‖ = 1 → ∀ a, d.ValidTwist P y a → Q a) :
    Q x := by
  let S : Submodule ℂ CX := {
    carrier := {a | ∀ w j i, d.na ≤ i → a w j i = 0}
    zero_mem' := fun _ _ _ _ => rfl
    add_mem' := fun hf hg w j i h => add_eq_zero_iff_eq_neg.mpr
      ((hf w j i h).trans (neg_eq_zero.mpr (hg w j i h)).symm)
    smul_mem' := fun c _ ha w => ha (w * c)
  }
  apply dft_induction (A := shift (d.reps P)) hn hz _ S _ Q add
  · intro y hy hy' a ha he
    exact base y hy hy' a ⟨fun w j => congrArg (fun f : CX => f w j) he, ha⟩
  · refine Cx.ext fun w => funext fun j => ?_
    rw [pow_shift_apply, ← Nat.cast_mul, ← hp.reps_mul, hx.shift]
    rfl
  · intro n w j i hi
    rw [pow_shift_apply]
    exact hx.zero _ _ _ hi

end

/-! ## Sweeping an entire twisted schedule -/

local notation "CX" => Cx (Slots ℝ)

def listen (x : CX) (i : ℤ × ℕ) : ℂ :=
  ⟨x.re i.1 i.2, x.im i.1 i.2⟩

lemma listen_re (x : CX) (w : ℂ) (i : ℤ × ℕ) :
    (w * listen x i).re = x w i.1 i.2 := by
  rw [Cx.formula, Complex.mul_re]
  rfl

section

variable [Tracks] {θ : Turf} {s : Run θ} {c : Cmd} {z : ℂ}

/-- Play the full target allocator-output schedule. -/
def Echo (s : Run θ) (z : ℂ) (x : CX) : Prop :=
  ∃ p g dv ξ, s.Sustained z p g dv ξ ∧ s.allocCx (dv, ξ) = x

lemma Echo.add {x y} (hx : Echo s z x) (hy : Echo s z y) (hs : s.Poised c) (hz : ‖z‖ = 1) :
    Echo s z (x + y) := by
  obtain ⟨_, _, dv, ξ, h, rfl⟩ := hx
  obtain ⟨_, _, dv', ξ', h', rfl⟩ := hy
  exact ⟨_, _, _, _, h.add h' hs hz, map_add _ (dv, ξ) (dv', ξ')⟩

lemma sweeps_iff (hs : s.Poised c) (hz : z ≠ 0) :
    s.Sweeps z ↔ ∀ x, s.east.ValidTwist s.P z⁻¹ x → Echo s z x := by
  have hp := hs.east.reps_pos
  constructor
  · intro h x hx
    obtain ⟨_, _, _, _, ha, ho⟩ := h (listen x)
    refine ⟨_, _, _, _, ha, (ha.alloc hs).eq_of_cells hx hp (inv_ne_zero hz) ?_⟩
    intro w j i hi
    rw [← ha.output hs]
    exact (ho w (j,i) hi).trans (listen_re ..)
  · intro h b
    let x : CX := Cx.pair (fun j i => (b (j,i)).re) (fun j i => (b (j,i)).im)
    obtain ⟨_, _, _, _, ha, he⟩ := h _ (Setup.validTwist_tileTwist hp (inv_ne_zero hz) x)
    refine ⟨_, _, _, _, ha, fun w => ?_⟩
    rintro ⟨j, i⟩ hi
    rw [ha.output hs, he, Setup.tileTwist_cell hi, Complex.mul_re]
    dsimp only [x]
    rw [Cx.pair_apply]
    rfl

end

section

variable [Tracks] {θ : Turf}

/-- Common process in repetition, rekeying, and retuning:
the very same fields give longer plays. This is independent of
the meter comparison between the two commands. -/
structure Repeat (s t : Console θ) (n : ℕ) : Prop where
  short : s.Playable s.cmd
  pre : s.Poised s.cmd
  post : t.Poised t.cmd
  rep : s.Reprise t.toTake n
  west : t.u = s.u
  east : t.v = s.v
  setup : t.east = s.east
  nextE : t.nextE = s.nextE

variable {s t : Console θ} {n : ℕ}

namespace Repeat

variable (hr : Repeat s t n)
include hr

lemma echo {y : ℂ} (hy : ‖y‖ = 1) {x} (hx : Echo s.toRun y x) :
    Echo t.toRun (y ^ n) x := by
  obtain ⟨_, _, dv, ξ, hs, rfl⟩ := hx
  obtain ⟨p, g, hp, hg, hu⟩ := hr.rep.wind hy hs.wind hs.tape
  refine ⟨p, g, dv, ξ, ?_, by unfold Run.allocCx; rw [hr.setup]⟩
  refine (hr.post.sustained_iff (by rw [norm_pow, hy, one_pow])).mpr ⟨hp, ?_, hg, ?_⟩
  · rw [hr.setup, hr.rep.period, ← inv_pow]
    exact repeat_validTwist hs.valid hr.pre.east (inv_ne_zero
      (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero))) n
  · rw [hs.nextZ hr.pre hy]
    apply Cx.ext
    intro w
    rw [Run.nextZ_apply, Run.nextZ_apply, hr.nextE]
    change _ = s.nextE ((g w).body.u, _)
    rw [hu]

lemma sweeps (z : ℂ) (hz : ‖z‖ = 1) : t.Sweeps z := by
  apply (sweeps_iff hr.post (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))).mpr
  rw [hr.setup, hr.rep.period]
  intro x hx
  apply induction_repeated hr.rep.pos hr.pre.east (by simp [hz]) hx (Echo t.toRun z)
    (fun _ _ h h' => h.add h' hr.post hz)
  intro y he hy a ha
  have hyi : ‖y⁻¹‖ = 1 := by simp [hy]
  have hh := (sweeps_iff hr.pre (norm_ne_zero_iff.mp (by rw [hyi]; exact one_ne_zero))).mp
    (hr.short.span _ hyi) a (by rwa [inv_inv])
  simpa only [inv_pow, he, inv_inv] using hr.echo hyi hh

lemma hit [StateAPI] {e g dv} (h : s.Hit s.cmd e g dv)
    {k : Hb.Knob → ℝ} (hk : ∀ i, i ∉ t.cmd.job.knobs → k i = 0) :
    ∃ p g', t.Hit t.cmd (p, e.2.1, k) g' dv ∧ g'.u = g.u := by
  obtain ⟨_, _, hp, hg, he⟩ := hr.rep.loop h.loop h.tape
  have hu := congrArg Body.u he
  refine ⟨_, _, hr.post.hit_iff.mpr ⟨hp, ?_, hk, hg, ?_⟩, hu⟩
  · rw [hr.setup, hr.rep.period]
    exact h.valid.repeat hr.pre.east n
  · rw [h.nextE hr.pre, hr.nextE]
    exact congrArg (fun u => s.nextE (u, e.2.1)) hu.symm

end Repeat

/-! ## Triangular argument

First we realize arbitrary allocator targets by the untwisted case of
`sweeps`. The remaining outputs are realized with zero allocator, by
playing short solutions: the bridge detunings first, and lastly (under
zero detuning) the rows and pin. At this stage we abstract the two
geometric transfers, as `pullD` and `pullFace`.
-/

local notation "G" => Ground (Ten ℝ)

def Face (s : Console θ) (du dv : G) (k : Hb.Knob → ℝ) (b : Meter → ℝ) : Prop :=
  (s.cmd.job.pinned = true → s.doutputs du dv 0 k .pin = b .pin) ∧
    ∀ i ∈ s.cmd.job.rows, s.doutputs du dv 0 k (.row i) = b (.row i)

structure Transfer (s t : Console θ) : Prop where
  pullD (a : t.cmd.rack.nodes → ℝ) :
    ∃ b, (a = 0 → b = 0) ∧ ∀ {e g dv}, s.Hit s.cmd e g dv →
      s.dtune s.cmd.rack g.u = b → t.dtune t.cmd.rack g.u = a
  pullFace (b : Meter → ℝ) :
    ∃ c, ∀ {e g dv}, s.Hit s.cmd e g dv → s.dtune s.cmd.rack g.u = 0 →
      Face s g.u dv e.2.2 c →
        ∃ k, (∀ i, i ∉ t.cmd.job.knobs → k i = 0) ∧ Face t g.u dv k b

namespace Repeat

variable (hr : Repeat s t n)
include hr

lemma short_hit (a : s.cmd.rack.nodes → ℝ) (b : Meter → ℝ) :
    ∃ e g dv, s.Hit s.cmd e g dv ∧ s.dtune s.cmd.rack g.u = a ∧
      (t.east.expand e.2.1).output dv = 0 ∧ Face s g.u dv e.2.2 b := by
  obtain ⟨_, _, _, hs, he, hf⟩ := hr.short.joint a (fun
    | .alloc _ => 0
    | .row r => b (.row r)
    | .pin => b .pin)
  refine ⟨_, _, _, hs, he, ?_, fun hp => hf .pin ((pin_mem_board ..).mpr hp),
    fun i hi => hf (.row i) ((row_mem_board ..).mpr hi)⟩
  rw [hr.setup]
  apply (hs.valid_output hr.pre).eq_of_cell Setup.valid_zero hr.pre.east
  intro n i hi
  exact hf (.alloc (n, i)) ((alloc_mem_board ..).mpr hi)

variable [StateAPI] (ht : Transfer s t)
include ht

lemma detuned (a : t.cmd.rack.nodes → ℝ) (b : Meter → ℝ) :
    ∃ e g dv, t.Hit t.cmd e g dv ∧ t.dtune t.cmd.rack g.u = a ∧
      ∀ i, Meter.alloc i ∈ t.toRun.board t.cmd →
        t.toRun.doutputs t.cmd g.u dv e.2.1 e.2.2 (.alloc i) = b (.alloc i) := by
  -- allocator
  obtain ⟨p, g, dv, ξ, hs, ho⟩ := hr.sweeps _ norm_one fun i => b (.alloc i)
  have h₁ := hs.hit hr.post 1
  -- residual detunings
  obtain ⟨a', _, hd⟩ := ht.pullD (a - t.dtune t.cmd.rack (g 1).u)
  obtain ⟨_, _, _, h, he, hv, -⟩ := hr.short_hit a' 0
  have hd := hd h he
  obtain ⟨_, _, h₂, hu⟩ := hr.hit h (k := 0) (fun _ _ => rfl)
  refine ⟨_, _, _, h₁.add h₂ hr.post, ?_, fun i hi => ?_⟩
  · rw [h₁.dtune_add h₂ hr.post, hu, hd, add_sub_cancel]
  · rw [h₁.doutputs_add h₂ hr.post hi]
    change (t.east.expand (ξ 1)).output (dv 1) i.1 i.2 + (t.east.expand _).output _ i.1 i.2 = _
    rw [ho 1 i ((alloc_mem_board ..).mp hi), hv, one_mul, Complex.ofReal_re,
      Pi.zero_apply, Pi.zero_apply, add_zero]

lemma joint : t.Joint t.cmd := by
  intro a b
  obtain ⟨e, g, dv, h₁, he, ha⟩ := hr.detuned ht a b
  -- rows and pin
  obtain ⟨b', hF⟩ := ht.pullFace (b - t.toRun.doutputs t.cmd g.u dv e.2.1 e.2.2)
  obtain ⟨e', _, dv', h, hz, hv, hs⟩ := hr.short_hit 0 b'
  obtain ⟨a', ha', hd⟩ := ht.pullD 0
  have hd := hd h ((ha' rfl).symm ▸ hz)
  obtain ⟨k, hk, hp, hf⟩ := hF h hz hs
  obtain ⟨_, _, h₂, hu⟩ := hr.hit h hk
  refine ⟨_, _, _, h₁.add h₂ hr.post, ?_, fun i hi => ?_⟩
  · erw [h₁.dtune_add h₂ hr.post, he, hu, hd, add_zero]
  · rw [h₁.doutputs_add h₂ hr.post hi, hu]
    apply add_eq_of_eq_sub'
    cases i with
    | pin => exact hp ((pin_mem_board ..).mp hi)
    | row i => exact hf i ((row_mem_board ..).mp hi)
    | alloc i =>
      rw [ha i hi, sub_self]
      change (t.east.expand e'.2.1).output dv' i.1 i.2 = 0
      rw [hv]; rfl

lemma playable [RepriseAPI] (hs : s.Ready) (ht' : t.Ready) : t.Playable t.cmd :=
  ⟨hr.rep.circle hs ht' hr.short.circle, hr.joint ht, hr.sweeps⟩

end Repeat

end

/-! ## Geometry at the meters -/

open Cal
open scoped Matrix

local notation "G" => Ground (Ten ℝ)
variable {env : Env} {s t : Console env.θ} {n : ℕ}

lemma dtune {θ : Turf} (s : Console θ) (du : G) (j : s.cmd.job.c.nodes) :
    s.dtune s.cmd.rack du j = s.cmd.kit.dDetune s.cmd.job s.I (s.dI du) j := rfl

variable [Tracks]

/-- Meter specifications used in the transfer. -/
structure Instruments (env : Env) (s : Console env.θ) : Prop where
  poised : s.Poised s.cmd
  keyed : Keyed env s.site s.cmd
  stereo : Stereo env s
  zero : Stereo.Zero env s
  cover : KeyCover env s.toShow
  period : Function.Periodic s.v s.P

lemma installed [SiteCore] [SiteData] [Cusp.Engine] [KeyAPI] [ActAPI] {laser : Bool}
    (hd : Decking env laser s.toShow) (hk : Keyed env s.site s.cmd) :
    Instruments env s := by
  have hp := hd.poised hk
  obtain ⟨_, _, ha⟩ := hp.arms
  obtain ⟨hs, hz⟩ := KeyAPI.stereo (s := s) hd.duet.story hd.cues.marks hk
    (MR.periodic_met (hp.period ▸ ha.period))
  exact ⟨hp, hk, hs, hz, hd.duet.story.cover, hd.duet.union.period⟩

namespace Instruments

variable (hs : Instruments env s)
include hs

lemma works : s.cmd.kit.Works s.cmd.job 1 :=
  let ⟨_, _, ha⟩ := hs.poised.arms
  ha.works.of_le (by decide)

lemma metric : Hb.MetricOn (1 + s.cmd.job.loss) (interior keyhole) s.I := by
  obtain ⟨_, _, ha⟩ := hs.poised.arms
  have hle : 1 + s.cmd.job.loss ≤ MR.depth s.cmd :=
    Nat.add_le_add (by decide : 1 ≤ 6) le_rfl
  intro x hx
  exact ⟨(hs.cover.metricI x (interior_subset hx)).1,
    ((ha.u.of_le hle).met_form ha.period).cd x trivial⟩

lemma row (du dv : G) (k j) :
    s.doutputs du dv 0 k (.row j) =
      s.cmd.kit.dEval s.cmd.job s.I s.cmd.knobs (s.dI du) k j := by
  change s.cmd.drow s.I (s.dI du) k j = _
  rw [Cmd.drow, hs.keyed.slip, hs.keyed.tilt]; rfl

variable {entry : Entry} {g : Song env.θ} {dv : G}
variable (h : s.Hit s.cmd entry g dv)
include h

lemma variation : Hb.Variation s.cmd.job keyhole (s.dI g.u) := by
  obtain ⟨_, _, ha⟩ := hs.poised.arms
  have hle : 1 + s.cmd.job.loss ≤ MR.depth s.cmd :=
    Nat.add_le_add (by decide : 1 ≤ 6) le_rfl
  have hv := (ha.u.of_le hle).dmet_form ((h.clean_u hs.poised).of_le hle) ha.period
    (by rw [hs.poised.period]; exact h.periodic_u)
  exact ⟨fun x _ => hv.cd x trivial,
    fun x _ => (hv.symm x trivial).self_of_nhds, hv.periodic⟩

lemma step : Pin.Step s.E (s.dE dv) (Pin.cage env.K) := by
  obtain ⟨_, _, ha⟩ := hs.poised.arms
  have hle : 3 ≤ MR.depth s.cmd := (by decide : 3 ≤ 100).trans (MR.depth_ge _)
  have he := ha.v.of_le hle
  have hv := he.dmet_form ((h.clean_v hs.poised).of_le hle) hs.period h.periodic
  exact ⟨fun x hx => (hs.cover.metricE x (interior_subset hx)).1.sliced,
    fun x _ => (hv.symm x trivial).self_of_nhds,
    fun x _ => (he.met_form hs.period).cd x trivial,
    fun x _ => hv.cd x trivial⟩

omit h

lemma submersive (hj : s.Joint s.cmd) :
    s.cmd.kit.Submersive s.cmd.job keyhole s.I := by
  intro a
  obtain ⟨_, _, _, hs', he, -⟩ := hj (fun i => a i) 0
  exact ⟨_, hs.variation hs', fun i hi => congrFun he ⟨i, hi⟩⟩

end Instruments

/-! ## Comparison -/

/-- Both stations have keys installed, and the second is a repetition
of the first (including the case of equal periods). -/
structure Match (env : Env) (s t : Console env.θ) (n : ℕ) : Prop extends Repeat s t n where
  start : Instruments env s
  finish : Instruments env t
  program : t.site.program = s.site.program

namespace Match

variable (m : Match env s t n)
include m

lemma I : t.I = s.I := congrArg Ha.met m.west

lemma E : t.E = s.E := congrArg Ha.met m.east

lemma dI : t.dI = s.dI := congrArg Ha.dmet m.west

lemma dE : t.dE = s.dE := congrArg Ha.dmet m.east

lemma job : t.cmd.job = s.cmd.job.repeatP n := by
  rw [m.start.stereo.job, m.finish.stereo.job, m.rep.period]; rfl

lemma nodes : t.cmd.job.c.nodes = s.cmd.job.c.nodes := by rw [m.job]; rfl

lemma rows : t.cmd.job.rows = s.cmd.job.rows := by rw [m.job]; rfl

lemma knobs : t.cmd.job.knobs = s.cmd.job.knobs := by rw [m.job]; rfl

lemma state (hp : env.pinned = true) :
    t.cmd.device.state t.E t.P = s.cmd.device.state s.E s.P :=
  (m.start.zero.tangent hp).uniq _ (by rw [← m.E]; exact (m.finish.zero.tangent hp).toTrapped)

section Program

variable [Hb.TransitionAPI]

lemma transition :
    s.cmd.kit.Transition s.cmd.job keyhole s.I s.cmd.knobs
      t.cmd.kit t.cmd.job t.cmd.knobs (n ^ 2 : ℝ) := by
  have hw := m.finish.works
  have ht := m.finish.zero.mounted
  rw [m.job] at hw ht ⊢
  rw [m.I, m.program] at ht
  exact Hb.TransitionAPI.repeatP m.rep.pos m.start.works hw m.start.zero.mounted ht m.start.metric

lemma detunings (a : t.cmd.job.c.nodes → ℝ) :
    ∃ b, (a = 0 → b = 0) ∧ ∀ {entry g dv}, s.Hit s.cmd entry g dv →
      s.dtune s.cmd.rack g.u = b → t.dtune t.cmd.rack g.u = a := by
  let b (i : s.cmd.job.c.nodes) := a ⟨i.val, by rw [m.nodes]; exact i.property⟩ / (n : ℝ)^2
  refine ⟨b, ?_, fun {entry g dv} hs hb => ?_⟩
  · rintro rfl
    exact funext fun i => zero_div _
  funext i
  obtain ⟨i, hi⟩ := i
  have hj : i ∈ s.cmd.job.c.nodes := by rw [← m.nodes]; exact hi
  have he := congrFun hb ⟨i, hj⟩
  erw [dtune] at he ⊢
  dsimp only at he ⊢
  rw [m.I, m.dI, m.transition.detune (m.start.variation hs) hj, he]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr m.rep.pos.ne'))

lemma evaluations {entry g dv} (hs : s.Hit s.cmd entry g dv) (hd : s.dtune s.cmd.rack g.u = 0) :
    ∃ k, (∀ i, i ∉ t.cmd.job.knobs → k i = 0) ∧ ∀ j ∈ t.cmd.job.rows,
      t.doutputs g.u dv 0 k (.row j) = s.doutputs g.u dv 0 entry.2.2 (.row j) := by
  obtain ⟨k, hk, he⟩ := m.transition.eval (m.start.submersive m.short.joint)
    (m.start.variation hs) (fun i hi => congrFun hd ⟨i, hi⟩) entry.2.2
  rw [m.knobs, m.rows]
  exact ⟨k, fun i hi => (hk i (fun h => hi h.1)).symm.trans (hs.knobs i hi),
    fun j hj => by rw [m.start.row, m.finish.row, m.I, m.dI, he _ hj]⟩

end Program

end Match

namespace Instruments

/-- Factor converting pin scale variations to action. -/
def coeff {θ : Turf} (s : Console θ) : ℝ :=
  ((s.cmd.device.state s.E s.P).2 ⬝ᵥ s.cmd.device.dir) * (2 * s.cmd.device.shape s.E s.P)

lemma coeff_ne (hs : Instruments env s) (active : env.pinned = true) : coeff s ≠ 0 :=
  mul_ne_zero (hs.stereo.armed active).sign_state.ne (mul_ne_zero two_ne_zero (hs.stereo.shape_pos active).ne')

lemma scale [Pin.DeviceAPI] (hs : Instruments env s) (du dv : G) (k)
    (active : env.pinned = true) (hv : Pin.Step s.E (s.dE dv) (Pin.cage env.K)) :
    coeff s * s.doutputs du dv 0 k .pin =
      ((s.cmd.device.state s.E s.P).2 ⬝ᵥ s.cmd.device.dir) *
      s.cmd.device.dRead s.E s.P (s.dE dv) := by
  have hp := (hs.stereo.shape_pos active).ne'
  change _ * s.cmd.device.dScale s.E s.P (s.dE dv) = _
  rw [coeff, mul_assoc, (hs.zero.centered active).dScale_eq hp hv,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp)]

end Instruments

namespace Match

open Instruments
variable [Pin.DeviceAPI] (m : Match env s t n)
include m

lemma pin (active : env.pinned = true) {entry g dv} (hs : s.Hit s.cmd entry g dv) (k) :
    coeff t * t.doutputs g.u dv 0 k .pin =
      (n * coeff s) * s.doutputs g.u dv 0 entry.2.2 .pin := by
  have hv := m.start.step hs
  have hv' : Pin.Step t.E (t.dE dv) (Pin.cage env.K) := by rwa [m.E, m.dE]
  have hc := m.finish.zero.centered active
  rw [mul_assoc, m.start.scale _ _ _ active hv, m.finish.scale _ _ _ active hv']
  rw [m.state active, m.E, m.rep.period] at hc ⊢
  rw [m.dE]
  exact (m.start.zero.centered active).dRead_repeat hc hv (MR.periodic_met m.start.period)
    (MR.periodic_dmet m.start.period hs.periodic)

lemma transfer [Hb.TransitionAPI] : Transfer s t where
  pullD := m.detunings
  pullFace b := by
    refine ⟨(fun
      | .pin => coeff t * b .pin / (n * coeff s)
      | .row i => b (.row i)
      | .alloc _ => 0), ?_⟩
    rintro entry g dv hs hd ⟨hp, hf⟩
    obtain ⟨k, hk, he⟩ := m.evaluations hs hd
    refine ⟨k, hk, ?_, fun i hi => (he i hi).trans (hf i (m.rows ▸ hi))⟩
    intro ha
    rw [m.finish.stereo.pinned] at ha
    rw [m.start.stereo.pinned] at hp
    apply mul_left_cancel₀ (m.finish.coeff_ne ha)
    rw [m.pin ha hs, hp ha]
    exact mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr m.rep.pos.ne') (m.start.coeff_ne ha))

end Match

/-! ## Putting it together -/

variable [SiteCore] [SiteData] [Cusp.Engine] [KeyAPI] [PaletteAPI] [ActAPI]
  [StateAPI] [RepriseAPI] [Hb.TransitionAPI] [Pin.DeviceAPI] {laser : Bool}

lemma extend (hl : Latch env laser s) (hd : Decking env laser t.toShow)
    (hk : Keyed env t.site t.cmd)
    (rep : s.Basic → s.Ready → t.Basic → t.Ready → s.Reprise t.toTake n)
    (west : t.u = s.u) (east : t.v = s.v)
    (setup : t.east = s.east) (nextE : t.nextE = s.nextE)
    (program : t.site.program = s.site.program) :
    t.Playable t.cmd := by
  have rs := hl.ready
  have rt := hd.ready hk
  have hr := rep hl.deck.duet.play.toBasic rs hd.duet.play.toBasic rt
  have m : Match env s t n :=
    ⟨⟨hl.playable, hl.poised, hd.poised hk, hr, west, east, setup, nextE⟩,
      installed hl.deck hl.keyed, installed hd hk, program⟩
  exact m.toRepeat.playable m.transfer rs rt

variable [Take.LoomRepeat]

lemma adjust (hl : Latch env laser s) (d : He.Damp) (hd : Decking env laser (s.toShow.retune d))
    {c : Cmd} (hk : Keyed env s.site c) :
    (s.toShow.retune d).Playable c :=
  extend (t := ⟨s.toShow.retune d, c⟩) hl hd hk
    (Take.LoomRepeat.retune hl.deck.cues.k) rfl rfl rfl rfl rfl

public theorem provides : EncoreAPI where
  rep {_ _ s n} hl hn hd {c} hk :=
    extend (t := ⟨s.toShow.rep n, c⟩) hl hd hk
      (Take.LoomRepeat.rep hn) rfl rfl rfl rfl rfl
  rekey {_ _ s} hl {_} hk := adjust hl s.damp hl.deck hk
  retune hl d hd := adjust hl d hd hl.keyed

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.EncoreProof.provides

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.EncoreProof
