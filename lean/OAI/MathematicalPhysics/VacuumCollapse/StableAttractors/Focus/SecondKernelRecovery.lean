module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondKernelEmission
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeaker -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.MacroForce -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff

-- internal

/-!
# Recover actual responses from the kernel equations ([V] I,K)

This interface isolates all the response kernels from the controller
logic. The caller is responsible for the bounded stabilizing feedback.
The work is at **one station period**; state coordinates use its seam,
and times/angles labelling devices are at their zero echo. `pay`
takes payments per unit label time and solid angle.

In the state-output form of the law, prior unstable effects are read
using a single, finite-dimensional state. Older emission profiles still
appear in absolutely stable terms, via `diffuse`. Each equation of
the law uses only finitely many periods.

`Ground.recover` is the main result here: it produces bounded offsets howsoever
long the time history. If the controller has solved this state-output law for
them, then the *real* retarded response with the *real* emissions accomplishes
the same readings, while remaining bounded.

Proof idea: work in the frame in which the current echo is pulled
back to echo zero; as we pass to the next echo, shift the frame and
all accumulated waves. See `Ledger` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open ER Kernel Veil Control
variable {c : Source.Config} {j : Job c}

public section
namespace Control

/-- The model device read before this device's operation (including
the causal effects of the continuous operation of this same device
at strictly earlier times). -/
@[expose] def output (Z : Signal j) (x : ℕ → j.root.U) (n : ℕ) (q : Port) : ℝ :=
  j.root.C q (x n) +
    pay Z n (fun p => j.root.K p q) +
    ∑ m ∈ Finset.range n,
      pay Z m (fun p => j.root.diffuse p (q.shift (((n : ℝ)-m)*j.root.L)))

/-- Equations with offsets `dx` and `offset`. -/
structure Solved (offset : Signal j) (dx : ℕ → j.root.U)
    (y Z : Signal j) (x : ℕ → j.root.U) : Prop where
  start : x 0 = 0
  step (n) : x (n+1) = j.root.orbit.act (x n + pay Z n j.root.B) + dx n
  read (n : ℕ) (i : j.Id) (l) : l ∈ Labels (j.beam i).o (2*j.w) →
    y i n l = output Z x n (.onAxis (j.beam i).a l) + offset i n l

end Control
end

-- begin internal

namespace Accounting

open Station Tail Set Filter Aug Weak
open scoped Topology Accelerate FastAdditive

variable {K : Scale} {v : j.Venue} {R : ℝ}
local notation "p" => (j.root.orbit)
local notation "d" => (j.root.deckPlay j.D)

/-! ## Inputs and state -/

/-- A pinned macro force frozen at one stage (with ordinary estimates). -/
structure Input (j : Job c) (f : TenF) : Prop where
  costs : Payable c ordinary true f
  late (x : Pt) : x 0 ≤ 0 → f x = 0
  smooth (T : ℝ) : WSmooth ordinary j.D (Iio T) 1 (order c - 1) (f ∘ j.root.orbit.phi)

theorem pays {f : ℋ TenF} (hf : MacroForce j K true f) :
    Ev (Input j f) := by
  obtain ⟨r, -, hb⟩ := hf.pin_pay.bd
  evt [hf.pin_pay.ret, hb, hf.rhythm, hf.smooth.classic] with ha hb hc hd
  let r₀ : ℝ := r
  exact ⟨⟨.all ha, r₀, .const _, .all hb⟩, hc, hd⟩

variable {f g : TenF}

theorem Input.ret (hf : Input j f) : Retarded c f := Ev.const_iff.mp hf.costs.ret

variable [c.Ready]

/-- Actual unstable state in response to a lab force. -/
abbrev state (j : Job c) (f : TenF) (n : ℤ) := j.root.orbit.seamU (j.root.orbit.ret f) n

theorem Input.early (hf : Input j f) (hs : j.root.Good) {n : ℤ} (hn : n ≤ 0) :
    state j f n = 0 :=
  hs.host.dynamics.seam_early hf.ret (fun x hx => hf.late x
    ((not_le.mp hx).le.trans (mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast hn) hs.host.stage.pos.le)))

theorem early_read {q} (hq : j.root.Query R q) (ht : q.time < j.root.L) (hf : Input j f)
    {n : ℤ} (hn : n < 0) :
    (p).retReading f (q.shift (n*j.root.L)) = 0 := by
  have he : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  have hL : 0 < j.root.L := hq.good.host.stage.pos
  apply (hq.echo n).ret_start hf.ret (T := 0) _
    (fun x hx => hf.late x (not_le.mp hx).le)
  rw [Port.shift_time]
  linear_combination j.root.L * he + ht.le

/-! ## Offsets

`impulse` is the state update from the provisional macro force in one echo.
For readings there's background noise as well: that force's retarded reading
less the signal of its state at the beginning of the echo. This offset is
exactly a `cooler` reading. We give the controller this noise cut off to
a suitable receiver neighborhood (mask) plus the original phase offset.
-/

def impulse (j : Job c) (f : TenF) (n : ℕ) : j.root.U :=
  j.root.orbit.kick (shift ((n : ℤ)*j.root.orbit.L) f)

theorem impulse_bound (hj : Ground j) {f : ℋ TenF}
    (hf : MacroForce j K true f) (n : ℋ ℕ) :
    K.Bd 0 (impulse j f n) := by
  obtain ⟨C, hC⟩ := hj.deck.good.host.dynamics.kick_bound
  obtain ⟨_, hb, hq⟩ := hf.cost
  apply Scale.Bd.of_dom
  apply Gauge.Dom.trans _ hb.dom
  apply Gauge.Dom.of_const (C := C)
  evt [hq] with hq
  rw [abs_of_nonneg hq.nonneg]
  exact hC ((hq.lower (by unfold forceReg; omega)).translate _)

def caps (i : j.Id) := Labels (j.beam i).o (2*j.w)

structure Mask (j : Job c) (R : ℝ) where
  cut : j.Id → Pt → ℝ
  test (i) : Test {x | j.root.Query R (j.port i x) ∧ (j.port i x).time < j.root.L ∧
    CAt ⊤ (j.port i) x} (cut i)
  one (i) (x) : x ∈ caps i → cut i x = 1

theorem mask (hj : Ground j) (hv : v.Central R) : Nonempty (Mask j R) := by
  have ha (i : j.Id) {x : Pt} (h : |x 0 - (j.beam i).o 0| < 32*j.w) :
      (j.port i x).time < j.root.L ∧ CAt ⊤ (j.port i) x := by
    rw [j.port_time]
    have hb := hv.beam i
    refine ⟨lt_trans ?_ (hb.gap.trans (hv.end_hi i)), ?_⟩
    · linarith only [(abs_lt.mp h).2]
    · exact ((hb.axis _ h.le).pos_reg.comp x (contDiffAt_apply ..)).prodMk
        X.contDiff_tail.contDiffAt
  have hs (i) : caps i ⊆ interior {x | j.root.Query R (j.port i x) ∧
      (j.port i x).time < j.root.L ∧ CAt ⊤ (j.port i) x} := by
    intro x hx
    have hw : 2*j.w < 32*j.w := by linarith only [hv.pos]
    have hq : j.root.Query R (j.port i x) :=
      ⟨hj.deck.good, hv.lobby, (hv.ordinary i x (labels_mono hw.le hx)).1⟩
    have ht := lt_of_le_of_lt (labels_time hx) hw
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(ha i ht).2.continuousAt.eventually hq.near,
      ((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds ht)] with x' hq' ht'
    exact ⟨hq', ha i ht'⟩
  choose χ test one using fun i => exists_test_one (labels_compact _ _) (hs i)
  exact ⟨⟨χ, test, fun i x hx => (one i x hx).self_of_nhds⟩⟩

namespace Mask
variable (M : Mask j R)

def noise (f : TenF) (i : j.Id) (n : ℤ) (x : Pt) :=
  M.cut i x * (p).reading (j.root.cooler f n) ((j.port i x).shift (n*j.root.L))

def offset (f : TenF) (b : Signal j) : Signal j :=
  M.noise f + b

theorem noise_sym (hj : Ground j) {G} {f : ℋ TenF} (hf : Payable c G true f)
    (i : j.Id) (n : ℋ ℤ) (x : ℋ Pt)
    (hw : ∀ U : ℝ, WSmooth G j.D (Iio (U + n*j.root.L)) 1 (order c - 1) (f ∘ (p).phi)) :
    G.Sym ⊤ (M.noise f i n) x 1 1 := by
  refine .of_tsupport fun hz => ?_
  have h : Ev (x ∈ tsupport (M.cut i)) := hz.mono fun hx => tsupport_mul_subset_left hx
  obtain ⟨x₀, h₀, hx⟩ := exists_cv_mem (M.test i).compact h
  obtain ⟨hq, -, hr⟩ := (M.test i).supp h₀
  have h1 := hq.cooler_high hj.deck hf n hw (hx.post hr.continuousAt)
  have hp := (CvJet.fixed hr hx).sym
  have hc := (CvJet.fixed (M.test i).smooth.contDiffAt hx).sym
  exact (hc.of_ordinary.mul (h1.comp hp.of_ordinary.drift.fits_one)).mono
    (by simpa using Gauge.Dom.refl)

theorem noise_zero (hf : Input j f) (i : j.Id) {n : ℤ} (hn : n < 0) :
    M.noise f i n = 0 := by
  funext x
  by_cases hx : M.cut i x = 0
  · rw [noise, hx, zero_mul]; rfl
  obtain ⟨hq, ht, -⟩ := (M.test i).mem hx
  rw [noise, hq.cooler hf.ret, early_read hq ht hf hn, ← state,
    hf.early hq.good hn.le, map_zero, sub_zero, mul_zero, Pi.zero_apply]

theorem noise_smooth (hj : Ground j) (hf : Input j f) (i : j.Id) (n : ℤ) (x : Pt) :
    CAt ⊤ (M.noise f i n) x :=
  (M.noise_sym hj hf.costs i n x (fun _ => hf.smooth _)).uc.cAt

theorem fine (hj : Ground j) {f : ℋ TenF} (hf : MacroForce j K true f)
    {b : ℋ (Signal j)} (hb : Fine K b) :
    Fine K (M.offset f b) := by
  constructor
  · evt [hb.late, pays hf] with hb hf
    intro i n hn
    exact (congrArg₂ (·+·) (M.noise_zero hf i hn) (hb i n hn)).trans (zero_add _)
  · evt [hb.smooth, pays hf] with hb hf
    exact fun i n x hx => (M.noise_smooth hj hf i n x).add (hb i n x hx)
  · intro i n x hx
    exact (M.noise_sym hj hf.pin_pay i n x (fun _ =>
      hf.smooth.now.mono (by evt []; exact subset_univ _))).add (hb.sym i n x hx)

omit [c.Ready] in
include M in
theorem cap_query {i : j.Id} {x} (hx : x ∈ caps i) :
    j.root.Query R (j.port i x) ∧ (j.port i x).time < j.root.L := by
  obtain ⟨hq, ht, -⟩ := (M.test i).mem (ne_zero_of_eq_one (M.one _ _ hx))
  exact ⟨hq, ht⟩

end Mask

/-! ## Acceleration change on one period -/

theorem Input.pull (hf : Input j f) (hj : Ground j) :
    COn ⊤ (pullTen (p).phi f) j.arena := by
  have hc := hj.deck.good.chart_full
  intro x hx
  obtain ⟨T, hT⟩ := exists_gt (x 0)
  have hu := (hf.smooth T).ucAt (.all hj.deck.sound) (x := x) (.all ⟨hT, hx⟩)
  have hv := hu.cAt
  apply cAt_pullTen ((hc.phi_reg x).lower le_top)
  rw [← hc.psi_phi x] at hv
  have hz := hv.comp _ (hc.psi_reg ((p).phi x))
  rwa [Function.comp_assoc, show (p).phi ∘ (p).psi = id from funext hc.phi_psi] at hz

/-- Agreement through the missing source line, slice by slice. -/
theorem fill (hj : Ground j) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ j.arena, x 0 ∈ (d).block → f ((p).phi x) = g ((p).phi x)) :
    EqOn f g ((d).lab (d).block) := by
  have hd := hj.deck.host
  have hc := hd.solves.charts
  rintro _ ⟨x, ⟨hx, ht⟩, rfl⟩
  let t := x 0
  let U := interior ((d).slice t)
  have he : EqOn (f ∘ (d).phi ∘ X.cons t) (g ∘ (d).phi ∘ X.cons t)
      (U ∩ {j.D.o}ᶜ) := by
    rintro y ⟨hy, hz⟩
    apply h
    · exact ⟨show y ∈ (d).slice t from interior_subset hy, show X.tail _ ≠ _ by simpa⟩
    · exact ht
  have hs := he.closure
    (hf.comp (hc.homeo.continuous.comp (by fun_prop)))
    (hg.comp (hc.homeo.continuous.comp (by fun_prop)))
  rw [← X.cons_tail x]
  apply hs
  apply closure_minimal (s := U) _ isClosed_closure
  · unfold U
    rw [(hd.stage.lip_slice t).closure_interior]
    exact subset_closure (show X.cons (x 0) (X.tail x) ∈ (d).D by rwa [X.cons_tail])
  · exact fun y hy => isOpen_interior.inter_closure ⟨hy, dense_compl_singleton _ y⟩

variable {Z b y : Signal j} {h : j.Id → ℤ → TenF} {u : Harp j} {n : ℕ} {φ : TenF}

/-- Fixed-world hypotheses: a pulse for each modeled echo (starting at zero).
`f` provisional force, `g` corrected force, `h` axis subtraction. -/
structure Bank (Z : Signal j) (h : j.Id → ℤ → TenF) (f g : TenF) : Prop where
  ground : Ground j
  before : Input j f
  result : Input j g
  late (i) (n : ℤ) : n < 0 → h i n = 0
  pulse (n : ℕ) : ∃ φ, KernelPulse Z h (g-f) n φ

theorem bank (hj : Ground j) (hv : v.Central R)
    (hf : Input j f) (hg : Input j g) (he : Emits v u y Z h f g) :
    Bank Z h f g := by
  refine ⟨hj, hf, hg, fun i n hn => (he.late i n hn).2, fun n => ?_⟩
  exact hj.pulse hv he (by
    rw [pullTen_sub]
    exact fun x hx => (hg.pull hj x hx).sub (hf.pull hj x hx)) n

/-- Force in the n-th frame. -/
abbrev here (j : Job c) (n : ℤ) (f : TenF) := shift (n*j.root.L) f

namespace Bank

variable (H : Bank Z h f g)
include H

theorem dyn : (p).Dynamics := H.ground.deck.good.host.dynamics

theorem pulse_agrees (w : KernelPulse Z h (g-f) n φ) :
    EqOn (j.root.labForce φ) (here j n (g-f)) ((d).lab (d).block) := by
  have hs := H.ground.deck.good
  have hc := hs.chart_full
  obtain ⟨_, hb⟩ := ((H.result.ret.sub H.before.ret).shift ((n : ℤ)*j.root.L)).bounded
  apply fill H.ground (hs.lab_test w.test).smooth.continuous hb.continuous
  intro x hx ht
  rw [← hs.lab_pull (shift _ _)]
  apply pull_eval
  rw [hc.psi_phi, w.change x hx ht]
  exact congrFun (shift_pullTen (hc.phi_shift (n : ℤ)) _) x

end Bank

omit [c.Ready] in
theorem pulse_slot (w : KernelPulse Z h (g-f) n φ) :
    During (Ioo 0 j.root.L) (j.root.labForce φ) :=
  lab_during fun x hx => not_not.mp fun e => hx (w.slot x e)

/-! ## Ledger: summing the pulses

At the beginning of echo n, work in its frame.

The previous waves (strictly before n) are represented by a transient
force P stopped at zero; through zero we have f + P = g **on the deck**
(with f,g in the current frame). On any current or future echo, we track its stable
readings. The unstable part requires no explicit tracking here: its
contribution is exactly via the state.

To step through the echo in this frame we just add one pulse. To step
to the next frame we apply one shift.
-/

def afterglow (Z : Signal j) (q : Port) (n : ℕ) (k : ℤ) :=
  ∑ i ∈ Finset.range n, pay Z i (fun z =>
    j.root.diffuse z (q.shift ((((n : ℝ)+k)-i)*j.root.L)))

omit [c.Ready] in
theorem afterglow_succ (Z : Signal j) (q : Port) (n : ℕ) (k : ℤ) :
    afterglow Z q (n+1) k = afterglow Z q n (k+1) +
      pay Z n (fun z => j.root.diffuse z (q.shift (((k+1 : ℤ) : ℝ)*j.root.L))) := by
  simp only [afterglow, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Int.cast_add,
    Int.cast_one, add_assoc, add_comm 1 (k : ℝ), add_sub_cancel_left]

structure Ledger (Z : Signal j) (f g : TenF) (n : ℕ) (P : TenF) : Prop where
  transient : Transient c P
  stop : During (Iic 0) P
  agrees : EqOn (here j n f + P) (here j n g) ((d).lab (Iic 0))
  after (i) (x) : x ∈ caps i → ∀ k : ℤ, 0 ≤ k →
    j.root.shade k (j.port i x) P = afterglow Z (j.port i x) n k

omit [c.Ready] in
theorem next : here j ((n+1 : ℕ) : ℤ) f = here j 1 (here j n f) := by
  funext x
  simp only [here, shift, add_assoc, ← X.cons_add, add_zero]
  rw [Nat.cast_add, Nat.cast_one, Int.cast_add, add_mul, add_comm (_*_)]

omit [c.Ready] in
theorem output_next (hd : (p).Dynamics) {J} (ht : Transient c J) :
    (p).retU (here j 1 J) = ((p).act ^ (1 : ℤ)) ((p).retU J) :=
  hd.retU_echo ht 1

theorem shade_next {q} (hq : j.root.Query R q) {J} (ht : Transient c J) (k : ℤ) :
    j.root.shade k q (here j 1 J) = j.root.shade (k+1) q J := by
  have hx := hq.echo k
  have hr : (p).retReading (here j 1 J) _ = _ := hx.ret_echo ht.toRetarded 1
  simp only [shade, hr, output_next hq.dyn ht, ← hx.C_echo,
    ← Port.shift_add, Int.cast_add, add_mul]

theorem shade_add {q} (hq : j.root.Query R q) {P J}
    (hr : Transient c P) (ht : Transient c J) (k : ℤ) :
    j.root.shade k q (P+J) = j.root.shade k q P + j.root.shade k q J := by
  simp only [shade, (hq.echo k).ret_add hr.toRetarded ht.toRetarded,
    hq.dyn.retU_add hr ht, map_add]
  abel

namespace Bank

variable {P : TenF} (H : Bank Z h f g)
include H

theorem through (hp : Ledger Z f g n P) (w : KernelPulse Z h (g-f) n φ) :
    EqOn (here j n f + (P + j.root.labForce φ)) (here j n g) ((d).lab (Iic j.root.L)) := by
  intro x hx
  obtain ⟨hx, ht⟩ := (Play.Charts.lab _).mp hx
  by_cases hb : x 0 ≤ 0
  · rw [← add_assoc, Pi.add_apply, hp.agrees ((Play.Charts.lab _).mpr ⟨hx, hb⟩),
      pulse_slot w x (fun h => h.1.not_ge hb), add_zero]
  · rw [Pi.add_apply, Pi.add_apply, hp.stop x hb, zero_add,
      H.pulse_agrees w ((Play.Charts.lab _).mpr ⟨hx, (not_le.mp hb).le, ht⟩)]
    simp only [here, shift, Pi.sub_apply, add_sub_cancel]

theorem advance (M : Mask j R) (hp : Ledger Z f g n P) (w : KernelPulse Z h (g-f) n φ) :
    Ledger Z f g (n+1) (here j 1 (P + j.root.labForce φ)) := by
  have hd := H.ground.deck.host
  have ht := H.ground.deck.good.lab_transient w.test
  have hb := hp.transient.add ht
  refine ⟨hb.shift _, ?_, ?_, ?_⟩
  · have hs : During (Iic j.root.L) (P + j.root.labForce φ) :=
      (hp.stop.mono (Iic_subset_Iic.mpr hd.stage.pos.le)).add
        ((pulse_slot w).mono fun _ hu => hu.2.le)
    refine (hs.shift _).mono ?_
    simp
  · rw [next, next]
    intro x hx
    obtain ⟨hx, hx'⟩ := (Play.Charts.lab _).mp hx
    have hy := (hd.solves.charts.domain_shift hd.stage 1).mpr hx
    refine H.through hp w ((Play.Charts.lab _).mpr ⟨hy, ?_⟩)
    change x 0 + ((1 : ℤ) : ℝ)*j.root.L ≤ j.root.L
    simpa
  intro i x hx k hk
  have hq := (M.cap_query hx).1
  rw [shade_next hq hb, shade_add hq hp.transient ht, hp.after i x hx _ (by omega)]
  have e : (p).retU (j.root.labForce φ) = pay Z n j.root.B := w.output
  simp only [afterglow_succ, shade, e, add_right_inj]
  exact (w.readings i x hx).2.2 (k+1) (by omega)

theorem init (M : Mask j R) : Ledger Z f g 0 0 := by
  refine ⟨.zero, .zero, ?_, ?_⟩
  · rw [add_zero]
    intro x hx
    obtain ⟨-, ht⟩ := (Play.Charts.lab _).mp hx
    simp [here, shift, H.before.late _ ht, H.result.late _ ht]
  · intro i x hx k _
    have h0 : (p).retU 0 = 0 := by simpa using H.dyn.retU_smul .zero 0
    simp [shade, ((M.cap_query hx).1.echo k).ret_zero, h0, afterglow]

theorem ledger (M : Mask j R) (n : ℕ) : ∃ P, Ledger Z f g n P := by
  induction n with
  | zero => exact ⟨_, H.init M⟩
  | succ n ih =>
    obtain ⟨_, hp⟩ := ih
    obtain ⟨_, w⟩ := H.pulse n
    exact ⟨_, H.advance M hp w⟩

/-! ## State formula

At this seam, by matching history, the actual state has to be the
sum of the provisional one and the unstable output of the ledger.
Since P is a *full-play* force we can use the full-play dynamics.
The history equality only holds on the deck, but unstable restriction
is injective.
-/

theorem seam_here {J} (hr : Retarded c J) (n : ℤ) :
    state j J n = state j (here j n J) 0 := by
  have e := H.ground.deck.good.host.seam_echo hr 0 n
  rw [zero_add] at e
  exact e.symm

theorem state_formula (hp : Ledger Z f g n P) :
    state j g n = state j f n + (p).retU P := by
  rw [H.seam_here H.result.ret, H.seam_here H.before.ret]
  have hf : Retarded c (here j n f) := H.before.ret.shift _
  have hg : Retarded c (here j n g) := H.result.ret.shift _
  have hr := hp.transient.toRetarded
  have hs : state j P 0 = (p).retU P :=
    (H.dyn.seam_late (i := 0) hr (by simpa using hp.stop)).trans (ZEcho.zero ..)
  rw [← hs]
  unfold state
  rw [← H.dyn.seam_add hf hr]
  apply H.ground.deck.resU.injective
  rw [H.ground.deck.resU_seamU_ret hg, H.ground.deck.resU_seamU_ret (hf.add hr)]
  exact H.ground.deck.host.dynamics.seam_congr hg (hf.add hr) (by simpa using hp.agrees.symm)

theorem step (M : Mask j R) (n : ℕ) :
    state j g (n+1 : ℕ) = (p).act (state j g n + pay Z n j.root.B) + impulse j f n := by
  obtain ⟨P, hp⟩ := H.ledger M n
  obtain ⟨φ, w⟩ := H.pulse n
  have he : state j f (n+1 : ℕ) = (p).act (state j f n) + impulse j f n := by
    simp only [Nat.cast_add, Nat.cast_one, state, H.dyn.seam H.before.ret, impulse]
  have ht := H.ground.deck.good.lab_transient w.test
  have hw : (p).retU (j.root.labForce φ) = pay Z n j.root.B := w.output
  simp only [H.state_formula hp, H.state_formula (H.advance M hp w), he,
    output_next H.dyn (hp.transient.add ht), H.dyn.retU_add hp.transient ht,
    hw, zpow_one, map_add]
  abel

end Bank

/-! ## Reading formula -/

def take (j : Job c) (g : TenF) := extendRun j.base (j.root.orbit.ret g)

def mic (h : j.Id → ℤ → TenF) (g : TenF) (n : ℤ) (i : j.Id) (x : Pt) :=
  reading j.G (j.base.linPull (take j g) ∘ j.echo n + h i n) (j.port i x)

namespace Bank
variable (H : Bank Z h f g)
include H

theorem hears {q} (hq : j.root.Query R q) (n : ℤ) :
    Heard j.G (j.base.linPull (take j g) ∘ j.echo n) q
      ((p).retReading g (q.shift (n*j.root.L))) := by
  have hd := H.ground.deck
  have hg := H.result.ret
  have hlin := hd.extend_lin Past.univ (hd.restrict_isRun (H.dyn.ret hg)).lin
  exact (heard_shift (hd.good.glass_periodic.int_mul n)).mp
    (((hq.echo n).ret hg).deck (hq.echo n) hd hlin.reg le_rfl (hd.extend_same _ _))

theorem mic_neg (M : Mask j R) {n : ℤ} (hn : n < 0) {i : j.Id} {x} (hx : x ∈ caps i) :
    mic h g n i x = 0 := by
  obtain ⟨hq, ht⟩ := M.cap_query hx
  rw [mic, H.late i n hn, add_zero, (H.hears hq n).eq, early_read hq ht H.result hn]

theorem reading_formula (M : Mask j R) (n : ℕ) {i : j.Id} {x} (hx : x ∈ caps i) :
    let q := j.port i x
    mic h g n i x = output Z (fun k => state j g k) n q + M.noise f i n x := by
  intro q
  obtain ⟨P, hp⟩ := H.ledger M n
  obtain ⟨φ, w⟩ := H.pulse n
  obtain ⟨hq : j.root.Query R q, ht⟩ := M.cap_query hx
  -- Agreement through this echo lets us read the actual wave as
  -- the sum of the provisional, the ledger and the current pulse.
  have hf : Retarded c (here j n f) := H.before.ret.shift _
  have hg : Retarded c (here j n g) := H.result.ret.shift _
  have hr := hp.transient.toRetarded
  have hw := (H.ground.deck.good.lab_transient w.test).toRetarded
  have he := hq.ret_deck H.ground.deck hg (hf.add (hr.add hw)) ht.le (H.through hp w).symm
  -- Own subtraction is the payment minus that pulse reading.
  have ha : Heard j.G (h i n) q (pay Z n (fun z => j.root.K z q) -
      (p).retReading (j.root.labForce φ) q) :=
    ⟨(w.readings i x hx).1, (eq_sub_iff_add_eq').mpr (w.readings i x hx).2.1⟩
  have hm := ((H.hears hq n).add ha).eq
  rw [← hq.ret_echo H.result.ret] at hm
  unfold here at hf he
  rw [mic, hm, he, hq.ret_add hf (hr.add hw), hq.ret_add hr hw, hq.ret_echo H.before.ret,
    output, Mask.noise, M.one _ _ hx, one_mul, hq.cooler H.before.ret, H.state_formula hp,
    map_add]
  -- The ledger's direct reading, less its unstable part,
  -- is exactly the afterglow.
  have ha := hp.after i x hx 0 le_rfl
  simp only [shade, afterglow, Int.cast_zero, zero_mul, Port.shift_zero, add_zero] at ha
  rw [← ha]
  unfold state q
  abel

theorem realize (M : Mask j R) {x}
    (hb : ∀ i, ∀ n < 0, b i n = 0) (hy : ∀ i, ∀ n < 0, y i n = 0)
    (hs : Solved (M.offset f b) (impulse j f) y Z x) :
    (∀ n : ℤ, state j g n = x n.toNat) ∧ Tuned b y h (take j g) := by
  have h0 {n} := H.result.early H.ground.deck.good (n := n)
  have hx : (fun n : ℕ => state j g n) = x := by
    funext n
    induction n with
    | zero => rw [hs.start, Nat.cast_zero, h0 le_rfl]
    | succ n ih => rw [H.step M n, ih, ← hs.step n]
  constructor
  · intro n
    rcases le_total 0 n with hn | hn
    · simp only [← hx, Int.toNat_of_nonneg hn]
    · rw [Int.toNat_of_nonpos hn, hs.start, h0 hn]
  · intro i n l hl
    change mic h g n i l + b i n l = y i n l
    rcases lt_or_ge n 0 with hn | hn
    · rw [H.mic_neg M hn hl, hb i n hn, hy i n hn, zero_add]
    lift n to ℕ using hn
    rw [H.reading_formula M n hl, hx, hs.read n i l hl, add_assoc]
    rfl

end Bank
end Accounting

-- end internal

open Accounting in -- internal
/-- Recover actual bounded responses from bounded-state model solutions.
See file doc. -/
public theorem Ground.recover [c.Ready] (hj : Ground j) {v : j.Venue}
    {R : ℝ} (hv : v.Central R) (K : Scale)
    (f : ℋ TenF) (hf : MacroForce j K true f)
    (b : ℋ (Signal j)) (hb : Fine K b) :
    ∃ (offset : ℋ (Signal j)) (dx : ℋ (ℕ → j.root.U)),
      Fine K offset ∧ (∀ n : ℋ ℕ, K.Bd 0 (dx n)) ∧
      ∀ (y : ℋ (Signal j)) (_ : Fine K y)
        (f' : ℋ TenF) (_ : MacroForce j K true f')
        (Z : ℋ (Signal j)) (h : ℋ (j.Id → ℤ → TenF)) (u : ℋ (Harp j)),
        Ev (Emits v u y Z h f f') →
        ∀ x : ℋ (ℕ → j.root.U),
          Ev (Solved offset dx y Z x) →
          (∀ n : ℋ ℕ, K.Bd 0 (x n)) →
          ∃ r : ℋ (Aug.Run c ℝ),
            Restoration j K true f' 0 r ∧ Ev (Tuned b y h r) := /-impl-/ by
  obtain ⟨M⟩ := mask hj hv
  refine ⟨M.offset f b, impulse j f, M.fine hj hf hb, impulse_bound hj hf,
    fun y hy g hg Z h u he x hs hx => ⟨Accounting.take j g, ?_⟩⟩
  have hr : Ev ((∀ n : ℤ, state j g n = x n.toNat) ∧ Tuned b y h (Accounting.take j g)) := by
    evt [pays hf, pays hg, he, hb.late, hy.late, hs] with hf hg he hb hy hs
    exact (bank hj hv hf hg he).realize M hb hy hs
  refine ⟨hg.restore_pinned hj (fun n => ?_), hr.mono And.right⟩
  exact ((hx n.toNat).dom.congr_right (.all (Real.rpow_zero _))).congr
    (hr.mono fun hr => (hr.1 _).symm)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
