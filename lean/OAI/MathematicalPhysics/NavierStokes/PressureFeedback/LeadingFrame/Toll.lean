module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltReplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stamp
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe

/-!
# Before and after the chamber

Reading out a session through the performances of P or Q.

* **Before** we can certify enough geometry for the chamber to continue.
* **After**, we get the leading stresses from the clock-probe mechanism.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Geometrical offers

Paper III §§RP.d / RQ.d.
There are four substantial checks at a booth: the tangential
test on the active aperture, and control of the covector
denominator in space, on time rays, and in the lighting epochs.
The last is treated separately, as only Q uses it.
-/

open ApertureScript NonlinearStack MovingDomain

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J n : ℕ} {w : World I}

variable [Params]

namespace Session

variable (s : Session w J n)

section

/-- Physical covector through a session; adjugate representation. -/
abbrev K (x q) := (s.bo q).K (s.frame x q)

abbrev Lighting (q) := (s.bo q).lights s.pantry (s.frame 0 q)

variable {s} {x : Rack I J} {q : Cue}

namespace Present

variable (h : s.Present x q)
include h

lemma physical {z t} (hz : z ∈ s.b.S) (ht : t ∈ w.U) :
    s.K x q (t,z) = dual (s.entry x q z t).1 ((s.bo q).k z) := by
  rw [dual, inv_of_det_one ((h.garb hz).det _ ht)]
  rfl

/-! ### At a session gate -/

lemma shift [FarApart] {z z' t} (ht : t ∈ w.U)
    (m : s.Match z z') (now : s.Now z z' t)
    (mask : (s.bo q).mask z ≠ 0) :
    ‖s.K x q (t,z')‖ ≤ ‖s.K x q (t,z)‖ := by
  rw [h.physical m.left ht, h.physical m.right ht]
  -- Frames track; and the tags agree even at inactive settings.
  obtain ⟨tag, rfl, ear⟩ := h.tag_of_mask h.used m.left mask
  have ear' := h.grip.expand m.left m.right m.cap ear mask
  have g := h.garb m.left
  have tracks := h.tracks m ht now
  obtain ⟨_, _, pitch⟩ := h.tuned tag
  have cost := tracks.tuned (g.det _ ht) ((h.garb m.right).det _ ht)
    s.m.tilt.le (h.route.one_le _ ht)
    ((g.seed h.route (s.m.c_le _)).shape _ ht).toBill
    ((h.guise m.left ear).more (s.m.c_le _))
    ((h.guise m.right ear').more (s.m.c_le _))
    (h.costumes.near m.left.1 m.cap tag h.used)
    (pitch z m.left ear) (pitch z' m.right ear')
  have move := cost.trans (mul_le_of_le_one_left (norm_nonneg _)
    (max_le (inv_le_one_of_one_le₀ s.m.tilt.le) tracks.le))
  simpa only [sub_add_cancel] using um_add move le_rfl

lemma time [StepAPI] {z t} (hz : z ∈ s.b.S) (ht : t ∈ w.U)
    {v} (hv : v ∈ s.widths t) :
    Shield.RayBound (fun u => s.K x q (t + u*v,z)) (Real.exp s.fee) := by
  have price := (StepAPI.film h.route (h.garb hz) _ ht _ hv).pole ((s.bo q).k z)
  have e : EqOn (fun u => s.K x q (t + u*v,z))
      (fun u => dual (ray (s.entry x q z) t v u).1 ((s.bo q).k z)) MovingDomain.slit :=
    fun _ hu => h.physical hz ((h.route.day _ ht _ hv).2 _ hu).1
  refine ⟨_, _, price.1.congr e, price.2.congr (fun u hu => ?_), ?_⟩
  · rw [e hu]
    rfl
  · exact mul_inv_le_one.trans (Real.one_le_exp_iff.mpr h.nonneg)

end Present

variable [FarApart] [StepAPI]

lemma Present.permit (h : s.Present 0 q) (lit : s.Lighting q) :
    (s.bo q).Permit s.b (s.slot q) s.pantry (s.frame 0 q) s.fee where
  tangent m on := h.tangent m on
  space m mask v hv := by
    obtain ⟨pair, now⟩ := h.petite (h.fits.mem m) m.1 v hv
    exact h.shift m.1 pair now mask
  time m _ _ hv := h.time (h.fits.mem m) m.1 (h.widths.symm ▸ hv)
  lit := lit

/-! ### Issuing all offers -/

abbrev Offers (s : Session w J n) := s.ch.Offers s.b s.pantry s.T s.fee

def LitGates (s : Session w J n) :=
  ∀ q, s.Uses q → s.Walk 0 (s.src q) → s.Lighting q

theorem Playing.offers (h : s.Playing) (lit : s.LitGates) :
    s.Offers s.last := by
  intro i lo hi
  obtain ⟨q, u, rfl⟩ := h.order.covers lo hi
  intro walk
  exact (h.present walk u le_rfl).permit (lit q u walk)

/-- Offer for a prelude (through just the opening slot). -/
theorem OK.offer (h : s.OK) (lit : s.LitGates) :
    s.Offers (s.dst s.first) := by
  intro i lo hi
  have e : s.ch.start = s.src s.first := h.order.open_eq
  rw [e] at lo
  have slot : i = s.slot s.first := le_antisymm (Fin.succ_le_succ_iff.mp hi) lo
  subst i
  intro walk
  have st := h.init 0
  rw [e] at st
  have u : s.Uses s.first := opening_use s.rinse
  exact (state_present st walk u le_rfl).permit (lit _ u walk)

omit [Params] [FarApart] [StepAPI] in
lemma unlit (e : s.pantry.stars = ∅) : s.LitGates := by
  intro _ _ _ _ _ _ _ _ _ _ m
  rw [e] at m; exact m.elim

end

/-!
## Payout through the clock

Towards RP.d3 of Paper III: applying the RO.p1 kernel formulas,
at one label, in **actual** P or Q islands. We read the leading stress
before any summing (including over the slope grid) or angular averaging.

* After a concert, evaluate at zero dials. Where a clock or probe
  slot is active we get the exact flash identity, since the shot is
  flat by the replay geometry.
* We also have the `Isle.Chain` rules for how stress (before averaging)
  pays back through slots. We're only needed where the emitting
  amplitude is nonzero; then that slot is active. Peel off its squared
  amplitude: `Pays` through a node asks for the exact stress at that node,
  per squared amplitude.
* With probe tag and nonzero amplitude: we emit the probe-stress square as in (RO1), scaled
  according to vertical launch (the probed vector `y − slope * x`
  in flag coordinates pairs with dz to give `1 − slope * tilt`).
  Its seed frame is the child of a clock stroke. Passing the probe back
  through this clock, apply `Orr.Seat.Good.passed` to get exactly the
  programmed probe term including that scaling. This is `Action.probe_pay`.
* We also read the Q clock emission itself: here we just have the
  direct unit response in a flag adapted to the clock (`Action.tick`).
-/

open Matrix
variable {s} {z : Venue I}

/-! ### Tick -/

namespace Action

section

variable {x : Rack I J} {q : Cue}
variable (h : s.Action x q)
include h

/-- Pace of the isle reading in this slot. -/
lemma rate (z : Venue I) : s.ch.isle.rate (s.slot q) z = s.ch.speed x (s.src q) z := by
  change w.pathM z (s.ch.rest (s.src q)).2 = _
  rw [h.fixed]

variable (hz : z ∈ s.b.S) (late : q ≠ .one) (on : s.Active q z)
include hz late on

lemma tangent_flat :
    (s.stroke x q z).Flat w.U (s.ch.speed x (s.src q) z) := by
  intro t ht u v hu hv
  rw [← h.proxy hz on ht hu hv, h.flat hz h.used late, Matrix.zero_mulVec, dotProduct_zero]

lemma rate_flat :
    (s.stroke x q z).Flat w.U (s.ch.isle.rate (s.slot q) z) :=
  (h.rate z).symm ▸ h.tangent_flat hz late on

lemma flash : (s.stroke x q z).Flash w.U (s.shot x q z).g :=
  ((h.tangent_flat hz late on).tangent_n_iff (h.record hz).good h.route.start _).mp (h.tested hz)

end

variable (h : s.Action 0 .clock)
variable (hz : z ∈ s.b.S) {p : Path} {i : Fin n}
include h hz

lemma frame {launch} (e : EqOn (s.entry 0 .clock z) p w.U) :
    ∀ t ∈ w.U, (seat launch (s.rig.lane i z.1) p).frame t =
      (s.rig.lane i z.1).push ((s.stroke 0 .clock z).F t) :=
  fun t ht => congrArg (s.rig.lane i z.1).push
    ((congrFun (h.F hz) t).trans (congrArg Prod.fst (e ht))).symm

lemma struck {a j} (ear : s.ear z (.probe i a j)) :
    let f := s.rig.lane i z.1
    ∃ g, Stroke.Axis f (s.stroke 0 .clock z).k g ∧ (s.stroke 0 .clock z).Flash w.U g ∧
      Stroke.amp f (s.stroke 0 .clock z).k g = (s.rig.score.lane i).rate a z.1 := by
  obtain ⟨on, tag⟩ := h.calls hz ear
  have e : (s.stroke 0 .clock z).k = (s.shot 0 .clock z).k := h.k_eq hz
  refine ⟨_, ?_, h.flash hz (by decide) on, ?_⟩
  · rw [e]
    exact h.axis 0 hz tag (by simp)
  · rw [e]
    exact (h.amp 0 hz tag (by simp)).trans ((h.here hz).probe ear).plateau

lemma child : EqOn (fun t => (s.entry 0 .probe z t).1)
    ((s.stroke 0 .clock z).child w.start) w.U := by
  have e : s.dst .clock = s.src .probe := h.order.clock
  intro t ht
  rw [entry, ← e]
  exact (h.record hz).child ht

/-- Terminal unit probe stress, passed through its clock.
We can use any agreeing reference pose to read the seat. -/
lemma probe_pay (next : s.Action 0 .probe) {a j}
    (ear : s.ear z (.probe i a j))
    (chain : s.ch.isle.Chain (s.slot .probe) s.b z)
    {launch} (start : w.start = launch) (agree : EqOn (s.entry 0 .clock z) p w.U) :
    let seat := seat launch (s.rig.lane i z.1) p
    let L := (s.rig.score.lane i).rate a z.1
    let v := s.rig.score.mesh.slope j
    RegularOn (seat.probe L v) w.U ∧
    s.ch.isle.Pays (s.slot .probe) z (s.src .clock) (earnings seat id s.rig.score.α L v) := by
  subst launch
  intro seat L v
  let f := s.rig.lane i z.1
  let r := s.stroke 0 .clock z
  let k := (s.stroke 0 .probe z).k
  have gu : Guise s.m.b s.m.h s.rig.score.α f := h.guise hz ear
  have g := (h.record hz).good
  have good : seat.Good w.U := ((h.garb hz).toRuns.congr h.route.raw agree.symm).good
    h.route.raw g.ord h.route.start gu.valid
  constructor
  · -- Separate inference from goal comparison (much faster).
    have reg := good.probe.comp (.prod .id (.const (L,v))) (fun _ (ht : _ ∈ w.U) => ⟨ht, trivial⟩)
    exact reg

  -- The probe frame is the clock's child, so the terminal unit stress
  -- is the square of an explicit probe flash with launch e_z.
  let probe := Stroke.flash (r.child w.start) k (asymptoticUnitVec 2)
  have pay : s.ch.isle.Pays (s.slot .probe) z (s.slot .clock).succ
      (fun t => vecMulVec (probe.N t) (probe.N t)) := by
    rw [h.order.clock]
    refine chain.congr (chain.terminal (next.rate_flat hz (by decide) chain.active)) fun t ht => ?_
    change Isle.unit (s.stroke 0 .probe z) t = _
    unfold Isle.unit Stroke.L Stroke.K
    rw [(next.F hz), h.child hz ht]
    rfl
  have lt : s.slot .clock < s.slot .probe := h.order.clock.le
  have on := (h.calls hz ear).1
  refine chain.congr (chain.pass (h.order.lo h.used) lt on
    (h.rate_flat hz (by decide) on) pay) ?_

  -- Now the exact column energy identity applies.
  obtain ⟨_, axis, flash, amp⟩ := h.struck hz ear
  have e : k = _ := (next.record hz).k
  have nz : k ≠ 0 := e.symm ▸ h.live next.used hz chain.active
  have pitch : Pitch f k 1 v := e.symm ▸ h.pitch_probe hz ear
  have run : k ⬝ᵥ (f.y - v • f.x) = 0 := by rw [dotProduct_sub, dotProduct_smul,
    pitch.x, pitch.y, smul_eq_mul, mul_one, sub_self]
  have vertical : asymptoticUnitVec 2 ⬝ᵥ (f.y - v • f.x) = 1 - s.rig.score.α * v := by
    rw [mul_comm]
    simp [gu.tilt, gu.y, asymptoticUnitVec]
  have hd : asymptoticUnitVec 2 ⬝ᵥ f.d = 0 := by rw [asymptoticUnitVec_dotProduct, gu.d]
  intro t ht
  unfold earnings
  rw [← vertical, ← show _ = L from amp]
  exact good.passed g (h.frame hz agree) axis flash nz pitch.d run hd t ht

/-- The clock's own unit stress (for Q). -/
lemma tick {launch}
    (ear : s.ear z (.clock i))
    (chain : s.ch.isle.Chain (s.slot .clock) s.b z)
    (agree : EqOn (s.entry 0 .clock z) p w.U) :
    s.ch.isle.Pays (s.slot .clock) z (s.src .clock)
      (firsts (seat launch (s.rig.lane i z.1) p) s.rig.score.α) := by
  refine chain.congr (chain.terminal (h.rate_flat hz (by decide) chain.active)) fun t ht => ?_
  change Isle.unit (s.stroke 0 .clock z) t = _
  have gu : Guise s.m.b s.m.h s.rig.score.α (s.rig.lane i z.1) := h.guise hz ear
  have axis : Stroke.Axis (s.rig.lane i z.1) (s.stroke 0 .clock z).k (asymptoticUnitVec 2) := by
    rw [(h.record hz).k]
    exact one_smul 𝓡 (asymptoticUnitVec 2 : AsymptoticVector3) ▸ gu.axis
      (h.pitch hz ear (by simp)) h.costumes.factor 1
  simp only [Isle.unit, axis.slip ((h.record hz).good.det t ht)]
  simp only [asymptoticUnitVec_dotProduct, gu.tilt, firsts,
    Orr.Seat.X, Orr.Seat.shape, h.frame hz agree t ht,
    GramTriple.shape_Q_inv, smul_vecMulVec, vecMulVec_smul, smul_smul]
  congr 1
  ring

end Action

/-- Zero-dial replay and transmission rules, ready for payouts. -/
structure Recording (s : Session w J n) : Prop where
  album : s.Album 0
  chain {z q} : z ∈ s.b.S → s.Uses q → s.ch.isle.amp (s.slot q) z ≠ 0 →
    s.ch.isle.Chain (s.slot q) s.b z

lemma Playing.recording [FarApart] [StepAPI] [Isle.Theory] (h : s.Playing)
    {terms} (showcase : s.ch.Show s.b s.pantry terms s.T s.tax s.last) :
    s.Recording where
  album := h.replay (showcase.walk (fun _ _ _ => Banner.Legal.zero))
  chain hz u := (showcase.ready.book (h.order.lo u) (h.order.hi u) (h.world hz)).chain _

/-- Probe returns in the simple case, no preceding clearances. -/
lemma Recording.returns (r : s.Recording)
    (dry : s.rinse = false)
    {land : Fin n → Set AsymptoticVector3} {launch} (start : w.start = launch)
    (inside : ∀ i, land i ⊆ s.b.W) (p : AsymptoticVector3 → Path) (root : ∀ z, s.root z = p z.1) :
    Returns s.ch.isle (s.slot .probe) s.ear s.rig.score land
      (fun i x => seat launch (s.rig.lane i x) (p x)) (fun _ => id) := by
  intro i a j x hx θ ear amp
  have c := r.album.clock
  have d := r.album.probe
  have mem : (x,θ) ∈ s.b.S := ⟨inside i hx, trivial⟩
  have first := c.order.open_eq
  rw [dry] at first
  rw [show s.ch.isle.start = _ from first]
  exact (c.probe_pay mem d ear (r.chain mem d.used amp) start
    (root (x,θ) ▸ c.clock_entry dry 0 mem)).2

end Session

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
