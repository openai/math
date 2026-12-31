module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.PreparingGateEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CriterionForStableStages
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic

/-!
# Proxies; ignition

Paper IV, §GM. The pinned solvers can emit feedback. They can
also be run at *given proxy* (open loop): we supply that feedback
instead of having the solver consume its own emissions.
This file:

* Reusable pieces for gates supplying or receiving such signals.
  After `WeatherPoint`, `WeatherDisk` in `Weather`, we continue the
  pattern: literal volume/eligibility guarantees, both at real
  representatives of qualified values, and on small complex disks
  through them to bound derivatives.
* Digital commands; here it's important that charges at model
  level imply the *literal* tolerances.
* First two gates: `Opera.flash` and `Opera.echo`, the closed
  and open versions of ignition (restoring the digital signals).
  Lift to the model with fee estimates; and characterize the
  feedback **including the model velocity** by fixedness.

Other gate proofs: `Shop`, `Exposure`, `Meter`, `Mint`, `Entrance`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol
open Packet LocalizedVorticity.SDK MemoryGeometry Cabin
open scoped FastVector Arrow.RawVS RawVS
open Studio (current)
open Grimoire (desk)

open Booth Armor Slate
open scoped ContDiff

/-! ## Proxy supplies -/

section Emission

lemma in_disk {r : ℝ} (hr : |r| < 1) : (r : ℂ) ∈ disk := by
  simpa [disk, mem_ball, Real.norm_eq_abs]

lemma norm_disk {z} (hz : z ∈ disk) : ‖z‖ ≤ 1 := by
  exact le_of_lt (by simpa [disk, mem_ball] using hz)

lemma origin_disk : (0 : ℂ) ∈ disk := by simp [disk]

variable [Scale] [p : Params]
variable {i : ℕ} {a : Phase}

abbrev tapeLine (i) (x v : Fax.raw i) (z : ℂ) : Tape :=
  tape i x + z • tape i v

lemma real_tapeLine (x v : Fax.raw i) (r : ℝ) :
    tapeLine i x v r = tape i (x + r • v) := by
  funext t y
  change _ + _ = ofRealVecLI ℂ (x t y + r • v t y)
  rw [map_add, map_smul, ← Complex.coe_smul]
  rfl

lemma test_tape (x : Fax.raw i) {m I} : TestTape m I (fun _ => tape i x) :=
  fun _ _ _ _ => Test.real _

lemma test_tapeLine (x v : Fax.raw i) {I} :
    TestTape .hol I (tapeLine i x v) := by
  intro t ht
  exact (test_tape x t ht).add ((test_tape v t ht).smul differentiableOn_id)

variable [Rental]

/-- Clearance for using a signal as supply. -/
structure ProxyOK (i : ℕ) (a : Phase) (q : Tape) : Prop where
  valid : (Rental.caps a i).Proxy univ q
  pace : LocalizedVorticity.Pace univ Hangar.order 1 q

lemma ProxyOK.proxy {q} (h : ProxyOK i a q) {I} :
    (Rental.caps a i).Proxy I q := h.valid.mono (subset_univ _)

def ProxyDisk (i) (a) (x v : Fax.raw i) :=
  ∀ z ∈ disk, ProxyOK i a (tapeLine i x v z)

lemma ProxyDisk.real {x v} (h : ProxyDisk i a x v) {r : ℝ} (hr : (r : ℂ) ∈ disk) :
    ProxyOK i a (tape i (x + r • v)) :=
  real_tapeLine x v r ▸ h _ hr

lemma ProxyDisk.base {x v} (h : ProxyDisk i a x v) : ProxyOK i a (tape i x) := by
  simpa using h.real (r := 0) (in_disk (by simp))

variable [Width] [Roster] [Fleet] [Grimoire]

private abbrev hum := -Expo.visc - 5 * Expo.memOrd

private lemma tape_proxy (f : Floor i) (x : Fax.raw i) :
    (Rental.caps a i).IsProxy univ (tape i x) ‖x‖ :=
  ⟨x.air_cxr f.length, fun t _ => x.air_div t, fun t _ =>
    ((x.air_jet t).order (by decide)).weaken (x.norm_apply_le t)⟩

private lemma proxyDisk (f : Floor i) {x v : Fax.raw i}
    (hx : ‖x‖ ≤ scalePower hum i) (hv : ‖v‖ ≤ scalePower hum i) :
    ProxyDisk i a x v := by
  intro z hz
  have := f.funds a
  constructor
  · apply ((tape_proxy f x).add ((tape_proxy f v).smul z)).weaken
    bursar f [norm_disk hz, hx, hv]
  · intro t _
    apply (((x.air_jet t).add ((v.air_jet t).const_smul z)).order (by decide)).weaken
    bursar f [norm_disk hz, (x.norm_apply_le t).trans hx, (v.norm_apply_le t).trans hv]

lemma proxyDisk_ev [Funding] (a) {x v X V} (h : Faint x) (hx : Represents X x)
    (d : ProxyFee 1 v) (hv : Represents V v) :
    Ev i, ProxyDisk i a (X i) (V i) := by
  have gap : Cost.u 6 < Real.exp hum := by trop
  rw [ProxyFee, one_mul] at d
  filter_upwards [Funding.floor, hx.eventually_lt (h.trans_lt gap),
    hv.eventually_lt (d.trans_lt gap)] with i f l r
  exact proxyDisk f l.le r.le

lemma proxyOK_ev [Funding] (a) {x X} (h : Faint x) (hx : Represents X x) :
    Ev i, ProxyOK i a (tape i (X i)) :=
  (proxyDisk_ev a h hx proxy_tariff.zero Represents.zero).mono fun _ hi => hi.base

/-! ## Proxy emissions -/

local notation "C" => Rental.caps a i

/-- Adequate phase charge. -/
structure Volume (i : ℕ) (a : Phase) (E : ℝ) : Prop where
  allows : (Rental.caps a i).Allows E
  bound : Feedback.price (Rental.caps a i) E ≤ scalePower whisper i

lemma Floor.volume (f : Floor i) (a) : Volume i a ((current i).active a) := by
  cases a <;> exact ⟨⟨by bursar f, by bursar f⟩, by bursar f⟩

lemma Floor.inlet (f : Floor i) : Volume i .late (Root.system i).Ei :=
  ⟨⟨by bursar f, by bursar f⟩, by bursar f⟩

variable {E : ℝ} {S : LocalizedVorticity.MotionSchedule} {e : LocalizedVorticity.Env} {J : Tape}

lemma Volume.signal (v : Volume i a E) (f : Floor i) (h : LocalizedVorticity.Radiant C E S e J) :
    Feedback.Signal C E (Feedback.emit C S J) :=
  (f.feedback a).signal v.allows h

lemma Volume.clear (v : Volume i a E) (f : Floor i) (h : LocalizedVorticity.Radiant C E S e J) :
    ProxyOK i a (Feedback.emit C S J) :=
  ⟨(v.signal f h).valid, fun t _ =>
    (((v.signal f h).bill t).jets.order (by decide)).weaken (v.bound.trans (by bursar f))⟩

/-- Credentials on real runs, also when the input is hypothetical. -/
structure Dispatch (i : ℕ) (a : Phase) (S : LocalizedVorticity.MotionSchedule) (J : Tape) : Prop where
  cadence : Feedback.Cadence (Rental.caps a i) S J
  reality : ∀ t ∈ S.I, LocalizedVorticity.RealVF (J t)
  eqn : Feedback.emit (Rental.caps a i) S J = tape i (post i a S J)
  clear : ProxyOK i a (Feedback.emit (Rental.caps a i) S J)
  bound : ‖post i a S J‖ ≤ scalePower whisper i

lemma Volume.dispatch (v : Volume i a E) (f : Floor i) (h : LocalizedVorticity.Radiant C E S e J)
    (g : TestTape .real S.I (fun _ => J)) : Dispatch i a S J := by
  have r : ∀ t ∈ S.I, LocalizedVorticity.RealVF (J t) := fun t ht =>
    TestVF.real_iff.mp (g t ht) _ origin_disk
  have k := (f.feedback a).reveal v.allows h (fun t ht => r t (Ico_subset_Icc_self ht))
  exact ⟨Feedback.cadence h.toTrajectory, r, funext fun t => funext (k.eqn t),
    v.clear f h, k.norm_le.trans v.bound⟩

lemma Volume.lens (v : Volume i a E) (f : Floor i) {u : ℝ → Fax.raw i}
    {e : ℂ → LocalizedVorticity.Env} {J : ℂ → Tape}
    (h : ∀ z ∈ disk, LocalizedVorticity.Radiant C E S (e z) (J z))
    (test : TestTape .hol S.J J)
    (r : ∀ t : ℝ, (t : ℂ) ∈ disk → Feedback.emit C S (J t) = tape i (u t)) :
    Lens (scalePower whisper i) u := by
  have hol := (f.feedback a).test h test
  apply Lens.smTime
  intro t
  refine Lens.sol (hol t trivial)
    (fun z hz => ((v.signal f (h z hz)).bill t).jets.weaken v.bound)
    (fun s hs x => ?_)
  exact congrFun (congrFun (r s (in_disk hs)) t) x

namespace Dispatch

omit [Grimoire] in
lemma read (h : Dispatch i a S J) : EqOn (tape i (post i a S J)) ((C).proxyOf J) S.J :=
  fun t ht => by rw [← h.eqn, Feedback.emit_mem ht]

lemma equal (f : Floor i) {K : Tape} (h : Dispatch i a S J) (g : Dispatch i a S K)
    {t} (d : t ∈ S.J → J t = K t) : post i a S J t = post i a S K t := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact ((f.feedback a).compare h.cadence g.cadence (le_refl 0) fun ht =>
      by rw [d ht, sub_self]; intro x; simp).trans (by simp)

lemma silence (f : Floor i) (h : Dispatch i a S J) {t}
    (d : t ∈ S.J → J t = 0) : post i a S J t = 0 := by
  have z : Feedback.emit C S J t = 0 := by
    by_cases ht : t ∈ S.J
    · rw [Feedback.emit_mem ht, d ht]
      funext x; simp [LocalizedVorticity.Caps.project, biotSavart]
    · exact Feedback.emit_notMem ht
  ext x j
  have k : post i a S J t x = 0 := by
    simpa only [z, Pi.zero_apply, map_zero] using (f.feedback a).rule h.cadence t x
  rw [k]; rfl

end Dispatch

/-! ## Common assurances for Aura notes -/

open Concert

/-- The score covers its slot; Dispatch; also seam and pace bounds.
This is at literal weather; whether that weather has ground viscosity
is a separate question. -/
structure Encore (i : ℕ) (a : Phase) (m : Movement) (S : LocalizedVorticity.MotionSchedule)
    (x : (Weather a).raw i) (J : Tape) : Prop where
  slot : S.J = m.slot a
  radiant : ∃ E, (Rental.caps a i).Allows E ∧
    LocalizedVorticity.Radiant (Rental.caps a i) E S (window i a m x) J
  dispatch : Dispatch i a S J
  start : m ≠ .entry → Aura.seam (Rental.caps a i) (J S.a)
  finish : m ≠ .exit → Aura.seam (Rental.caps a i) (J S.b)
  pace : LocalizedVorticity.Pace S.J 20 (((Rental.caps a i).tax 20) ^ (50000 : ℝ)) J

namespace Floor

variable (f : Floor i)
include f

local notation "D" => desk i

lemma entry_slot (a) : (Slate.score D a).J = Movement.slot a .entry := by
  unfold LocalizedVorticity.MotionSchedule.J
  cases a
  · change Ico (D).door.scoreA.a (D).door.scoreB.b = _
    rw [f.license.door.paidA.1, f.license.door.paidB.2.1]; rfl
  · change Ico (D).arch.score.a (D).arch.score.b = _
    rw [f.license.arch.paid.1, f.license.arch.paid.2.1]; rfl

lemma forge_slot (a) : ((D).forge a).score.J = Movement.slot a .forge := by
  rw [LocalizedVorticity.MotionSchedule.J, (f.license.forge a).paid.1, (f.license.forge a).paid.2.1]
  cases a <;> rfl

lemma cape_slot : (D).cape.score.J = Movement.slot .late .exit := by
  rw [LocalizedVorticity.MotionSchedule.J, f.license.cape.paid.1, f.license.cape.paid.2.1]; rfl

lemma reach20 (a) : 20 ∈ reach (Rental.caps a i) := ⟨by decide, le_trans (by decide) f.depth⟩

lemma V_high (a) : (Root.system i).V ∈ Icc 1 (Rental.caps a i).high :=
  ⟨f.V, by rw [LocalizedVorticity.Caps.high, Rental.currency]; norm_num; bursar f⟩

lemma V_beat (a) : (Root.system i).V ∈ beat (Rental.caps a i) :=
  ⟨f.V, by rw [LocalizedVorticity.Caps.high, Rental.currency]; norm_num; bursar f⟩

lemma pace20 {I} {w} (h : LocalizedVorticity.Pace univ Hangar.order 1 w) :
    LocalizedVorticity.Pace I 20 (Root.system i).V w :=
  fun t _ => ((h t trivial).order (by decide)).weaken f.V

lemma retax {n : ℕ} (hn : n ≤ 100)
    (h : LocalizedVorticity.Pace S.I 20 ((C).tax 20 ^ n * (Root.system i).V) J) :
    LocalizedVorticity.Pace S.J 20 ((C).tax 20 ^ (50000 : ℝ)) J := by
  intro t ht
  apply (h t (Ico_subset_Icc_self ht)).weaken
  rw [LocalizedVorticity.Caps.tax_eq _ (f.reach20 a).2]; norm_num
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by bursar f) hn) (by bursar f)).trans ?_
  bursar f

lemma seam {g} (h : LocalizedVorticity.SupLe g ((C).Q ^ (-0.45 : ℝ))) : Aura.seam (C) g :=
  fun x => (h x).trans
    (by unfold LocalizedVorticity.Caps.Q LocalizedVorticity.Caps.u; norm_num; bursar f)

lemma seam_zero {g} (e : g = 0) : Aura.seam (C) g :=
  f.seam (fun x => by rw [e, Pi.zero_apply, norm_zero]; unfold LocalizedVorticity.Caps.Q LocalizedVorticity.Caps.u; positivity)

end Floor

variable [Funding] {m : Movement}

omit [Scale] p [Rental] [Width] [Roster] [Fleet] [Grimoire] [Funding] in
private lemma playback_sub (hm : m ≠ .exit) : m.slot .early ⊆ fuse := by
  cases m
  · exact Ico_subset_Ico le_rfl (by norm_num [Movement.finish, Movement.start])
  · exact Ico_subset_Ico (by norm_num [Movement.start]) le_rfl
  · contradiction

private structure Frame (i : ℕ) (a : Phase) (m : Movement)
    (x : (Weather a).raw i) (v : Bell.raw i) (g : Prop) : Prop where
  cheap t : t ∈ m.slot a → ‖v t‖ ≤ 1
  agrees : g → (window i a m x).Agrees (m.slot a) (Aura.still v)

private lemma frame {w} {v} (h : Mute a w) (hv : Represents v (Aura.velocity a w))
    (hm : a = .early → m ≠ .exit) :
    ∃ X, Represents X w ∧ Ev i, Frame i a m (X i) (v i) (Aura.Ground a w) := by
  have lt : Cost.u 4 < Real.exp 0 := by trop
  cases a
  · refine ⟨_, hv.prod (represents_reprSeq w.2), ?_⟩
    filter_upwards [hv.eventually_lt (h.velocity.trans_lt lt)] with i hi
    rw [scalePower_zero] at hi
    exact ⟨fun t _ => ((v i).norm_apply_le t).trans hi.le,
      fun _ => (LocalizedVorticity.Caps.agrees_clip ..).symm⟩
  · obtain ⟨b, hb, ok⟩ : ∃ b, Represents b w.2 ∧ (Aura.Ground .early w → ∀ i, b i = (1, 1)) := by
      by_cases e : w.2 = (1, 1)
      · rw [e]; exact ⟨_, Represents.one.prod Represents.one, fun _ _ => rfl⟩
      · exact ⟨_, represents_reprSeq _, fun g => False.elim (e g)⟩
    have sub := playback_sub (hm rfl)
    refine ⟨_, hv.prod hb, ?_⟩
    filter_upwards [SmTime.trace_bound 0.130 0.153 (k := 0) hv
      (by simp only [Hyper.std_ofScientific]
          exact fun t ht => (h.velocity t ht).trans_lt lt)] with i hi
    rw [scalePower_zero] at hi
    refine ⟨fun t ht => (hi t (sub ht)).le, fun g =>
      (LocalizedVorticity.Caps.agrees_clip ..).symm.trans ⟨?_, ?_⟩⟩
    · intro t ht
      have lt : t < 0.18 := (sub ht).2.trans (by norm_num)
      simp [env, Hangar.main, Hangar.draft, lt]
      rfl
    · intro t ht
      simp only [env, Hangar.main, Hangar.factor, ok g, ite_self, mul_one]
      rfl

/-- Arbitrary-representative law for a movement. In Main, when the
viscosity controls are both set to one in the model we use
representatives that are literally one. -/
lemma playback {S : RepresentativeSequence LocalizedVorticity.MotionSchedule}
    {w y} (h : Mute a w) (hm : a = .early → m ≠ .exit)
    (call : ∀ X, Represents X w →
      ∃ J : RepresentativeSequence Tape, Represents (fun i => post i a (S i) (J i)) y ∧
        (Ev i, Encore i a m (S i) (X i) (J i))) :
    Aura.CanPlay a m S w y := by
  intro v hv
  obtain ⟨X, hx, f⟩ := frame h hv hm
  obtain ⟨J, r, g⟩ := call X hx
  refine ⟨J, ?_, r⟩
  filter_upwards [f, g] with i p n
  obtain ⟨E, u, q⟩ := n.radiant
  refine ⟨⟨E, _, u, q, fun e => ?_⟩, n.dispatch.reality, n.start, n.finish, n.pace, ?_⟩
  · rw [n.slot]; exact ⟨(p.agrees e).w, (p.agrees e).ν⟩
  · rw [n.slot]; exact p.cheap

end Emission

/-! ## Digital ingress -/

open Crew (Clerk)

abbrev reserve : Clerk .late := ⟨.bank .early, by decide⟩

@[elab_as_elim]
lemma clerks {motive : (a : Phase) → Clerk a → Prop} {a} (c : Clerk a)
    (side : motive .late (.ofBank _))
    (backup : motive .late reserve)
    (data : motive .late (.ofData _))
    (direct : motive .early (.ofBank _))
    (ink : motive .early (.ofData _)) : motive a c := by
  obtain ⟨k, h, g⟩ := c
  cases k
  case bank p => cases a <;> cases p <;> first | assumption | contradiction
  case data => cases a <;> assumption
  all_goals contradiction

variable [Width] {i : ℕ} {a : Phase}

/-! ### Packing and lanes -/

abbrev Commands (i) (a) := (Width.table i).Command a

variable [Scale]

def pack (i : ℕ) : (a : Phase) → (Commands i a → ℝ) → (Cup a).raw i
  | .late, q => (fun j => q ⟨.ofBank _, j⟩, fun j => q ⟨reserve, j⟩, fun j => q ⟨.ofData _, j⟩)
  | .early, q => (fun j => q ⟨.ofBank _, j⟩, fun j => q ⟨.ofData _, j⟩)

lemma word_pack (q) : word i a (pack i a q) = q := by
  funext ⟨c, j⟩
  cases c using clerks <;> rfl

lemma pack_represents {x : (Cup a).X} {q : ∀ i, Commands i a → ℝ} (h : ∀ c : Clerk a,
    Represents (fun i j => q i ⟨c, j⟩) (picked a c x)) :
    Represents (fun i => pack i a (q i)) x := by
  cases a
  · exact (h (.ofBank _)).prod ((h reserve).prod (h (.ofData _)))
  · exact (h (.ofBank _)).prod (h (.ofData _))

lemma word_affine (x v : (Cup a).raw i) (r : ℝ) (j) :
    word i a (x + r • v) j = word i a x j + r * word i a v j := by
  obtain ⟨c, j⟩ := j
  cases c using clerks <;> rfl

lemma word_represents {x : (Cup a).X} {X} (h : Represents X x) (c : Clerk a) :
    Represents (fun i j => word i a (X i) ⟨c, j⟩) (picked a c x) := by
  cases c using clerks
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd
  · exact h.fst
  · exact h.snd

lemma norm_picked (x : (Cup a).X) (c : Clerk a) : ‖picked a c x‖ ≤ ‖x‖ := by
  cases c using clerks
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)
  · exact le_max_left ..
  · exact le_max_right ..

abbrev shoutLine (i) (a) (x v : (Cup a).raw i) (z : ℂ) : Commands i a → ℂ :=
  fun j => shout i a x j + z * shout i a v j

lemma shout_real (x v : (Cup a).raw i) (r : ℝ) :
    shoutLine i a x v r = shout i a (x + r • v) := by
  funext j; simp [shoutLine, shout, word_affine]

lemma shout_test (x : (Cup a).raw i) {m} : Forge.TestInput m (fun _ => shout i a x) :=
  fun _ => Test.real _

lemma shout_hol (x v : (Cup a).raw i) : Forge.TestInput .hol (shoutLine i a x v) :=
  fun _ => (differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _))

/-! ### Consulting at the requested labels -/

open MemoryGeometry.Dim

section
omit [Scale]

variable {k : Crew}
abbrev Paintpot (i : ℕ) := Forge.Preset (Width.table i)

def request (s : Paintpot i) : (k : Crew) → rawSigns k i
  | .bank p => s.bank p
  | .data => s.data
  | .mic | .queue | .sign | .seed | .analog => ()

lemma asked (x : rawSigns k i) : request (ask i k x) k = x := by
  cases k
  case bank => exact update_self ..
  all_goals rfl

lemma request_bit (s : Paintpot i) (j : Idx k i) :
    rawBit i k (request s k) j = s.bit ⟨k, j⟩ := by
  cases k
  case data => cases j <;> rfl
  all_goals rfl

lemma cornBadge (a) (j : Idx k i) :
    Forge.perkBadge (p := .late) (corn i a k j) = Forge.badge ⟨k, j⟩ := by
  cases k
  case bank p => cases p <;> cases a <;> rfl
  case seed => cases j; cases a <;> rfl
  all_goals cases a <;> rfl

lemma corn_bit (a) (s : Paintpot i) (j : Idx k i) :
    s.bit (cornTag (corn i a k j)) = s.bit ⟨k, j⟩ := by
  cases k
  case bank p => cases p <;> cases a <;> rfl
  all_goals cases a <;> rfl

lemma corn_copy (a) (x : rawSigns k i) (j : Idx k i) :
    (ask i k x).copy (p := .late) (corn i a k j) = ResponseSwitch.sign (rawBit i k x j) := by
  apply congrArg ResponseSwitch.sign
  rw [perkTag, corn_bit, ← request_bit, asked]

lemma wand_copy (x : rawSigns .data i) (j : Idx .data i) :
    (ask i .data x).copy (p := .early) j = ResponseSwitch.sign (rawBit i .data x j) := by
  cases j <;> rfl

lemma request_share {s t : Paintpot i} (h : request s k = request t k) (j : Idx k i) :
    Forge.Share (s.issue a) (t.issue a) (Forge.badge ⟨k, j⟩) := by
  apply Forge.Preset.share
  cases k
  case data =>
    cases j
    · trivial
    · exact h
  case bank p => exact congrFun h _
  all_goals trivial

lemma preset_bank (t : Tags a) :
    (preset i a t).bank a = reprSeq (setting a t) i := by cases a <;> rfl

lemma request_minus (t : Tags .late) (k) :
    request (preset i .late t) k = reprSeq (signage t k) i := by
  cases k
  case bank p => cases p <;> rfl
  all_goals rfl

end

variable [p : Params]

lemma true_key {t x} (h : Primed a t x) (c : Clerk a) :
    ∃ u : Signs c, TrueColor c u (picked a c x) ∧
      (∀ i, request (preset i a t) c = reprSeq u i) := by
  cases c using clerks
  · exact ⟨_, h.1, fun _ => rfl⟩
  · exact ⟨_, h.2.1, fun _ => rfl⟩
  · exact ⟨_, h.2.2, fun _ => rfl⟩
  · exact ⟨_, h.1, fun _ => rfl⟩
  · exact ⟨_, h.2, fun _ => rfl⟩

omit [Width] p in
lemma vanishing (A : VS) [∀ i, SeminormedAddCommGroup (A.raw i)]
    [∀ i, NormedSpace ℝ (A.raw i)] [ModelNorm A.X A.raw]
    {x : A.X} {X} (hx : Represents X x) (h : ‖x‖ < 1) {b : ℝ} (hb : 0 < b) :
    Ev i, ‖X i‖ ≤ b := by
  rw [← norm_fixed hb.ne'] at h
  by_contra g
  apply h.not_ge
  exact (represents_fixed b).norm_le_norm_of_ev hx ((holds_not.mpr g).mono fun _ h =>
    (Real.norm_of_nonneg hb.le).trans_le (lt_of_not_ge h).le)

section
variable [Separated p]

lemma color_raw {k s x X} (h : TrueColor k s x) (hx : Represents X x) :
    Ev i, ∀ j, ‖X i j - ResponseSwitch.sign (rawBit i k (reprSeq s i) j)‖ ≤ 0.041 := by
  obtain ⟨_, y, b, d⟩ := h
  obtain ⟨Y, hy⟩ := exists_represents y
  have rep : Represents (fun _ => (0.0405 : ℝ)) (0.0405 : 𝓡) := Represents.ofScientific ..
  have lt := b.trans_lt (show _ < 1 by trop)
  filter_upwards [vanishing (Qty k) (hx.sub hy) lt (show (0 : ℝ) < 0.0005 by norm_num),
    (hy.sub (represents_tint (represents_reprSeq s))).cmag.lt rep
      (d.trans_lt (by norm_num))] with i a g j
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y i j) _).trans ?_
  exact (add_le_add ((norm_le_pi_norm _ j).trans a)
    ((norm_le_pi_norm _ j).trans g.le)).trans (by norm_num)

lemma key_ev {x X t} (h : Primed a t x) (hx : Represents X x) :
    Ev i, ∀ j, ‖shout i a (X i) j - (preset i a t).key j‖ ≤ 0.041 := by
  simp only [Sigma.forall]
  apply Filter.eventually_all.mpr
  intro c
  obtain ⟨s, col, g⟩ := true_key h c
  filter_upwards [color_raw col (word_represents hx c)] with i hi j
  rw [shout, ← Complex.ofReal_sub, Complex.norm_real]
  simpa only [← g, request_bit] using! hi j

lemma shout_paid {x X t} (h : Primed a t x) (hx : Represents X x) :
    Ev i, (preset i a t).Paid (shout i a (X i)) :=
  (key_ev h hx).mono fun _ hi j => (hi j).trans (by norm_num)

lemma line_paid {x X t v V} (h : Primed a t x) (hx : Represents X x)
    (d : PinFee 1 (v : (Cup a).X)) (hv : Represents V v) :
    Ev i, ∀ z ∈ disk, (preset i a t).Paid (shoutLine i a (X i) (V i) z) := by
  have lt : ‖v‖ < 1 := d.trans_lt (by trop)
  have ev : Ev i, ∀ j, ‖shout i a (V i) j‖ ≤ 0.04 := by
    simp only [Sigma.forall, shout, Complex.norm_real]
    apply Filter.eventually_all.mpr
    intro c
    filter_upwards [vanishing (Qty c) (word_represents hv c) ((norm_picked v c).trans_lt lt)
      (show (0 : ℝ) < 0.04 by norm_num)] with i hi j
    exact (norm_le_pi_norm _ j).trans hi
  filter_upwards [key_ev h hx, ev] with i k b z hz j
  rw [shoutLine, add_sub_right_comm]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  exact (add_le_add (k j)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_disk hz)).trans (b j))).trans (by norm_num)

end

/-! ## Ignition -/

variable [Rental] [Roster] [Fleet] [Grimoire]

abbrev sparkScore (i) (a) := ((desk i).forge a).score

local notation "T" => current i
local notation "D" => desk i
local notation "S" => sparkScore i a
local notation "C" => Rental.caps a i
local notation "E" => Studio.active T a

abbrev fire (i : ℕ) (a) (x : (Weather a).raw i) :=
  report (current i) (desk i) a (env i a x)

/-- Complex proxy supply, option for open/closed. -/
structure Coil (i) (a) (m) (q : ℂ → Option Tape) : Prop where
  accepts z : z ∈ disk → PacketExpression.Accept (Rental.caps a i) (sparkScore i a).I (q z)
  trial : PacketExpression.Trial m (sparkScore i a).I q

section
omit [Roster] [Fleet]

lemma Coil.closed {m} : Coil i a m (fun _ => none) :=
  ⟨fun _ _ => trivial, .closed⟩

lemma ProxyOK.coil {x} (h : ProxyOK i a (tape i x)) :
    Coil i a .real (fun _ => some (tape i x)) :=
  ⟨fun _ _ => h.proxy, .supply (test_tape x)⟩

lemma ProxyDisk.coil {x v} (h : ProxyDisk i a x v) :
    Coil i a .hol (fun z => some (tapeLine i x v z)) :=
  ⟨fun z hz => (h z hz).proxy, .supply (test_tapeLine x v)⟩

end

lemma plain_fire (f : Floor i) {e q y} (h : Suit T a e)
    (ok : PacketExpression.Accept C (S).I q) (hy : Forge.Ready y) :
    LocalizedVorticity.Radiant.Plain C E S (Slate.clip T a .forge e) (report T D a e q y).J :=
  (f.license.forge a).plain (h.pass f.license ok) hy

lemma WeatherTest.ignite {m e q y} (h : WeatherTest i a m e) (f : Floor i)
    (k : Coil i a m q) (hy : ∀ z ∈ disk, Forge.Ready (y z)) (t : Forge.TestInput m y) :
    TestTape m univ (fun z => (report T D a (e z) (q z) (y z)).J) ∧
    Forge.TestGoods m (fun z => (report T D a (e z) (q z) (y z)).data) :=
  (f.license.forge a).test (h.clip .forge) (h.profile f) k.trial t
    (fun z hz => (h.suit z hz).pass f.license (k.accepts z hz)) hy

/-- Successful raw ignition. -/
structure Flare (i) (a) (x : (Weather a).raw i)
    (g : PacketExpression.Report (Forge.Goods (Width.table i) a)) : Prop where
  encore : Encore i a .forge (sparkScore i a) x g.J
  reality : g.data.Real

lemma WeatherPoint.ignite {x q y} (h : WeatherPoint i a x) (f : Floor i)
    (k : Coil i a .real (fun _ => q)) (hy : Forge.Ready y)
    (t : Forge.TestInput .real (fun _ => y)) :
    Flare i a x (fire i a x q y) := by
  obtain ⟨test, goods⟩ := h.real.ignite f k (fun _ _ => hy) t
  have ok := k.accepts _ origin_disk
  have plain := plain_fire f h.suit ok hy
  have hear := (f.volume a).dispatch f plain.toRadiant (fun t _ => test t trivial)
  refine ⟨⟨f.forge_slot a, ⟨_, (f.volume a).allows, plain.toRadiant⟩, hear,
    fun _ => f.seam plain.start, fun _ => f.seam plain.finish, ?_⟩, goods.real origin_disk⟩
  exact f.retax (n := 10) (by decide) ((f.license.forge a).pace
    (h.suit.pass f.license ok) hy (f.reach20 a).2 (f.V_high a)
    (f.pace20 h.suit.ignition.pace))

lemma WeatherPoint.emit {x q y} (h : WeatherPoint i a x) (f : Floor i)
    (k : Coil i a .real (fun _ => q)) (hy : Forge.Ready (shout i a y)) :
    Encore i a .forge S x (fire i a x q (shout i a y)).J :=
  (h.ignite f k hy (shout_test y)).encore

lemma WeatherDisk.flare {x v} {q : ℂ → Option Tape} (h : WeatherDisk i a x v) (f : Floor i)
    (k : Coil i a .hol q)
    (r : ∀ t : ℝ, (t : ℂ) ∈ disk → Coil i a .real (fun _ => q t))
    {s : Paintpot i} {y w}
    (hy : ∀ z ∈ disk, s.Paid (shoutLine i a y w z)) :
    Lens (scalePower whisper i) (fun t => send i a (x + t • v) (q t) (y + t • w)) := by
  have g := (h.hol.ignite f k (fun z hz => ⟨s, hy z hz⟩) (shout_hol y w)).1
  refine (f.volume a).lens f
    (fun z hz => (plain_fire f (h.suit z hz) (k.accepts z hz) ⟨s, hy z hz⟩).toRadiant)
    (fun t _ => g t trivial) ?_
  intro t ht
  rw [fieldLine_real, shout_real]
  exact ((h.real ht).emit f (r t ht) ⟨s, by rw [← shout_real]; exact hy _ ht⟩).dispatch.eqn

namespace Opera

variable [Funding]

lemma flash_quote (a s) :
    Quote (Weather a ×ₚ Cup a) Fax (flashOk a s) (fun i => Booth.flash i a)
      (DoseFee a ×ₜ PinFee) counter whisper where
  tariff := (weather_tariff a).prod (pin_tariff _)
  safe := (weather_safe a).prod (primed_safe a s)
  lens ok hx d hv := by
    refine ⟨_, Growth.refl _, ?_⟩
    filter_upwards [Funding.floor, weatherDisk_ev ok.1 hx.fst d.1 hv.fst,
      line_paid ok.2 hx.snd d.2 hv.snd] with i f h g
    exact h.flare f .closed (fun _ _ => .closed) g

lemma echo_quote (a) :
    Quote (EchoIn a) Fax (echoOk a) (fun i => Booth.echo i a)
      (DoseFee a ×ₜ ProxyFee ×ₜ PinFee) counter whisper where
  tariff := (weather_tariff a).prod (proxy_tariff.prod (pin_tariff _))
  safe := echo_safe a
  lens ok hx d hv := by
    obtain ⟨s, l⟩ := ok.2.2
    refine ⟨_, Growth.refl _, ?_⟩
    filter_upwards [Funding.floor, weatherDisk_ev ok.1 hx.fst d.1 hv.fst,
      proxyDisk_ev a ok.2.1 hx.snd.fst d.2.1 hv.snd.fst,
      line_paid l hx.snd.snd d.2.2 hv.snd.snd] with i f h k g
    apply (h.flare f k.coil (fun t ht => by rw [real_tapeLine]; exact (k.real ht).coil) g).congr
    intro t _; rw [real_tapeLine]; rfl

lemma flash_stable (a s) : Stable (flash a s) := (flash_quote a s).regular

lemma echo_stable (a) : Stable (echo a) := (echo_quote a).regular

open Cost

lemma flash_bound {s x} (h : (flash a s).Ok x) : Whisper ((flash a s).out x) :=
  whisper_of ((flash_quote a s).price h)

lemma flash_lip {s w x y} (h : (flash a s).Ok (w, x)) (g : (flash a s).Ok (w, y)) :
    ‖(flash a s).out (w, x) - (flash a s).out (w, y)‖ ≤ u 60 * ‖x - y‖ := by
  have d : 0 < P := Real.exp_pos _
  refine ((flash_quote a s).lip h g (t := ‖x - y‖ * P) ?_).trans ?_
  · rw [Prod.mk_sub_mk, sub_self]
    exact ⟨zero_dose a (by positivity), by rw [PinFee, normFee, mul_inv_cancel_right₀ d.ne']⟩
  · rw [mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (by trop) (norm_nonneg _)

attribute [local instance] gates

lemma forges (a) : Aura.Forges a (fun i => sparkScore i a) := by
  intro s x ok
  change flashOk a s x at ok
  change Aura.CanPlay _ _ _ _ ((flash a s).out x)
  apply playback ok.1 (by simp)
  intro X hx
  obtain ⟨Y, hy⟩ := exists_represents x.2
  refine ⟨fun i => (fire i a (X i) none (shout i a (Y i))).J,
    (flash_quote a s).rep (X := fun i => (X i, Y i)) ok (hx.prod hy), ?_⟩
  filter_upwards [Funding.floor, weatherPoint_ev ok.1 hx, shout_paid ok.2 hy] with i f h k
  exact h.emit f .closed ⟨_, k⟩

end Opera

/-! ## Echo and its fixed point

Given the digital inputs, the flash proxy is characterized by
echo fixedness. Substitution of emissions as supply is literal at
representatives; uniqueness (also through the velocity) is by
strict contraction at model level.
-/

lemma WeatherPoint.plug {x y} (h : WeatherPoint i a x) (f : Floor i)
    (hy : Forge.Ready (shout i a y)) :
    fire i a x (some (tape i (Booth.flash i a (x, y)))) (shout i a y) =
    fire i a x none (shout i a y) :=
  (f.license.forge a).plug (h.suit.closed f.license) hy (h.emit f .closed hy).dispatch.read

lemma send_post (x : (Weather a).raw i) (q y) :
    send i a x q y = post i a S (fire i a x q (shout i a y)).J := rfl

lemma WeatherPoint.echo {x y} (h : WeatherPoint i a x) (f : Floor i)
    (hy : Forge.Ready (shout i a y)) :
    Booth.echo i a (x, Booth.flash i a (x, y), y) = Booth.flash i a (x, y) := by
  rw [Booth.echo, send_post]
  change post i a S (fire i a x (some (tape i (Booth.flash i a (x, y)))) (shout i a y)).J = _
  rw [h.plug f hy, ← send_post]
  rfl

namespace Opera

variable [Funding] {s : Tags a}

lemma echo_ok {x} (ok : (flash a s).Ok x) :
    echoOk a (x.1, (flash a s).out x, x.2) :=
  ⟨ok.1, (flash_bound ok).faint, s, ok.2⟩

lemma echo_flash {x} (ok : (flash a s).Ok x) :
    (echo a).out (x.1, (flash a s).out x, x.2) = (flash a s).out x := by
  obtain ⟨X, hx⟩ := exists_represents x
  have r := (flash_quote a s).rep ok hx
  have q := (echo_quote a).rep (echo_ok ok) (hx.fst.prod (r.prod hx.snd))
  apply Represents.eq _ r
  apply q.congr
  filter_upwards [Funding.floor, weatherPoint_ev ok.1 hx.fst, shout_paid ok.2 hx.snd] with i f h g
  exact h.echo f ⟨_, g⟩

lemma echo_at {x y} (h : (flash a s).At x y) : (echo a).At ⦗x.l, y, x.r⦘ y := by
  have ok := echo_ok h.ok
  rw [h.val] at ok
  have u := (flash_stable a s).shoots h
  refine ⟨ok, ((echo_stable a).through
    ((shows_beam x.l).pair (u.pair (shows_beam x.r))) ⟨ok, rfl⟩).eq u ?_⟩
  filter_upwards [(flash_stable a s).near h.ok] with t ht
  rw [show beam x.l t = (beam x t).1 from rfl, show beam x.r t = (beam x t).2 from rfl]
  exact echo_flash ht

open Cost

omit [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
private lemma discrepancy (w : (Weather a).X) (α : (Cup a).X) (x y : Fax.X) :
    (DoseFee a ×ₜ ProxyFee ×ₜ PinFee) (‖x - y‖ / u 6) ((w, x, α) - (w, y, α)) := by
  have d : 0 < u 6 := Real.exp_pos _
  have e : 0 < P := Real.exp_pos _
  simp only [Prod.mk_sub_mk, sub_self, combo]
  refine ⟨zero_dose a (by positivity), ?_, ?_⟩
  · rw [ProxyFee, div_mul_cancel₀ _ d.ne']
  · rw [PinFee, normFee, norm_zero]; positivity

private lemma shrink {x y : Fax.X} (h : ‖x - y‖ ≤ (‖x - y‖ / u 6) * u 70) : x = y := by
  by_contra g
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)] at h
  exact not_lt_of_ge h (mul_lt_mul_of_pos_left (by trop) (norm_pos_iff.mpr (sub_ne_zero.mpr g)))

lemma echo_unique {w α x y}
    (h : (echo a).At ⦗w, x, α⦘ x) (g : (echo a).At ⦗w, y, α⦘ y) : x = y := by
  have v : x.val = y.val := by
    apply shrink
    conv_lhs => rw [← h.val, ← g.val]
    exact (echo_quote a).lip h.ok g.ok (discrepancy _ _ _ _)
  apply Prod.ext v
  change x.vel = y.vel
  apply shrink
  obtain ⟨_, reg⟩ := echo_stable a
  obtain ⟨d, e, -⟩ := reg.slope h.ok
  have b : ⦗w, y, α⦘.val = ⦗w, x, α⦘.val := Prod.ext rfl (Prod.ext v.symm rfl)
  conv_lhs => rw [← h.vel, ← g.vel, b, e, ← map_sub, ← e]
  exact (echo_quote a).push h.ok (discrepancy _ _ _ _)

lemma of_echo {x y} (ok : (flash a s).Ok x.val) (h : (echo a).At ⦗x.l, y, x.r⦘ y) :
    (flash a s).At x y :=
  ⟨ok, echo_unique (echo_at ⟨ok, rfl⟩) h⟩

end Opera
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
