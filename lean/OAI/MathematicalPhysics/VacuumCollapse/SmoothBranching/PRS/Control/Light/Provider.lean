module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding

/-!
# Performing the transport jobs

Driver algorithms and verification for `Light.API`. See `hand`.

There are two levels to the slot boundary interaction.

* Getting data: insert the **seam value** as initial condition, obtaining
  agreement on an overlap by uniqueness.
* Giving data: only for an incoming bunch, extract the incoming field
  by sampling a trial run. The outgoing start data can be arbitrary in that
  run, since the **incoming seam value** is independent of them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn Density)
open Optic Stab.Laser.Polar.Reef Games
open Ultra Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## The algorithms -/

abbrev PBox := Multi UnitID PhaseFn
abbrev WBox := Multi UnitID WaveFn

def pairBox (ψb ψo : PBox) : Half → PBox
  | .back => ψb
  | .out => ψo

section
variable (s : Site) (u : Cue) (z : ℂ)

def reading (e : Duo PhaseFn) : PBox :=
  fun q => s.way.liftPhi q.1 (low s u e 0 q.2)

def ptrace (h : Half) (ψ : PBox) : Strip :=
  track s u z fun b i => taste s i h (ψ (i,b))

def pdata (ψ : Half → PBox) : Duo Start :=
  roll fun h => if u.pin ∧ h = .back then 0 else ptrace s u z h (ψ h)

def wtrace (B : WBox) : Strip :=
  track s u z fun b i => catchWave s i .out (B (i,b))

def wdata (brim : Duo WaveFn) (out : Strip) : Duo Start :=
  roll (sides (brimData s u brim) out)

def tones (F : Duo WaveFn) : Duo WaveFn :=
  fun b => sound (F b)

def reel (F brim : Duo WaveFn) (out : Strip) : Duo WaveFn :=
  screen s (wavePlan u true) (tones F) (wdata s u brim out)

def launching (F brim : Duo WaveFn) : WBox :=
  fun q => fetch s q.1 (reel s u F brim 0 q.2)

def hand : Hand where
  phase e ψb ψo := low s u e (pdata s u z (pairBox ψb ψo))
  read := reading s u
  launch := launching s u
  drive F brim B := reel s u F brim (wtrace s u z B)
  serve B := reel s u 0 0 (wtrace s u z B)

end

/-! ## Phase -/

variable {w : Theater} {r : Ask} {T : ℝ} {h : Half}

section
variable {s : Site} {u : Cue} {z : ℂ} {ψ : Half → PBox} {e : Duo PhaseFn}
variable {i : UnitID} {l : Label} {b : Bool}

lemma pdata_use (np : ¬(u.pin ∧ h = .back)) :
    pdata s u z ψ b i h = ptrace s u z h (ψ h) b i := by
  rw [pdata, roll, ite_eq_right np]

lemma low_gate (G : Ticket s)
    (C : Casting s (phasePlan u) (whisper e b) (pdata s u z ψ b))
    (R : Casting s (phasePlan u) (whisper e b) 0)
    (hu : u.uses s i) (hl : s.way.size i l < 10)
    (hk : u.pin → ψ .back = reading s u e) :
    low s u e (pdata s u z ψ) b (gate s i h l) = ψ h (i,b) (port s i h l) := by
  have hi := (used_iff.mp hu).1.1
  by_cases np : u.pin ∧ h = .back
  · rcases np with ⟨hp, rfl⟩
    rw [hk hp, reading, Way.liftPhi]
    dsimp only
    rw [G.port_gate hi]
    apply congrFun (C.gate_eq R (ten_fit hi hl) .back 0 ?_) 0
    rw [pdata, roll, ite_eq_left ⟨hp, rfl⟩]; rfl
  · rw [low, screen, C.at_gate G.toWalk hi hl, pdata_use np, ptrace, track_used hu]
    · rfl
    · cases h with
      | back => exact .inr (Bool.eq_false_iff.mpr fun hp => np ⟨hp, rfl⟩)
      | out => exact .inl rfl

def Mute (s : Site) (u : Cue) (T : ℝ) (ψ : Half → PBox) (b : Bool) : Prop :=
  ∀ i, u.uses s i → i.sib = b → ∀ j,
    EqOn (combine (s.inlet i) (ψ .back (i,j)) (ψ .out (i,j))) 0 ((s.inlet i).aperture T)

lemma Mute.port (m : Mute s u T ψ b) (G : Ticket s) (ht : Range Way.L T)
    (hu : u.uses s i) (he : i.sib = b) (hl : s.way.size i l < 10) (h j) :
    ψ h (i,j) (Light.port s i h l) = 0 := by
  have f := ten_fit (used_iff.mp hu).1.1 hl
  have lane := G.port_lane f h hl
  have k := m i hu he j ⟨G.port_overlap f h ht, h, lane⟩
  rw [combine, leg_eq (G.core i f.has) lane] at k
  cases h <;> exact k

lemma low_quiet (G : Ticket s) (ht : Range Way.L T)
    (C : ∀ j, Casting s (phasePlan u) (whisper e j) (pdata s u z ψ j))
    (hp : ¬u.pin) (he : Quiet s b e) (m : Mute s u T ψ b) :
    Quiet s b (low s u e (pdata s u z ψ)) := by
  intro c y i l on hw eq j
  obtain ⟨k, hn, ha⟩ := G.via_target (v := .phase) on hw
  rw [← cart_via on, low, screen, (C j).target_zero G.toWalk k ha]
  · rfl
  · rw [pdata_use (fun hh => hp hh.1), ptrace]
    apply track_dry
    have hl : s.way.size (i.reduce s.ticks) l < 10 := (G.size_reduce on.has l).trans_lt hn
    intro hu j
    exact funext fun _ => m.port G ht hu eq hl _ j
  · intro c' t q k' ha'
    have hz : e j (cart s q l t) = 0 := he _ _ _ _ k'.on (k'.aperture hn ha') eq j
    funext _
    exact neg_eq_zero.mpr hz

end

abbrev Booked (w : Theater) (r : Ask) (i : Hy UnitID) : Prop :=
  Ev (r.cue.uses w.site i)

variable {i : Hy UnitID}

lemma Booked.home (hi : Booked w r i) : Ev (w.site.home i) :=
  hi.mono fun h => (used_iff.mp h).1

section
variable {e : Hy (Duo PhaseFn)}

lemma Inbox.pipes {ψ : Hy PBox} (p : Inbox w r T e h ψ)
    (hi : Booked w r i) (b : Bool) : Piping w i T h (e b) (ψ (i,b)) :=
  p ⟨i,b⟩ hi

namespace Tent

variable (P : Tent w r)
include P

lemma first_phase (he : Slow w r e) : LivePhase w r e 0 :=
  ⟨P.toStudio, he, fun _ => Stamp.zero⟩

variable [FieldAPI]

lemma zero_read (he : Slow w r e)
    (hz : Ev (∀ x ∈ w.site.exterior, ∀ b, e b x = 0)) :
    Ev (reading w.site r.cue e = 0) := by
  filter_upwards [(P.first_phase he).casting, hz] with _ C hz
  funext q x
  rw [reading, Way.liftPhi, low, screen, (C q.2).all_zero rfl]
  · rfl
  · exact fun y hy _ => funext fun _ => neg_eq_zero.mpr (hz y hy _)

lemma phases_live {ψ : Hy (Half → PBox)} (ht : Range Way.L T)
    (he : Slow w r e)
    (hp : ∀ h : Half, (¬(r.pin ∧ h = .back)) → Inbox w r T e h (ψ h)) :
    LivePhase w r e (pdata w.site r.cue r.z ψ) := by
  refine ⟨P.toStudio, he, fun h => ?_⟩
  simp only [pdata, roll]
  by_cases pin : r.cue.pin ∧ h = .back
  · simp only [ite_eq_left pin]
    exact Stamp.zero
  simp only [ite_eq_right pin]
  refine Stamp.copy P.walk P.wind.ne P.wind.bias_nonneg (fun hp hh => pin ⟨hp, hh⟩) _ ?_
  intro i hi l f b θ
  exact P.taste_jet ht f ((hp h pin).pipes hi b) θ

variable [Bank.ZoomAPI]

lemma inbox (ht : Range Way.L T) (he : Slow w r e) :
    Inbox w r T e .back (reading w.site r.cue e) := fun q hq =>
  P.lift_pipes ht (Booked.home hq) (P.first_phase he).result
    ((P.first_phase he).reads.mono fun k => k q.bit)

lemma back_pe {ψ : Hy PBox} (ht : Range Way.L T) (he : Slow w r e)
    (hb : ¬r.pin → Inbox w r T e .back ψ)
    (hk : r.pin → Ev ((ψ : PBox) = reading w.site r.cue e))
    (hi : Booked w r i) (b : Bool) :
    Ev (PE w.site i T .back (e b) (ψ (i,b))) := by
  by_cases pin : r.pin
  · filter_upwards [((P.inbox ht he).pipes hi b).to_pe, hk pin] with _ k he
    rwa [he]
  · exact ((hb pin).pipes hi b).to_pe

lemma phase [TramLite] {ψb ψo : Hy PBox} (ht : Range Way.L T)
    (he : Slow w r e) (hb : ¬r.pin → Inbox w r T e .back ψb)
    (hk : r.pin → Ev ((ψb : PBox) = reading w.site r.cue e))
    (ho : Inbox w r T e .out ψo) :
    PhaseReply w r T e ψb ψo ((hand w.site r.cue r.z).phase e ψb ψo) := by
  let ψ : Hy (Half → PBox) := pairBox ψb ψo
  have L : LivePhase w r e (pdata w.site r.cue r.z ψ) := by
    apply P.phases_live ht he
    intro h np
    cases h with
    | back => exact hb (fun hp => np ⟨hp, rfl⟩)
    | out => exact ho
  refine ⟨L.result, L.solves, ?_, ?_⟩
  · have hk' : Ev (r.pin → ψ .back = reading w.site r.cue e) :=
      eventually_all.mpr hk
    rintro ⟨i,b⟩ (hi : Booked w r i)
    filter_upwards [P.cut, hi, L.reads, P.back_pe ht he hb hk hi b, (ho.pipes hi b).to_pe,
      L.casting, (P.first_phase he).casting, hk'] with _ G hi L bpe ope C R hk
    refine G.edge_phase (used_iff.mp hi).1.1 ht (L b) (fun h => ψ h (i,b)) ?_ ?_
    · intro h; cases h with
        | back => exact bpe
        | out => exact ope
    · exact fun _ _ hl => low_gate G.toTicket (C b) (R b) hi hl hk
  · intro b pin he hq
    have m : Ev (Mute w.site r.cue T ψ b) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_imp.mpr fun eq =>
        eventually_all.mpr fun j => hq ⟨i,j⟩ hi eq
    filter_upwards [P.cut, L.casting, he, m] with _ G C he m using
      low_quiet G.toTicket ht C pin he m

end Tent
end

/-! ## Waves -/

lemma tones_zero : tones 0 = 0 := funext fun _ => sound_zero

variable {F brim : Hy (Duo WaveFn)} {n : ℕ} {B : Hy WBox}

lemma Driven.plays (p : Driven w r T n F h B) (hi : Booked w r i) (b : Bool) :
    Player w i T n h (F b) (B (i,b)) :=
  p ⟨i,b⟩ hi

lemma Send.driven (p : Send w r T n B) : Driven w r T n 0 .out B :=
  fun q hq => Player.of_free (p q hq)

namespace Tent

variable [FieldAPI] (P : Tent w r)
include P

lemma flicker (ht : Range Way.L T) (p : Driven w r T n F .out B) :
    Flicker w r .out n (wtrace w.site r.cue r.z B) := by
  refine Flicker.copy P.walk _ ?_ ?_ ?_
  · exact Stamp.copy P.walk P.wind.ne P.wind.bias_nonneg (by simp) _
      (fun _ hi _ f b => P.catch_jet ht f (p.plays hi b).foil .out)
  · exact fun _ hδ _ hi _ f hd b => P.catch_narrow ht f (p.plays hi b).foil .out hδ hd
  · exact fun _ hi _ f b => P.catch_music ht f (p.plays hi b).foil .out

variable {out : Hy Strip}

lemma waves_live (hF : Wave w r n F) (hb : Wave w r n brim)
    (ho : Flicker w r .out n out) :
    LiveWave w r true n (tones F) (wdata w.site r.cue brim out) := by
  refine ⟨P.toStudio, fun _ => rfl, sound_wave hF, ?_⟩
  intro h
  cases h with
  | back => exact P.brim_flicker hb
  | out => exact ho

lemma flow (hF : Wave w r n F) (hb : Wave w r n brim) (ho : Flicker w r .out n out) :
    Flow w r n F (reel w.site r.cue F brim out) :=
  ⟨(P.waves_live hF hb ho).result,
    (P.waves_live hF hb ho).solves hF (Ev.of_forall fun _ => rfl)⟩

lemma launch_zero : Ev (launching w.site r.cue 0 0 = 0) := by
  filter_upwards [(P.waves_live (n := 0) zero_wave zero_wave .zero).casting] with _ C
  funext q
  rw [launching, reel, screen, (C q.2).all_zero, fetch_zero]
  · rfl
  · funext i h
    cases h <;> rfl
  · rw [tones_zero]
    exact fun _ _ _ => rfl

variable [Bank.ZoomAPI]

lemma launch (ht : Range Way.L T) (hF : Wave w r n F) (hb : Wave w r n brim) :
    Driven w r T n F .back (launching w.site r.cue F brim) :=
  fun q hq => P.fetch_plays ht (Booked.home hq) (P.flow hF hb .zero) q.bit

variable [TramLite]

lemma drive (ht : Range Way.L T) (hF : Wave w r n F) (hb : Wave w r n brim)
    (p : Driven w r T n F .out B) :
    WaveReply w r T n F brim (launching w.site r.cue F brim + B)
      ((hand w.site r.cue r.z).drive F brim B) := by
  have L := P.waves_live hF hb (P.flicker ht p)
  have W := P.flow hF hb (P.flicker ht p)
  refine ⟨W.wave, W.solve, ?_, L.launch hb (.of_forall fun _ _ => rfl)⟩
  rintro ⟨i,b⟩ (hi : Booked w r i)
  have A := P.launch ht hF hb
  filter_upwards [P.cut, hi, L.casting, (P.waves_live hF hb .zero).casting,
    W.sounds, (A.plays hi b).side, (p.plays hi b).side] with _ G hi C R W a d
  have has := (used_iff.mp hi).1.1
  refine G.edge_swap has ht (W b) a d ?_ ?_
  · intro l hl θ
    exact ((C b).gate_eq (R b) (ten_fit has hl) .back θ rfl).trans
      (G.receives_fetch has _ l hl θ)
  · intro l hl θ
    refine ((C b).at_gate G.toWalk has hl .out (.inl rfl) _).trans ?_
    rw [wdata, roll, sides, wtrace, track_used hi]
    rfl

lemma serve (ht : Range Way.L T) (p : Send w r T n B) :
    WaveReply w r T n 0 0 B ((hand w.site r.cue r.z).serve B) := by
  have v := P.drive ht zero_wave zero_wave p.driven
  refine ⟨v.wave, v.solve, ?_, v.launch⟩
  intro q hq
  filter_upwards [v.edge q hq, P.launch_zero] with _ k e
  rw [e, zero_add] at k
  exact k

end Tent

/-! ## Radiation

Identify the homogeneous wave reply as showing of a flash. Use pressure in
each booked slot, **and in each echo** by rotating this relation, to obtain
the cross intensity at the outgoing gate. Then propagate.
-/

def encore (s : Site) (u : Cue) (z : ℂ) (B : WBox) (b : Bool) : Flash :=
  ⟨wavePlan u true, wdata s u 0 (wtrace s u z B) b⟩

lemma serve_show (s : Site) (u : Cue) (z : ℂ) (B : WBox) :
    (hand s u z).serve B = fun b => (encore s u z B b).showing s := by
  change reel _ _ 0 0 _ = _
  rw [reel, tones_zero]
  rfl

abbrev DBox := Multi UnitID Density

def Chorus (s : Site) (c : Bool) (z : ℂ) (Z : DBox) : Prop :=
  ∀ i, s.has i → i.origin = c → ∀ b m,
    Z (i,b) m = rotate (z ^ i.epoch s.ticks) (fun a => Z (i.reduce s.ticks, a) m) b

lemma Cross.blend {s : Site} {c : Bool} {y : V 4} {v w w' : Song} {d d' : ℝ}
    (h : Cross s c y v w d) (k : Cross s c y v w' d')
    (cw : Continuous w) (cw' : Continuous w') (a b : ℝ) :
    Cross s c y v (fun θ => a • w θ - b • w' θ) (a * d - b * d') := by
  have e : note s c y (fun θ => a • w θ - b • w' θ) =
      a • note s c y w - b • note s c y w' := by
    rw [← note_smul, ← note_smul]
    unfold note
    rw [← map_sub]
    exact congrArg _ (harmon_sub (cw.const_smul a) (cw'.const_smul b) 1)
  constructor <;> rw [e]
  · exact (h.lor.real_smul _).sub (k.lor.real_smul _)
  · rw [sub_eq_add_neg, ← neg_smul, intensity_add_right, intensity_smul_right,
      intensity_smul_right, h.press, k.press]
    ring

def Audible (q : Inlet) (T : ℝ) (v : WaveFn) : Prop :=
  ∀ x ∈ q.overlap T, Continuous (fun θ => v (x, θ))

structure Show (s : Site) (u : Cue) (z : ℂ) (d : Gain) (T : ℝ) (Z : DBox) (B : WBox) :
    Prop extends Ticket s where
  range : Range Way.L T
  pin : u.pin
  chorus : Chorus s u.side z Z
  slot : ∀ i, u.uses s i → ∀ b,
    Audible (s.inlet i) T (s.seed d i) ∧ Audible (s.inlet i) T (B (i,b)) ∧
    Pressure (s.inlet i) T (s.seed d i) (Z (i,b)) (B (i,b))
  light : (pilot s d).Active s
  starts : (pilot s d).Starts s
  active (b) : (encore s u z B b).Active s
  thin (b) : Thin s 10 ((encore s u z B b).showing s)

namespace Show

variable {s : Site} {u : Cue} {z : ℂ} {d : Gain} {Z : DBox} {B : WBox}
variable (P : Show s u z d T Z B) {i : UnitID} {l : Label} {t : ℝ}
include P

lemma tight {c y} (on : s.way.On c i l y) (he : putAt c y ∈ s.exterior)
    (hn : s.way.size i l < 10) (ha : i.age (y 0) < 1.5 * s.H i) :
    Clear s (viaLeg s c i l y) l (y 0) :=
  P.via on he (hn.trans (by norm_num)) (by linarith only [ha, P.large on.has])

lemma support_leg {p} (h : Clear s p l t) {b θ}
    (hn : (encore s u z B b).showing s (cart s p l t, θ) ≠ 0) :
    s.way.Out p.c p.i l t ∧ p.c = u.side := by
  have ne : (encore s u z B b).start p.i p.h l θ ≠ 0 := by
    intro e
    apply hn
    rw [Flash.showing, (P.active b).painted h, (P.active b).dry h _ e (fun _ _ _ => rfl),
      smul_zero]
  cases e : p.h <;> rw [e] at ne
  case back => exact (ne rfl).elim
  have used : u.uses s (p.i.reduce s.ticks) := by
    by_contra n
    apply ne
    change wtrace s u z B b p.i l θ = 0
    rw [wtrace, track_no n]; rfl
  exact ⟨h.out e, (h.out e).1.trans ((used_iff.mp used).2 P.pin)⟩

lemma reduced (hi : s.has i) (e : i.origin = u.side) :
    u.uses s (i.reduce s.ticks) :=
  used_iff.mpr ⟨⟨hi, i.reduce_home P.ticks_pos⟩, fun _ => e⟩

local notation "j" => i.reduce s.ticks

lemma slot_copy (hi : s.has i) (e : i.origin = u.side) (b) :
    Audible (s.inlet i) T (s.seed d i) ∧ Audible (s.inlet i) T (B (j,b)) ∧
    Pressure (s.inlet i) T (s.seed d i) (Z (j,b)) (B (j,b)) := by
  have hj : s.has j := hi
  have eq := (P.echo_lamp _ hj (i.epoch s.ticks)).1
  have eq' := P.seed_repeat hj d (i.epoch s.ticks)
  rw [UnitID.shift_reduce] at eq eq'
  rw [eq, eq']
  exact P.slot _ (P.reduced hi e) b

lemma catch_copy (f : Fits s i l) (v : WaveFn) :
    catchWave s j .out v l = catchWave s i .out v l := by
  have k := P.catch_repeat (P.fits_reduce f) (i.epoch s.ticks) .out v
  rwa [UnitID.shift_reduce, eq_comm] at k

variable [Bank.ZoomAPI]

local notation "Y" => place s (here i Half.out) l (s.way.seam i Half.out)
local notation "V₀" => Flash.start (pilot s d) i Half.out l

lemma launch (hi : s.has i) (e : i.origin = u.side) (hl : s.way.size i l < 10) (b) :
    Continuous (catchWave s j .out (B (j,b)) l) ∧
    Cross s i.origin Y V₀ (catchWave s j .out (B (j,b)) l)
      (s.way.ζ i ^ 2 * Z (j,b) (s.way.zoomLabel i l)) := by
  have f := ten_fit hi hl
  have hx := P.port_overlap f .out P.range
  obtain ⟨cs, cb, h⟩ := P.slot_copy hi e b
  rw [P.catch_copy f]
  constructor
  · exact continuous_const.matrix_mulVec (cb _ hx)
  · exact P.cross f (cs _ hx) (cb _ hx) (h _ hx _ (P.port_on f _) hl)

lemma send (hi : s.has i) (e : i.origin = u.side) (hl : s.way.size i l < 10) (b) :
    Cross s i.origin Y V₀ ((encore s u z B b).start i .out l)
      (s.way.ζ i ^ 2 * Z (i,b) (s.way.zoomLabel i l)) := by
  change Cross _ _ _ _ (wtrace s u z B b i l) _
  rw [wtrace, track_yes (P.reduced hi e), P.chorus i hi e]
  simp only [rotate, smul_eq_mul]
  rw [mul_sub, mul_left_comm (s.way.ζ i ^ 2), mul_left_comm (s.way.ζ i ^ 2)]
  have L := P.launch hi e hl
  exact (L false).2.blend (L true).2 (L false).1 (L true).1 _ _

lemma radiates [Reduced.PolarAPI] [Bank.API] [TTAPI] :
    Radiates s u.side d Z ((hand s u z).serve B) := by
  rw [serve_show]
  constructor
  · rintro b ⟨x, θ⟩ (hx : x ∈ _) hv
    have hm : x ∈ s.beam 10 := by_contra fun h => hv (P.thin b x hx h θ)
    obtain ⟨-, c, y, i, l, on, rfl, hn, ha⟩ := hm
    rw [← cart_via on] at hv
    obtain ⟨out, e⟩ := P.support_leg (P.tight on hx hn ha) hv
    change c = u.side at e
    subst c
    exact ⟨_, _, _, rfl, on, out, hn⟩
  · intro b y i l he on ho hn ha
    have h := P.tight on he hn ha
    have eq : viaLeg s u.side i l y = here i .out := by
      rw [viaLeg, wayHalf, ite_eq_left ho, ho.1]; rfl
    rw [eq] at h
    have c := cart_via on
    have m : place s (viaLeg s u.side i l y) l (y 0) = y := on.eq
    rw [eq] at c m
    have k := P.light.cross_out (P.active b) P.toGlazed P.starts h hn
      (P.send on.has ho.1.symm hn b)
    rw [c, m, ← ho.1] at k
    exact ⟨k.lor, k.press.trans (by ring)⟩

end Show

variable {d : Hy Gain} {Z : Hy DBox}

lemma Foil.audible {v : Hy WaveFn} (h : Foil w i T n v) :
    Ev (Audible (w.site.inlet i) T v) := by
  obtain ⟨_, m⟩ := h.music
  exact m.mono fun m x hx => (m x hx).trig.continuous

variable [FieldAPI] [Bank.ZoomAPI]

lemma Tent.showcase (P : Tent w r) (L : Primed w d) (hp : r.pin) (ht : Range Way.L T)
    (h : Send w r T 1 B) (he : EmitsAt w r T d Z B)
    (hz : Ev (Chorus w.site r.side r.z Z)) :
    Ev (Show w.site r.cue r.z d T Z B) := by
  have slot : Ev (∀ i, r.cue.uses w.site i → ∀ b,
      Audible (w.site.inlet i) T (w.site.seed d i) ∧ Audible (w.site.inlet i) T (B (i,b)) ∧
      Pressure (w.site.inlet i) T (w.site.seed d i) (Z (i,b)) (B (i,b))) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => eventually_all.mpr fun b => ?_
    have k := L.sharp i ((Booked.home hi).mono fun a => a.1)
    exact (seed_foil ht k).audible.and ((h.driven.plays hi b).foil.audible.and (he.2 ⟨i,b⟩ hi))
  have W := P.waves_live zero_wave zero_wave (P.flicker ht h.driven)
  filter_upwards [P.cut, hz, slot, L.active, L.starts, W.casting, thin W.result (show (0:ℝ)<10 by norm_num)]
    with _ G hz slot a b c t
  rw [tones_zero] at c t
  exact ⟨G.toTicket, ht, hp, hz, slot, a, b, fun j => ⟨c j, rfl⟩, t⟩

lemma Primed.leading [TramLite] [Reduced.PolarAPI] [Bank.API] [TTAPI] (P : Primed w d) :
    Leading w d where
  wave := P.flow.wave
  solve := P.flow.solve.mono fun h x hx => (h false x hx).trans (neg_zero)
  edge := P.edge
  circular := by
    filter_upwards [P.cut, P.active, P.starts] with _ G a k
    constructor
    · rintro x ⟨c, y, hy, rfl⟩
      exact (a.glow G.toGlazed k (c := c) hy.1).mono
    · exact fun c _ hy _ => (a.glow G.toGlazed k (c := c) hy).circle
  lorenz := by
    filter_upwards [P.cut, P.active, P.starts] with _ G a k
    intro x hx
    obtain ⟨c, y, hy, rfl⟩ := id hx
    exact (a.glow G.toGlazed k (c := c) hy.1).cart G.toGlazed hy.1 hx

end

/-!
# Synchronizing the leading exterior wave

Under inheritance of a sibling, playback with no input on other packets
returns exactly the earlier sibling wave. Use the patches to compare
geometry for all relevant ages. Note the *total* equality we get:
the same value even if a point outside the joint working region
(e.g. a point in a tile belonging to a newly introduced packet).

See the rebasing argument around PRS III.
-/

section

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Ultra Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- On clear stretches we see the true phase. -/
def Uncut (s : Site) : Prop :=
  ∀ p l t, Clear s p l t → s.carrier (cart s p l t) = s.way.phase p.c (place s p l t)

/-- Directional paired geometry for a sibling. -/
structure Along (s v : Site) (b : Bool) : Prop where
  left : Walk s
  right : Walk v
  uncut : Uncut s
  uncut' : Uncut v
  wait (i : UnitID) : i.sib = b → s.has i → s.wait i = v.wait i
  patch {i : UnitID} : i.sib = b → s.has i → s.way.Patch v.way i (8 * s.H i)
  germ {i : UnitID} : i.sib = b → s.has i → ∀ x ∈ s.way.range i (8 * s.H i), s.T =ᶠ[𝓝 x] v.T

variable {s v : Site} {b : Bool} {i : UnitID} {p : Leg} {l : Label} {t : ℝ}

namespace Along
variable (A : Along s v b)
include A

lemma has (e : i.sib = b) (hi : s.has i) : v.has i :=
  (A.patch e hi).has'

lemma H (e : i.sib = b) (hi : s.has i) : s.H i = v.H i := by
  simp only [Site.H, A.wait i e hi]

lemma fits (e : i.sib = b) (f : Fits s i l) : Fits v i l :=
  ⟨A.has e f.has, by rw [← (A.patch e f.has).size]; exact f.size⟩

lemma short (k : Clear s p l t) : p.i.age t ≤ 8 * s.H p.i := by
  linarith only [k.age, A.left.large k.has]

lemma place_eq (e : p.i.sib = b) (k : Clear s p l t) : place s p l t = place v p l t :=
  (A.patch e k.has).place (Way.size_le k.small) k.after.le (A.short k)

lemma cart_eq (e : p.i.sib = b) (k : Clear s p l t) : cart s p l t = cart v p l t :=
  congrArg (putAt p.c) (A.place_eq e k)

lemma clear (e : p.i.sib = b) (k : Clear s p l t) : Clear v p l t := by
  have P := A.patch e k.has
  refine ⟨P.pass.mp k.toPass, ?_, ?_, (A.fits e k.fits).size, ?_⟩
  · rw [← A.place_eq e k]
    exact (P.exterior k.on (A.short k)).mp k.ext
  · classical
    simp only [wayHalf, ← P.out k.small]
    exact k.leg
  · rw [← A.H e k.has]
    exact k.age

lemma meet_eq (e : p.i.sib = b) (f : Fits s p.i l) (u : Cue) :
    meet s u p l = meet v u p l :=
  (A.patch e f.has).reach (Way.size_le f.small) _ _ (Walk.mouth_sleeve u p.c)

lemma born_eq (e : p.i.sib = b) (f : Fits s p.i l) (a : Plan) :
    born s a p l = born v a p l := by
  rw [born, born, (A.patch e f.has).seam, A.meet_eq e f]

lemma taper_eq (e : p.i.sib = b) (k : Clear s p l t) :
    taper s .wave p l t = taper v .wave p l t := by
  simp only [taper, fade, (A.patch e k.has).size, A.wait _ e k.has]

lemma carrier_eq (e : p.i.sib = b) (k : Clear s p l t) :
    s.carrier (cart s p l t) = v.carrier (cart s p l t) := by
  rw [A.uncut _ _ _ k, A.cart_eq e k, A.uncut' _ _ _ (A.clear e k), ← A.place_eq e k]
  exact (A.patch e k.has).phase k.on (A.short k)

lemma carrier_germ (e : p.i.sib = b) (k : Clear s p l t) :
    s.carrier =ᶠ[𝓝 (cart s p l t)] v.carrier := by
  apply Eventually.filter_mono ((isOpenMap_putAt p.c).nhds_le (place s p l t))
  apply eventually_map.mpr
  filter_upwards [A.left.near_clear k] with y ⟨k, he⟩
  rw [← he]
  exact A.carrier_eq e k

lemma transport [Bank.API] (e : p.i.sib = b) (k : Clear s p l t) (w : Fabric) :
    s.transport w (cart s p l t) = v.transport w (cart s p l t) := by
  let c := chart (cart s p l t)
  let y := getAt c (cart s p l t)
  have he : putAt c y = cart s p l t := chart_put (putAt_ne _ _)
  have r := k.toPass.in_range (A.short k)
  have hp : s.mint.par c y = v.mint.par c y := by
    apply Bank.par_local
    · rw [he]; exact (A.patch e k.has).germ _ r
    · rw [he]; exact A.germ e k.has _ r
  have hc : s.carrier ∘ putAt c =ᶠ[𝓝 y] v.carrier ∘ putAt c :=
    (A.carrier_germ e k).comp_tendsto (he ▸ (contDiff_putAt c).continuous.continuousAt)
  simp only [Site.transport, project, Bank.Mint.localOp]
  rw [hp, jCov_congr hc]

variable [Bank.API] {a : Plan} {d d' : Start}

/-- Because of transport invariance the two algorithms can be
compared simply by playing both on the first geometry. -/
lemma signal (C : Casting s a 0 d) (C' : Casting v a 0 d') (hw : a.voice = .wave)
    (e : p.i.sib = b) (k : Clear s p l t) (θ : ℝ) :
    Signal (line s a.voice p l) (raw v a 0 d' p l θ) 0 t := by
  let w := fun x => clearPane v a 0 d' p (x, θ)
  have h := A.clear e k
  have sm : ContDiffAt ℝ ∞ w (cart s p l t) := (A.cart_eq e k).symm ▸ C'.sm h θ
  have ok : test s a.voice w (cart s p l t) = 0 := by
    have kv := C'.test_pane h θ
    rw [hw] at kv ⊢
    rw [test, A.transport e k, A.cart_eq e k]
    exact kv
  refine ((C.play k _ w sm _).mpr ok).congr ?_
  filter_upwards [(C.road_open p l).mem_nhds k] with r k
  rw [trace, A.cart_eq e k]
  exact (C'.pane _ _ _ (A.clear e k) θ).symm

lemma raw_eq (C : Casting s a 0 d) (C' : Casting v a 0 d') (hw : a.voice = .wave)
    (hd : ∀ i k l, i.sib = b → Fits s i l → d i k l = d' i k l)
    (k : Clear s p l t) (θ : ℝ) :
    p.i.sib = b → raw s a 0 d p l θ t = raw v a 0 d' p l θ t := by
  refine C.walk a (P := fun p t => p.i.sib = b →
    raw s a 0 d p l θ t = raw v a 0 d' p l θ t) ?_ ?_ ?_ k
  · intro i h f e
    rw [C.start_here f, A.born_eq e f, C'.start_here (A.fits (i := i) e f), hd i _ _ e f]
  · intro i f hm e
    rw [C.handoff f, hm e, A.meet_eq e f,
      A.meet_eq (p := here i .back) e f, C'.handoff (A.fits (i := i) e f)]
  · intro p t k hb e
    exact (C.net a.voice p l).unique (f := fun _ => 0) (C.born_clear k a) k
      (fun _ h => C.signal (C.reach k a h) θ)
      (fun _ h => A.signal C C' hw e (C.reach k a h) θ) (hb e)

lemma paint_eq_ne (C : Casting s a 0 d) (C' : Casting v a 0 d') (hw : a.voice = .wave)
    (hd : ∀ i k l, i.sib = b → Fits s i l → d i k l = d' i k l)
    (hz : ∀ i, s.has i → i.sib ≠ b → d i = 0)
    {x θ} (h : paint s a 0 d (x, θ) ≠ 0) :
    paint s a 0 d (x, θ) = paint v a 0 d' (x, θ) := by
  obtain ⟨p, l, t, k, rfl, _, h⟩ := paint_of_ne_zero h
  have e : p.i.sib = b := by
    by_contra e
    exact h (C.dry k θ (by rw [hz _ k.has e]; rfl) (fun _ _ _ => rfl))
  rw [C.painted k, A.cart_eq e k, C'.painted (A.clear e k),
    A.raw_eq C C' hw hd k θ e, hw, A.taper_eq e k]

lemma paint_eq (A' : Along v s b)
    (C : Casting s a 0 d) (C' : Casting v a 0 d') (hw : a.voice = .wave)
    (hd : ∀ i k l, i.sib = b → Fits s i l → d i k l = d' i k l)
    (hz : ∀ i, s.has i → i.sib ≠ b → d i = 0)
    (hz' : ∀ i, v.has i → i.sib ≠ b → d' i = 0) :
    paint s a 0 d = paint v a 0 d' := by
  funext ⟨x, θ⟩
  by_cases h : paint s a 0 d (x, θ) = 0
  · by_cases h' : paint v a 0 d' (x, θ) = 0
    · exact h.trans h'.symm
    · exact (A'.paint_eq_ne C' C hw (fun _ _ _ e f =>
        (hd _ _ _ e (A'.fits e f)).symm) hz' h').symm
  · exact A.paint_eq_ne C C' hw hd hz h

end Along

theorem along_inherits [Way.API] {w a : Theater} (ow : w.Online) (oa : a.Online)
    (h : w.Inherits a b)
    (gw : Ev (Walk w.site)) (ga : Ev (Walk a.site))
    (uw : Ev (Uncut w.site)) (ua : Ev (Uncut a.site)) :
    Ev (Along w.site a.site b ∧ Along a.site w.site b) := by
  filter_upwards [gw, ga, uw, ua, h.inheritRows, h.height, h.patches ow oa]
    with _ gw ga uw ua cp ht pa
  have active {i : UnitID} (e : i.sib = b) (hi : w.site.has i) : a.site.has i := by
    rwa [Site.has, e, ← ht, ← e]
  refine ⟨⟨gw, ga, uw, ua, fun i e hi => cp.wait i (active e hi),
    fun e hi => (pa _ (active e hi)).1, fun e hi => cp.germ _ (active e hi)⟩,
    ⟨ga, gw, ua, uw, fun i _ hi => (cp.wait i hi).symm, ?_, ?_⟩⟩
  · intro i _ hi
    rw [Site.H, ← cp.wait _ hi]
    exact (pa i hi).2
  · intro i _ hi x hx
    refine (cp.germ i hi x ?_).symm
    rwa [(pa i hi).1.range, Site.H, cp.wait i hi]

lemma Along.link (A : Along s v b) {h : Half} (e : i.sib = b) (k : Clear s (here i h) l t) :
    let X := s.way.zoom i (place s (here i h) l t)
    s.way.link i X = v.way.link i X := by
  have P := A.patch (i := i) e k.has
  have r := (P.germ _ (k.toPass.in_range (A.short k))).self_of_nhds
  dsimp only
  rw [Way.link, Way.link, Way.H, Way.H, P.basis, ← P.blow,
    A.left.blow_zoom (i := i) k.has, House.outL, House.outL]
  exact congrArg (fun x => v.way.H i * House.coatMat _ x) r

open Games

lemma seed_off (s : Site) (e : i.sib ≠ b) : seedStart s (Gain.tip b) i = 0 := by
  have z : (s.lamp i).strength (Gain.tip b) = 0 :=
    mul_eq_zero_of_left (Pi.single_eq_of_ne e _) _
  funext h l θ
  change catchWave s i h (s.seed _ i) l θ = 0
  rw [catchWave, Site.seed, Through.Lamp.seed_eq, z, zero_smul, Pi.zero_apply, Matrix.mulVec_zero]

lemma Along.synchronize [Bank.API] (A : Along s v b) (A' : Along v s b)
    (cp : ∀ i, v.has i → s.inlet i = v.inlet i ∧ s.lamp i = v.lamp i)
    (C : Casting s seedPlan 0 (seedStart s (Gain.tip b)))
    (C' : Casting v seedPlan 0 (seedStart v (Gain.tip b))) :
    s.lantern (Gain.tip b) = v.lantern (Gain.tip b) := by
  refine A.paint_eq A' C C' rfl ?_ (fun _ _ => seed_off _) (fun _ _ => seed_off _)
  intro i h l e f
  have k := C.seam f h
  have P := A.patch e f.has
  have p : port s i h l = port v i h l := by
    rw [port, port, A.place_eq e k, P.seam, P.zoom]
  have c := cp i (A.has e f.has)
  funext θ
  change catchWave s i h (s.seed _ i) l θ = catchWave v i h (v.seed _ i) l θ
  rw [catchWave, catchWave, Site.seed, Site.seed, c.1, c.2, ← p, port, A.link e k]

end

/-!
# Transport solver: verification in the theater
-/

section

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn Limited)
open Optic Stab.Laser.Polar.Reef Games
open Ultra Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {w : Theater} {r : Ask} {d : Hy Gain}

/-! ## Geometry -/

lemma Walk.domain {s : Site} (G : Walk s) : s.mint.Domain :=
  ⟨G.regular.cd_g, G.regular.cd_T, G.toGood.cart, fun b _ h =>
    G.sliced b (h.trans (by norm_num))⟩

lemma strolling [FocusAPI] (hw : w.Online) : Ev (Walk w.site) := by
  have large : Ev (∀ i, w.site.has i → 10 ≤ w.site.H i) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
      (hw.climate.H_huge hi 10 (.const _)).mono fun h => h.le
  have covers : Ev (∀ i, w.site.has i → w.site.way.Covers i (w.site.H i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
      hw.climate.rig.covers hi (hw.climate.H_huge hi)
  filter_upwards [hw.climate.rig.good, hw.climate.regular, covers, large, hw.climate.tent,
    FocusAPI.focused hw] with _ G reg cov lg ten V
  refine ⟨G, reg, cov _, lg _, ?_, fun hy => V.exterior_iff hy, V.open_window ..,
    fun ha _ _ hy => V.window_iff ha hy⟩
  by_cases k : ∃ i, w.site.has i
  · obtain ⟨i, hi⟩ := k
    exact ⟨_, fun j hj => ten j i hj hi⟩
  · exact ⟨0, fun i hi => (k ⟨i, hi⟩).elim⟩

lemma uncut [FocusAPI] (hw : w.Online) : Ev (Uncut w.site) :=
  (FocusAPI.focused hw).mono fun V _ _ _ h => (V.carrier_eq h.field h.surround).self_of_nhds

lemma screening [HeatAPI] [FocusAPI] [Stage.Setup] (hw : w.Online) : Ev (Cut w.site) := by
  have core : Ev (∀ i, w.site.has i → (w.site.inlet i).Core) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => (Stage.Setup.core hw hi).core
  have g := strolling hw
  filter_upwards [g, (HeatAPI.lit hw g).2.2, FocusAPI.focused hw, core, Stage.Setup.echo hw]
    with _ G A V c e
  exact {
    toWalk := G
    toRayAligned := A
    domain := G.domain
    smooth := fun _ hx => V.carrier_cd hx
    k := fun h => V.carrier_grad h.field h.surround h.on
    core := c
    echo_lamp := e
    zoomD := fun h hx _ hp =>
      V.zoom_D h.has h.overlap ((w.site.inlet _).lane_mono _ (by norm_num) hx) hp
    zoomW := fun h hx _ _ hp =>
      V.zoom_W h.has h.overlap ((w.site.inlet _).lane_mono _ (by norm_num) hx) hp
  }

lemma studio [HeatAPI] [FocusAPI] (hw : w.Online) (hr : Wind w r) :
    Studio w r := by
  have g := strolling hw
  obtain ⟨lit, loops, -⟩ := HeatAPI.lit hw g
  exact ⟨lit, g, loops, (FocusAPI.focused hw).mono (fun V => V.brim_exterior _), hw.climate, hr⟩

section
/-! ## The cost of zooming -/

variable [HeatAPI] [FocusAPI] [Stage.Setup]

variable {i : Hy UnitID} {x : Hy (V 4)}

section
variable (hw : w.Online) (k : Ev (Seat w.site i x))
include hw k

lemma compact_zoom : Ev (‖(x : V 4)‖ < 1) := by
  filter_upwards [screening hw, k] with _ G k using G.norm k

lemma low_zoom : Ev (rad (sp (w.site.way.blow i x)) ≤ 0.14) := by
  filter_upwards [screening hw, k] with _ G k using (G.low k).le.trans (by norm_num)

lemma ext_zoom : Ev (w.site.way.here i x ∈ w.site.exterior) := by
  filter_upwards [screening hw, k] with _ G k using G.here_exterior k

lemma scale_zoom [FieldAPI] (hr : Wind w r) (hi : Ev (w.site.home i)) :
    w.site.weight r.z (w.site.way.here i x) ≲[w.scale.sub] 1 := by
  refine (hr.weight_tile (low_zoom hw k) ?_).1
  filter_upwards [screening hw, FocusAPI.focused hw, k, hi] with _ G V k hi
  exact (V.diamond_home k.has le_rfl (G.receives k).1).mp hi

lemma blow_tame :
    Polar.TameAt (Budget.level 1) (fun z => w.site.way.blow i z - w.site.way.event i) x :=
  (hw.climate.rig.fare (k.mono fun h => h.has)).blow
    (.of_le (.of_forall (norm_nonneg _)) ((compact_zoom hw k).mono fun h => h.le))

lemma slide_zoom : Slide w.scale.sub (w.site.way.blow i) x := by
  simpa only [sub_add_cancel] using
    (Slide.of_jet ((blow_tame hw k).mono_budget w.toLoc.level_le_sub)).add
      (.const (w.site.way.event i))

lemma zoom_tame :
    Polar.TameAt w.scale.sub (w.site.way.zoom i) (w.site.way.blow i x) :=
  ((hw.climate.rig.fare (k.mono fun h => h.has)).zoom (blow_tame hw k).val).mono_budget
    w.toLoc.level_le_sub

end

variable [Bank.SpotAPI] [FieldAPI]

lemma performing (hw : w.Online) (hr : Wind w r) : Tent w r where
  toStudio := studio hw hr
  cut := screening hw
  port_slide {i l} f h := by
    let t : Hy ℝ := w.site.way.seam i h
    have hh : Ev (Clear w.site (here i h) l t) := by
      filter_upwards [strolling hw, f] with _ G f using G.seam f h
    have k : Ev (Seat w.site i (port w.site i h l)) := by
      filter_upwards [screening hw, f] with _ G f using G.port_seat f h
    refine ((Slide.id.pair (.const t)).thenDo ((studio hw hr).place_slide hh)).thenDo
      (Slide.of_jet ((zoom_tame hw k).congr_point ?_))
    filter_upwards [screening hw, f] with _ G f using G.port_place f.has h _
  unhook k := ((Bank.SpotAPI.seat hw (k.mono fun h => h.has)).linkInv (compact_zoom hw k)).mono_budget
    w.toLoc.level_le_sub
  liftP hp _ _ hi k b := (slide_zoom hw k).pre <|
    ((cj_put (low_zoom hw k)).mp (hp.jets b _ (ext_zoom hw k))).mono (scale_zoom hw k hr hi)
  liftW hp _ z hi k b := by
    have id : Slide w.scale.sub (fun z : V 4 × ℝ => z) z := .id
    have s := Bank.SpotAPI.seat hw (k.mono fun h => h.has)
    have j := (cjfast_put (low_zoom hw k)).mp (hp.jets b _ z.2 (ext_zoom hw k))
    exact mv_jet (id.fst.pre ((s.link (compact_zoom hw k)).mono_budget w.toLoc.level_le_sub))
      (((id.fst.thenDo (slide_zoom hw k)).pair id.snd).pre (j.mono (scale_zoom hw k hr hi)))

end

/-! ## The phase bill in proper units -/

section

private lemma symbol_bil (a : Mat 4 4) (v : V 4) : symb a v = bil a v v := by
  simp only [symb, boxJet, bil, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

private lemma ratio_scale (a : Mat 4 4) (v : V 4) (l : LC SymIx ℝ) (k D : ℝ)
    (hk : k ≠ 0) (hd : D ≠ 0) :
    symb a (k • v) / l.tc (k • v) =
      k * ((D * l.tc v)⁻¹ * (D * symb a v)) := by
  rw [symbol_bil, symbol_bil, bil_smul_left, bil_smul_right, tc_scale]
  by_cases h : l.tc v = 0
  · simp [h]
  field_simp

variable [Bank.API] {s : Site} {i : UnitID} {l : Label} {u : Cue}
local notation "c" => i.origin
local notation "p" => here i Half.back

lemma rate_bill (G : Glazed s) (V : s.Focused)
    (f : Fabric) (hf : Function.support f ⊆ zone c 0.12)
    {t : ℝ} (h : Clear s p l t) :
    s.way.rate i (s.ch c f) l t =
      s.way.ζ i * ((denom s c (place s p l t))⁻¹ * s.drift f (cart s p l t)) := by
  let y := place s p l t
  have sky : s.way.k c y = Stab.Port.Sky.cov (s.way.met c) (s.way.sky c i l t) := by
    have := G.k_sky (show s.way.On c i l y from h.on)
    rw [Way.orientation, ite_eq_left rfl, one_smul] at this
    exact this
  let k := grad (s.carrier ∘ putAt c) y
  have zk := (G.ζ_pos h.has).ne'
  have eq : s.way.k c y = s.way.ζ i • k :=
    (smul_inv_smul₀ zk _).symm.trans (congrArg _ (G.k h).symm)
  have B : s.mint.Here c y := G.bank h.field c
  have hz : symb (Reduced.psym (s.mint.base c y)) k = 0 := by
    rw [symbol_bil]; exact G.eik h
  have drift := V.drift_eqn B.radius (show putAt c y ∈ s.exterior from h.cartesian) f
  change s.drift f (putAt c y) = symb _ k at drift
  have recv := Payload.receive_ratio (s.mint.lc c y) (z := s.way.sky c i l t) (g := s.way.met c)
    B.laws.good (by rw [Way.sky_place]; rfl)
    (by rw [Way.sky_place]; exact G.decode_base h.field c) sky rfl
    (by rw [Way.sky_place]; exact G.k_null h.glazed_lane)
  rewrite [Way.rate, recv, Way.sky_place, show s.way.place c i l t = y from rfl,
    s.ch_put c (getAt_putAt c) f hf,
    show cart s p l t = putAt c y from rfl, drift, B.laws.drift hz, eq,
    show place s p l t = y from rfl, denom]
  exact ratio_scale _ k (s.mint.lc c y) (s.way.ζ i) (s.mint.D c y) zk B.laws.D_pos.ne'

lemma charge_slot (G : Ticket s) (A : Aligned s) (V : s.Focused)
    {e₀ e₁ : Duo PhaseFn} {b : Bool}
    (h₀ : Reads s u (e₀ b) (low s u e₀ 0 b))
    (h₁ : Reads s u (e₁ b) (low s u e₁ 0 b))
    {f : Fabric} (hf : Function.support f ⊆ zone u.side 0.12)
    (hr : ∀ x ∈ s.aperture, e₁ b x = e₀ b x + s.drift f x)
    (hp : u.pin) (hi : u.uses s i) {m : Label} (hm : (s.inlet i).size m < 10) :
    s.way.ζ i * (reading s u e₁ (i,b) - reading s u e₀ (i,b)) ((s.inlet i).seam .back m) =
      s.way.read i (s.ch u.side f) (s.way.relabel i m) (s.way.kick u.side i)
        (s.way.seam i .back) := by
  have hc := (used_iff.mp hi).2 hp
  have hi := (used_iff.mp hi).1.1
  obtain ⟨l, rfl⟩ := G.all_labels hi m
  have hn : s.way.size i l < 10 := hm
  rw [G.relabel_zoomLabel hi, G.seam_port (ten_fit hi hn), ← hc]
  simp only [Pi.sub_apply, reading, Way.liftPhi, G.port_gate hi]
  apply h₀.bill h₁ G.toWalk A hp hi hc hn
  intro t k ht
  rw [hr _ ht, add_sub_cancel_left]
  exact rate_bill G.toGlazed V _ (hc.symm ▸ hf) k

end

/-! ## Conclusion -/

lemma confined {f : Hy (Duo Fabric)} (hp : r.pin) (hf : Wide w r f) :
    Ev (∀ b, Function.support (f b) ⊆ zone r.side 0.12) := by
  filter_upwards [hf.support, hf.puncture] with _ h z b x hx
  have ne : x ≠ 0 := by rintro rfl; exact hx (z b)
  have mem : x ∈ r.cue.shape := by_contra fun k => hx (h x ne k b)
  rwa [Cue.shape, ite_eq_left hp] at mem

variable [FieldAPI] [FocusAPI] [SightAPI] [HeatAPI] [Stage.Setup] [Bank.SpotAPI] [Through.Light]

lemma priming (hw : w.Online) (hd : Limited d) : Primed w d :=
  have proper : Proper w .run d := ⟨hw, hd, fun _ h => by cases h⟩
  ⟨performing hw (SightAPI.wind proper), fun _ hi => Stage.Setup.sharp hw hi hd⟩

variable [Bank.API]

lemma same [Way.API] {a : Theater} {b : Bool} (hw : w.Online) (ha : a.Online)
    (h : w.Inherits a b) :
    Ev (w.site.lantern (Gain.tip b) = a.site.lantern (Gain.tip b)) := by
  have cp := along_inherits hw ha h (strolling hw) (strolling ha) (uncut hw) (uncut ha)
  have ltd : Limited (Gain.tip b) := Bound.const _
  filter_upwards [cp, Stage.Setup.copy hw ha h, (priming hw ltd).active, (priming ha ltd).active]
    with _ p k c d
  exact p.1.synchronize p.2 k c.toCasting d.toCasting

variable [Bank.ZoomAPI] [TramLite] [Reduced.PolarAPI] [TTAPI]

lemma wins (h : Proper w r d) : Wins w r d (hand w.site r.cue r.z) := by
  have P := performing h.online (SightAPI.wind h)
  exact {
    phase := P.phase
    inbox := fun _ => P.inbox
    zero := fun _ => P.zero_read
    pays := by
      intro j e₀ e₁ f pin eq h₀ h₁ hf hr
      subst r
      rintro ⟨i,b⟩ (hi : Booked _ _ _)
      filter_upwards [P.cut, P.aligned, FocusAPI.focused h.online,
        (P.first_phase h₀).reads, (P.first_phase h₁).reads,
        confined pin hf, hr, hi] with _ G A V m n cf hr hi l hl
      exact charge_slot G.toTicket A V (m b) (n b) (cf b) (fun x hx => hr x hx b)
        pin hi (hl.trans (by norm_num))
    launch := P.launch
    drive := P.drive
    serve := P.serve
    radiates := by
      intro T Z B pin ht p e
      have ch : Ev (Chorus w.site r.side r.z Z) := by
        filter_upwards [P.walk, e.1] with _ G eh i hi eq b m
        have rot := eh (i.reduce w.site.ticks) ⟨hi, i.reduce_home G.ticks_pos⟩ eq.symm
          (i.epoch w.site.ticks) b
        rw [UnitID.shift_reduce] at rot
        exact congrFun rot m
      exact (P.showcase (priming h.online h.limited) pin ht p e ch).mono fun k => k.radiates
  }

public theorem provider [Way.API] : API where
  leading hw hd := (priming hw hd).leading
  same := Light.same
  player := ⟨hand, fun _ _ _ h => wins h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Light.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
