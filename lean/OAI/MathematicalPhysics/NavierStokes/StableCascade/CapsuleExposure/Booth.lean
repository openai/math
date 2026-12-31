module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Grimoire
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lamp


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages Packet MemoryGeometry Cabin
open ResponseSwitch (Phase)
open scoped FastCol FastVector

section
variable [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]

namespace Booth

/-! ## Selectors

Getting a single crew at model level.
-/

abbrev picked : (a : Phase) → (k : Crew) → (Cup a).X → (Qty k).X
  | .late, .bank .late, y => y.1
  | .late, .bank .early, y => y.2.1
  | .late, .data, y => y.2.2
  | .early, .bank .early, y => y.1
  | .early, .data, y => y.2
  | _, _, _ => 0

abbrev setting : (a : Phase) → Tags a → Setting a
  | .late, t => t.1
  | .early, t => t.1

abbrev signage (s : Tags .late) : (k : Crew) → Signs k
  | .bank .late => s.1
  | .bank .early => s.2.1
  | .data => s.2.2
  | k => blank k

/-! ## Raw calls -/

section
variable (i : ℕ)

local notation "d" => Width.table i
local notation "T" => Studio.current i
local notation "D" => Grimoire.desk i

/-- Address at which to survey or read (default desk for
requests outside the service area). -/
def inbox (a k) (j : Idx k i) : (d).Cargo a :=
  if h : Crew.carries a k ∧ k ≠ Crew.busy a then ⟨⟨k, h⟩, j⟩
  else Classical.ofNonempty

/-- Similar for gain queries. -/
def wire (a k) (j : Idx k i) : (d).Note a :=
  if h : Crew.carries a k ∧ k ≠ Crew.busy a ∧ ¬ k.Bit then ⟨⟨k, h⟩, j⟩
  else Classical.ofNonempty

/-- Address for minting; also assign a pilot for an unused request. -/
def corn : Phase → (k : Crew) → Idx k i → (d).Corn
  | _, .bank .late, j => .inl ⟨⟨_, by decide⟩, j⟩
  | .late, .bank .early, j => .inl ⟨⟨_, by decide⟩, j⟩
  | .early, .bank .early, j => .inr (.inr ⟨⟨_, by decide⟩, j⟩)
  | .late, .data, j => .inl ⟨⟨_, by decide⟩, j⟩
  | .early, .data, j => .inr (.inr ⟨⟨_, by decide⟩, j⟩)
  | _, .mic, j => .inl ⟨⟨_, by decide⟩, j⟩
  | _, .queue, j => .inl ⟨⟨_, by decide⟩, j⟩
  | _, .analog, j => .inr (.inr ⟨⟨_, by decide⟩, j⟩)
  | _, .seed, _ => .inr (.inl ())
  | _, .sign, _ => .inr (.inl ())

/-- Commands at the Forge entrance. Ignore impossible cases. -/
def word : (a : Phase) → (Cup a).raw i → (d).Command a → ℝ
  | .late, y, ⟨⟨.bank .late, _⟩, j⟩ => y.1 j
  | .late, y, ⟨⟨.bank .early, _⟩, j⟩ => y.2.1 j
  | .late, y, ⟨⟨.data, _⟩, j⟩ => y.2.2 j
  | .early, y, ⟨⟨.bank .early, _⟩, j⟩ => y.1 j
  | .early, y, ⟨⟨.data, _⟩, j⟩ => y.2 j
  | _, _, _ => 0

abbrev shout (a) (y : (Cup a).raw i) : (d).Command a → ℂ :=
  fun j => word i a y j

/-- Default issue for consulting the Forge. -/
def fresh : Forge.Preset d where
  bank _ _ _ := true
  data _ := true

/-- Consulting for a single request. -/
def ask : (k : Crew) → rawSigns k i → Forge.Preset d
  | .bank a, s => { fresh i with bank := Function.update (fresh i).bank a s }
  | .data, s => { fresh i with data := s }
  | _, _ => fresh i

/-- Nominal issue for both banks (the minus phase), or just the
current bank (in Main); plus inscription. -/
def preset : (a : Phase) → Tags a → Forge.Preset d
  | .late, s => ⟨(fun | .late => reprSeq s.1 i | .early => reprSeq s.2.1 i), reprSeq s.2.2 i⟩
  | .early, s => ⟨(fun | .late => fun _ _ => true | .early => reprSeq s.1 i), reprSeq s.2 i⟩

/-! ### Codec -/

/-- View as complex vector field (i.e., `complexify` applied to the function). -/
def vf {m : ℕ} {r : ℝ} (p : Pkt m r) : LocalizedVorticity.VF :=
  fun x => ofRealVec ℂ (p x)

def capsuleOf (f : LocalizedVorticity.VF) : capsule .send i :=
  Pkt.serve _ _ f

def env : (a : Phase) → (Weather a).raw i → LocalizedVorticity.Env
  | .late, w => Hangar.minus ((T).caps .late) w.1
  | .early, w => Hangar.main ((T).caps .early) w

def dye : (a : Phase) → (Weather a).raw i → ℂ
  | .late, w => w.2
  | .early, _ => 0

/-- Proxy as complex tape. -/
def tape (f : Fax.raw i) : Tape :=
  fun t x => ofRealVec ℂ (f t x)

abbrev post (a : Phase) (S : LocalizedVorticity.MotionSchedule) (J : Tape) : Fax.raw i :=
  Feedback.send ((T).caps a) S J

/-! Reading the tray and dial. -/

def plate (a : Phase) (g : Forge.Goods d a) : (Badge a).raw i :=
  ⟨fun j k => (g.bill.table j k).re, fun j k => (g.bill.target j k).re⟩

def table : (a : Phase) → Forge.Goods d a → (Tray a).raw i
  | .late, g => (plate i .late g, (fun j => (g.bill.dr j).re), fun j => (g.bill.dv j).re)
  | .early, g => plate i .early g

def lit (a : Phase) (g : Forge.Goods d a) : (Dial a).raw i :=
  ⟨fun j => (g.bill.lit j).re, fun j => (g.bill.knob j).re⟩

/-! ### Algorithms -/

/-- Goods at nominal request. -/
def shop (a) (s : Forge.Preset d) (w : (Weather a).raw i)
    (f : Fax.raw i) :=
  (Slate.report T D a (env i a w) (some (tape i f)) (s.issue a)).data

def gain (a k) (splice : Bool) (g : Forge.Goods d a) (j : Idx k i) : ℂ :=
  if splice then g.cord (wire i a k j) else 1

def probe (a k) (e : LocalizedVorticity.Env) (f : Tape) (j : Idx k i) :=
  Slate.survey T D a e f (inbox i a k j)

/-- Gates using open ignition for oracle lookup require no calls with
the actual settings or actual incoming commands, nor even calls
with approximations to them. This includes gain queries. -/
def meter (splice : Bool) (a k)
    (x : (Weather a ×ₚ Fax ×ₚ Fax ×ₚ Batch (landing a) k).raw i) : (Qty k).raw i :=
  let (w, f, g, y) := x
  fun j => (gain i a k splice (shop i a (fresh i) w g) j *
    probe i a k (env i a w) (tape i f) j (vf (y j))).re

def enter (a)
    (x : (Weather a ×ₚ Batch (landing a) (Crew.busy a)).raw i) : Fax.raw i :=
  post i a (Slate.score D a)
    (Slate.greet T D a (env i a x.1) (dye i a x.1) (fun j => vf (x.2 j)))

def send (a) (w : (Weather a).raw i) (q : Option Tape) (α : (Cup a).raw i) :=
  post i a ((D).forge a).score
    (Slate.report T D a (env i a w) q (shout i a α)).J

def flash (a) (x : (Weather a ×ₚ Cup a).raw i) := send i a x.1 none x.2

def echo (a) (x : (Weather a ×ₚ Fax ×ₚ Cup a).raw i) :=
  send i a x.1 (some (tape i x.2.1)) x.2.2

def tray (a) (x : (Weather a ×ₚ Fax).raw i) :=
  table i a (shop i a (fresh i) x.1 x.2)

def dial (a) (s : (Width.panel i).Setting a) (x : (Weather a ×ₚ Fax).raw i) :=
  lit i a (shop i a (ask i (.bank a) s) x.1 x.2)

def wand (s : rawSigns .data i) (x : (Sky ×ₚ Fax).raw i) :
    (Qty .data).raw i :=
  fun j => ((shop i .early (ask i .data s) x.1 x.2).copy j).re

def expose (x : (Fog ×ₚ Qty .sign).raw i) :
    (Fax ×ₚ Batch .send .sign).raw i :=
  let g := Slate.unveil T D (env i .late x.1) (dye i .late x.1) (fun j => x.2 j)
  (post i .late (D).cape.score g.J, fun j => capsuleOf i (g.sign j))

/-- The copy comes from ignition (given proxy); the pilot from
exit (given proxy). -/
def castMint (a : Phase) (k) (w : Fog.raw i) (g : Forge.Goods d .late)
    (f : Fax.raw i) (j : Idx k i) : LocalizedVorticity.VF :=
  g.copy (corn i a k j) • Slate.pilot T D (env i .late w) (tape i f) (corn i a k j)

def mint (a : Phase) (k) (s : rawSigns k i) (x : Wax.raw i) : (Batch .send k).raw i :=
  let g := shop i .late (ask i k s) x.1 x.2.1
  fun j => capsuleOf i (castMint i a k x.1 g x.2.2 j)

end

end Booth

/-! ## The stages -/

namespace Opera

open Cost

abbrev MeterIn (a k) := Weather a ×ₚ Fax ×ₚ Fax ×ₚ Batch (landing a) k
abbrev EntryIn (a) := Weather a ×ₚ Batch (landing a) (Crew.busy a)
abbrev EchoIn (a) := Weather a ×ₚ Fax ×ₚ Cup a

abbrev meterOk (fee : ℝ) (a k) (x : (MeterIn a k).X) :=
  Mute a x.1 ∧ Faint x.2.1 ∧ Faint x.2.2.1 ∧ ‖x.2.2.2‖ ≤ fee

abbrev deskOk (a) (x : (Desk a).X) := Mute a x.1 ∧ Faint x.2

abbrev mintOk (x : Wax.X) := MutedFog x.1 ∧ Faint x.2.1 ∧ Faint x.2.2

abbrev flashOk (a) (s : Tags a) (x : (Weather a ×ₚ Cup a).X) :=
  Mute a x.1 ∧ Primed a s x.2

abbrev echoOk (a) (x : (EchoIn a).X) :=
  Mute a x.1 ∧ Faint x.2.1 ∧ ∃ s, Primed a s x.2.2

abbrev exposeOk (x : (Fog ×ₚ Qty .sign).X) := MutedFog x.1 ∧ ‖x.2‖ ≤ Q

def meter (splice : Bool) (a k) : MeterIn a k ⇝ Qty k :=
  Arrow.rising _ _ (meterOk CascadeTransport.cap a k) (fun i => Booth.meter i splice a k)

/- For a digital survey (as opposed to reading an analog signal),
we can do without a flash proxy: no splice
(i.e., don't need gain from ignition), so we can repeat the
entrance proxy for slot two. -/
open Arrow in
def twin {A B C : VS} : A ×ₚ B ×ₚ C ⇝ A ×ₚ B ×ₚ B ×ₚ C :=
  fst.prod ((fst.comp snd).prod snd)

def flash (a) (s : Tags a) : Weather a ×ₚ Cup a ⇝ Fax :=
  Arrow.rising _ _ (flashOk a s) (fun i => Booth.flash i a)

def echo (a) : EchoIn a ⇝ Fax :=
  Arrow.rising _ _ (echoOk a) (fun i => Booth.echo i a)

def tray (a) : Desk a ⇝ Tray a :=
  Arrow.rising _ _ (deskOk a) (fun i => Booth.tray i a)

def dial (a) (s : Setting a) : Desk a ⇝ Dial a :=
  Arrow.rising _ _ (deskOk a) (fun i => Booth.dial i a (reprSeq s i))

def wand (s : Data) : Desk .early ⇝ Qty .data :=
  Arrow.rising _ _ (deskOk .early) (fun i => Booth.wand i (reprSeq s i))

def expose : Fog ×ₚ Qty .sign ⇝ Fax ×ₚ Batch .send .sign :=
  Arrow.rising _ _ exposeOk Booth.expose

def mint (a : Phase) (k) (s : Signs k) : Wax ⇝ Batch .send k :=
  Arrow.rising _ _ mintOk (fun i => Booth.mint i a k (reprSeq s i))

/-- Equivalent to seating. Not recursive: only mint and expose are needed. -/
def fruitful (y : (Batch .pass .seed).X) :=
  ‖y‖ ≤ CascadeTransport.cap ∧ ‖y‖ ≤ P ∧
  ∃ x, mintOk x ∧ Velvet x.1.1 ∧
    (∃ g, exposeOk (x.1, g) ∧ (expose.out (x.1, g)).1 = x.2.2) ∧
    ‖Pkt.viewAll 2 y - Pkt.viewAll 2
      ((mint .early .seed (blank _)).out x)‖ ≤ CascadeTransport.accuracy * P

abbrev arrival : (a : Phase) → (Batch (landing a) (Crew.busy a)).X → Prop
  | .late => fun y => ‖y‖ ≤ CascadeTransport.cap
  | .early => fruitful

abbrev enterOk (a) (x : (EntryIn a).X) := Mute a x.1 ∧ arrival a x.2

def enter (a) : EntryIn a ⇝ Fax :=
  Arrow.rising _ _ (enterOk a) (fun i => Booth.enter i a)

@[implicit_reducible] def gates : Gates where
  enter := enter
  survey a k := (meter false a k).comp twin
  flash := flash
  tray := tray
  dial := dial
  read := meter true
  expose := expose
  mint := mint
  wand := wand

attribute [local instance] gates

lemma fruitful_iff {y} :
    fruitful y ↔ Seat .early .seed (blank _) y := by
  constructor
  · rintro ⟨c, b, x, ok, v, ac, d⟩
    exact ⟨c, b, x, ok, ⟨v, ac⟩, d⟩
  · rintro ⟨c, b, x, ok, ⟨v, ac⟩, d⟩
    exact ⟨c, b, x, ok, v, ac, d⟩

lemma arrival_bound {a y} (h : arrival a y) : ‖y‖ ≤ CascadeTransport.cap := by
  cases a
  · exact h
  · exact h.1

omit [Params] [Width] [Rental] [Roster] [Fleet] [Grimoire] in
lemma twin_ok {A B C : VS} (x) : (@twin _ A B C).Ok x :=
  ⟨trivial, ⟨trivial, trivial⟩, trivial⟩

lemma bid : Bid where
  enter h := ⟨h.1, arrival_bound h.2⟩
  survey :=
    ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨twin_ok _, h.1, h.2.1, h.2.1, h.2.2⟩⟩
  minus := .rfl
  flash := .rfl
  tray := .rfl
  dial := .rfl
  wand := .rfl
  read := .rfl
  mint := .rfl
  expose := .rfl

end Opera

/-- For splitting up the proofs of gate properties into several claims. -/
class Canonical [g : Gates] : Prop where
  eqn : g = Opera.gates

end

theorem book : WStep (Rental Roster Fleet Grimoire) (Gates Canonical : Bid) := by
  filter_upwards
  intros
  let g := Opera.gates
  exact ⟨g, ⟨rfl⟩, Opera.bid⟩

/-! ## Funding -/

open Studio (current)
open Grimoire (desk)

section

variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]

/-- Assumptions used in raw estimates. -/
structure Floor (i : ℕ) : Prop where
  tuned : (Root.system i).Tuned
  funds (a : Phase) : (Rental.caps a i).Funds
  depth : Hangar.order ≤ (Rental.load i).depth
  pins : (Root.system i).Pins (Width.table i)
  license : Licensed (current i) (desk i)
  feedback (a) : Feedback.Kit (Rental.caps a i)

/-- Through all fixed orders. -/
class Funding : Prop where
  sep : Separated p
  floor : Ev i, Floor i
  depth (k : ℕ) : Ev i, k ≤ (Rental.load i).depth

end

theorem funding :
    WStep (Root.TunedTable Rental.Sound Width.Sized Grimoire.Sound Feedback.Granted)
      (: Funding) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  refine ⟨hp, ?_, Rental.Sound.depth⟩
  filter_upwards [Root.TunedTable.tuned, Rental.Sound.funds, Rental.Sound.depth Hangar.order,
    Width.Sized.pins, Grimoire.Sound.sound, Feedback.Granted.grants] with i h f d w s k
  exact ⟨h, f, d, w, s, k⟩

end StableCascade.CapsuleExposure

end

end OAI.MathematicalPhysics.NavierStokes
