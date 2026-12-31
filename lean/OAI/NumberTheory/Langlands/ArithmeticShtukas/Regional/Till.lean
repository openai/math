module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber

/-!
# Exchange at an appointment window

Business common to both venues.

* A window pays at any height above booking. It can also pay the remote
  mission at that height, even in a different climate of the same scale.
* Two bookings exchange vouchers exactly as if the appointments had met.
  `Exchange` requires a ledger joint **at any common height**; the later
  proofs get this from the above ability to pay there.
* With the self-exchange at booking height, the window itself offers
  recipes: this makes a kiosk.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [VelocityKit.{0}] [Reamp.{0}]
  {W : Agora g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {X : WireSys W.bg.N} {P : Seat W.toPalace X U}
variable {z : Booking W.toPallas (fun _ => X) U V}
variable {L : Daylight g.setup} {s : Sign} {fc : Col → g.clock.Color} {j : ℚ}

section

variable (w : Window L P z s fc j)

include w

lemma Window.runs (shoulder : Shoulder W.toPalace) :
    (P.career s.pair.face).Runs :=
  (w.patron.ready shoulder w.backs.seated).2

variable [g.ValidBig]
variable (money : Agency W.toAtrium L)

include money

/-- The seat can also pay at a matching remote mission, if calm.
The frames and climates need not coincide with the booked ones. -/
lemma Window.any {Y : I → WireSys W.bg.N} {m : Mood W.toPallas Y}
    (calm : m.Calm L P.deck P.f P.sched s fc)
    {h} (le : m.hi ≤ h) :
    (P.career s.pair.face).Funded (m.meeting s fc j) L P.deck.epoch m.n
      (s.band j h).Wide (m.bill s fc j) :=
  (calm.funds money w.backs.seated.under w.patron.cred.covers w.backs.seated.fueled
    (K := P.career s.pair.face) w.backs.seated.ok rfl w.patron.pos).mono fun _ a =>
      ((Choreo.Tune.high_wide_iff calm.sky.pair ..).mp (s.covers w.patron.pos le _ a)).2

lemma Window.funded {h} (le : z.hi ≤ h) :
    (P.career s.pair.face).Funded (z.meeting s fc j) L P.deck.epoch z.n
      (s.band j h).Wide (z.bill s fc j) :=
  w.any money w.calm le

/-- For mission bookings with different climates the invoice field
may display different prices; calibration matches them at equal scale. -/
lemma Window.funded_match
    {Y : I → WireSys W.bg.N} {m : Mood W.toPallas Y}
    (calm : m.Calm L P.deck P.f P.sched s fc)
    (scale : z.δ = m.δ) {h} (le : m.hi ≤ h) :
    (P.career s.pair.face).Funded (m.meeting s fc j) L P.deck.epoch m.n
      (s.band j h).Wide (z.bill s fc j) := by
  have : z.bill s fc j = m.bill s fc j := by
    funext x
    rw [w.calm.rate, calm.rate, scale]
  rw [this]
  exact w.any money calm le

end

def Exchange (P : Seat W.toPalace X U)
    (z z' : Mood W.toPallas (fun _ : I => X))
    (s : Sign) (fc : Col → g.clock.Color) (j : ℚ) : Prop :=
  ∀ {h}, z.hi ≤ h → z'.hi ≤ h →
    Cabaret.Joint (P.career s.pair.face)
      (z.meeting s fc j) (z'.meeting s fc j)
      (s.band j h).Wide (z.bill s fc j) (z'.bill s fc j)

lemma Exchange.transfer {m m' : Mood W.toPallas (fun _ : I => X)}
    (e : Exchange P m m' s fc j) (pos : 0 < j) :
    Transfer P m m' s fc j := by
  intro l h h' r v le le' le''
  have big := v.mono (s.sound_raise pos v.hi le') (s.covers pos le')
  have joint := e (le.trans le') le''
  exact big.transfer joint.2.2.1 joint.2.1

lemma Window.kiosk (w : Window L P z s fc j)
    (e : Exchange P z.toMood z.toMood s fc j) :
    Kiosk L P z s fc j where
  toWindow := w
  tatted := (e le_rfl le_rfl).2.2.2.1
  offers := by
    intro t k Ω
    obtain ⟨p, hp, _⟩ := (e le_rfl le_rfl).2.2.2.1 t k Ω
    exact ⟨p, hp⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
