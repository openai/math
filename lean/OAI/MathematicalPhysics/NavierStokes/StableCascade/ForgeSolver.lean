module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Solver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Studio


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade
open ResponseSwitch (Phase)
open LocalizedVorticity SDK
open MemoryGeometry

namespace MemoryGeometry.Dim
variable (d : Dim)

/-- Copy slots. -/
abbrev Perk : Phase → Type
  | .late => d.Corn
  | .early => d.Wand

/-- Exit slots. -/
abbrev Exit : Phase → Type
  | .late => d.Husk
  | .early => d.Hand

instance (p : Phase) : Fintype (d.Exit p) := by cases p <;> dsimp only [Exit] <;> infer_instance

instance (p : Phase) : Fintype (d.Perk p) := by cases p <;> dsimp only [Perk] <;> infer_instance

/-- Attach crew to cell. -/
abbrev Tag := (c : Crew) × d.cell c

variable {d} {p : Phase}

def cargoTag (i : d.Cargo p) : d.Tag := ⟨i.1.val, i.2⟩

def portTag : d.Port p → d.Tag
  | .inl i => ⟨Crew.busy p, i⟩
  | .inr i => cargoTag i

def cornTag : d.Corn → d.Tag := Sum.elim cargoTag portTag

def perkTag : {p : Phase} → d.Perk p → d.Tag
  | .late => cornTag
  | .early => fun i => ⟨.data, i⟩

abbrev key (i : d.Command p) : d.Cargo p := ⟨i.1.worker, i.2⟩

abbrev wire (i : d.Note p) : d.Cargo p := ⟨i.1.worker, i.2⟩

def keyTag (i : d.Command p) : d.Tag := cargoTag (key i)

end MemoryGeometry.Dim

namespace Forge

/-- Reputation badge: private sheet, public plus bit, or public
inscription bits (all together). The non-digit (pilot) copies are
attached to the plus badge. -/
inductive Badge (d : Dim) where
  | sheet (p : Phase) (s : d.Sheet)
  | plus
  | inscription
deriving DecidableEq, Fintype

/-- Private settings for both banks (the early chamber ignores late),
and public data. The plus bit is ignored here, always used as true. -/
structure Preset (d : Dim) where
  bank (p : Phase) : d.Setting p
  data : d.Wand → Bool

variable {d : Dim} {p : Phase}

def badge : d.Tag → Badge d
  | ⟨.bank p, b, _⟩ => .sheet p b.sheet
  | ⟨.data, .inl _⟩ => .plus
  | ⟨.data, .inr _⟩ => .inscription
  | _ => .plus

def keyBadge (i : d.Command p) := badge (Dim.keyTag i)
def perkBadge (i : d.Perk p) := badge (Dim.perkTag i)

namespace Preset

def bit (s : Preset d) : d.Tag → Bool
  | ⟨.bank p, b, j⟩ => b.bit (s.bank p) j
  | ⟨.data, .inl _⟩ => true
  | ⟨.data, .inr i⟩ => s.data (.inr i)
  | _ => true

def key (s : Preset d) (i : d.Command p) : ℝ := ResponseSwitch.sign (s.bit (Dim.keyTag i))
def copy (s : Preset d) (i : d.Perk p) : ℝ := ResponseSwitch.sign (s.bit (Dim.perkTag i))

def issue (s : Preset d) (p : Phase) : d.Command p → ℂ :=
  fun i => s.key i

def Paid (s : Preset d) (x : d.Command p → ℂ) : Prop :=
  ∀ i, ‖x i - s.key i‖ ≤ 0.09

theorem paid (s : Preset d) (p : Phase) : s.Paid (s.issue p) := by
  intro i
  norm_num [issue]

end Preset

/-- Agreement on a badge. -/
def Share (x y : d.Command p → ℂ) (r : Badge d) : Prop :=
  ∀ i, keyBadge i = r → x i = y i

/-- Canonical issues agree on each badge whose inscription / sheet agrees. -/
theorem Preset.share {s t : Preset d} {r : Badge d}
    (h : match r with
      | .plus => True
      | .sheet q a => s.bank q a = t.bank q a
      | .inscription => s.data = t.data) :
    Share (s.issue p) (t.issue p) r := by
  rintro i rfl
  unfold Preset.issue Preset.key
  unfold keyBadge at h
  generalize Dim.keyTag i = m at *
  rcases m with ⟨c, j⟩
  cases c
  case bank =>
    rcases j with ⟨b, j⟩
    simp only [badge] at h
    simp only [bit, ResponseSwitch.Dim.Book.bit, h]
  case data =>
    cases j
    · rfl
    simp only [badge] at h
    simp only [bit, h]
  all_goals rfl

/-- Goods of a Forge run. They determine every exit at actual income. -/
structure Goods (d : Dim) (p : Phase) where
  bill : ResponseSwitch.Bill d.toDim p
  cord : d.Note p → ℂ
  copy : d.Perk p → ℂ

/-- Bounds against the chosen preset. -/
structure Trusted (B : ResponseSwitch.Budget) (E : ℝ) (s : Preset d) (g : Goods d p) : Prop where
  bill : g.bill.Bounds B
  cord i : ‖g.cord i - 1‖ ≤ E ^ (-0.012 : ℝ)
  copy i : ‖g.copy i - s.copy i‖ ≤ E ^ (-0.012 : ℝ)

structure TestGoods (m : Mode) (g : ℂ → Goods d p) : Prop where
  bill : ResponseSwitch.TestBill m (fun z => (g z).bill)
  cord i : Test m (fun z => (g z).cord i)
  copy i : Test m (fun z => (g z).copy i)

/-- Receipt fields within ε (analog cord gains excluded). -/
structure Smudge (g g' : Goods d p) (ε : ℝ) : Prop where
  copy i : ‖g.copy i - g'.copy i‖ ≤ ε
  table e j : ‖g.bill.table e j - g'.bill.table e j‖ ≤ ε
  target r j : ‖g.bill.target r j - g'.bill.target r j‖ ≤ ε
  dr i : ‖g.bill.dr i - g'.bill.dr i‖ ≤ ε
  dv i : ‖g.bill.dv i - g'.bill.dv i‖ ≤ ε
  lit e : ‖g.bill.lit e - g'.bill.lit e‖ ≤ ε
  knob r : ‖g.bill.knob r - g'.bill.knob r‖ ≤ ε

structure Goods.Real (g : Goods d p) : Prop extends bits : g.bill.RealBits where
  cord i : (g.cord i).im = 0
  copy i : (g.copy i).im = 0
  table e j : (g.bill.table e j).im = 0
  dr i : (g.bill.dr i).im = 0
  dv i : (g.bill.dv i).im = 0
  lit e : (g.bill.lit e).im = 0

theorem TestGoods.real {g : ℂ → Goods d p} (h : TestGoods .real g) {z} (hz : z ∈ disk) :
    (g z).Real where
  bits := h.bill.realBits hz
  cord i := h.cord i z hz
  copy i := h.copy i z hz
  table e j := h.bill.table e j z hz
  dr i := h.bill.dr i z hz
  dv i := h.bill.dv i z hz
  lit e := h.bill.lit e z hz

/-! ## Shadow feed formulas

Declarative specification given receipts and incoming values.
`Solves.shadow` will say how to use this on a closed run.
-/

/-- What gets copied on Minus: actuator commands (v), shifted queue, or ones. -/
def relay {K : Type} [One K] (y : d.Y → K) (u v : d.U → K) (q : d.Cell → K) : d.Tag → K
  | ⟨.queue, j⟩ => d.shift y u q j
  | ⟨.analog, j⟩ => v j
  | _ => 1

/-- Income reading of one analog wire (with cord gain). -/
def hearing (g : Goods d p) (b : d.Cargo p → ℂ) (i : d.Note p) :=
  g.cord i * b (Dim.wire i)

/-- Minus: mic → sensor; use this and queue in control matrix; actuator;
also emit directly and send backup/issuance values (corn). -/
structure Drives (B : ResponseSwitch.Budget) (g : Goods d .late)
    (b : d.Cargo .late → ℂ) (outgoing : d.Husk → ℂ)
    (r : d.Y → ℂ) (q : d.Cell → ℂ) (y : d.Y → ℂ) (u v : d.U → ℂ) : Prop where
  mic i : r i = hearing g b ⟨.mic, i⟩
  queue i : q i = hearing g b ⟨.queue, i⟩
  sound i : y i = 1 / 100 * (g.bill.dr i * r i) + ∑ c, g.bill.lit (.tune c i)
  command i : u i = (B.ctrl : ℂ) *
    ((∑ k, ∑ j, g.bill.lit (.ctrlY k i j) * d.head y q (k, .inl j)) +
     (∑ k, ∑ j, g.bill.lit (.ctrlU k i j) * d.head y q (k, .inr j)))
  thrust i : v i = g.bill.dv i * u i + (B.static : ℂ) * g.bill.lit (.static i)
  emit c i : outgoing (.inl (c, i)) = g.bill.lit (.emit c i)
  corn i : outgoing (.inr i) = g.copy i * relay y u v q (Dim.cornTag i)

/-- Main: use actuator readings in launch matrix; also copy public data. -/
structure Lights (B : ResponseSwitch.Budget) (g : Goods d .early)
    (b : d.Cargo .early → ℂ) (outgoing : d.Hand → ℂ)
    (a : d.U → ℂ) : Prop where
  analog i : a i = hearing g b ⟨.analog, i⟩
  wand i : outgoing (.inl i) = g.copy i
  light i : outgoing (.inr i) =
    (B.launch : ℂ) * (∑ j, g.bill.lit (.matrix i j) * a j) + 2 * g.bill.lit (.bias i)

/-- Feed formulas, either phase. -/
def Feeds (B : ResponseSwitch.Budget) : {p : Phase} →
    Goods d p → (d.Cargo p → ℂ) → (d.Exit p → ℂ) → Prop
  | .late, g, b, outgoing => ∃ r q y u v, Drives B g b outgoing r q y u v
  | .early, g, b, outgoing => ∃ a, Lights B g b outgoing a

open Set Book PacketExpression
open scoped FastVector

/-! ## Solver -/

/-- Forge entrance. -/
abbrev start : Phase → ℝ
  | .late => 0.030
  | .early => 0.147

/-- Second restoration begins. Erasure is active from here. -/
abbrev mid : Phase → ℝ
  | .late => 0.033
  | .early => 0.1485

/-- Forge exit. -/
abbrev stop : Phase → ℝ
  | .late => 0.042
  | .early => 0.153

/-- Open-proxy supply as in the Book expression solver.
Input data is digital commands only; output is the receipt. -/
abbrev Solver (d : Dim) (p : Phase) :=
  Desk (d.Cargo p) (d.Exit p) (Badge d) (d.Command p → ℂ) (Goods d p)

/-- Acceptance condition on digital cargo at this cut. -/
def Ready (x : d.Command p → ℂ) : Prop := ∃ s : Preset d, s.Paid x

theorem ready_issue (s : Preset d) (p : Phase) : Ready (s.issue p) := ⟨s, s.paid p⟩

def TestInput (m : Mode) (x : ℂ → d.Command p → ℂ) : Prop :=
  ∀ i, Test m (fun z => x z i)

/-- Locality comparison on two runs. -/
structure Locality (owner : ℝ → Badge d) (x y : d.Command p → ℂ)
    (r t : Report (Goods d p)) : Prop where
  emissions a : Share x y (owner a) → r.J a = t.J a
  cord : r.data.cord = t.data.cord
  copy i : Share x y (perkBadge i) → r.data.copy i = t.data.copy i
  panel : Share x y .plus → r.data.bill.toPublic = t.data.bill.toPublic
  dial : Share x y .plus → (∀ b, Share x y (.sheet p b)) → r.data.bill = t.data.bill

/-- Forge claims. Supply through `PacketExpression.Pass`, i.e. mildly priced
environment, canonical profiles on entrance, optional supplied proxy.
`Warm` includes Radiant.Plain (open or closed), Tests, Pace,
literal substitution of proxy and last-cut profiles depending only
on environment. `plug` and `same` use half-open intervals. -/
structure Solves (c : Caps) (E : ℝ) (B : ResponseSwitch.Budget)
    (inlet : d.Cargo p → R3) (outlet : d.Exit p → R3) (A : Set R3)
    (S : Solver d p) : Prop extends Warm c E S Ready TestInput TestGoods where
  paid : Paid c A (start p) (stop p) S.score
  trusted {e f q x} {s : Preset d} : Pass c E S.score e f q → s.Paid x →
    Trusted B E s (S.run e f q x).data
  locality {e f v x y} : Pass c E S.score e f (some v) → Ready x → Ready y →
    Locality S.owner x y (S.run e f (some v) x) (S.run e f (some v) y)
  deck {e f v} : Pass c E S.score e f (some v) →
    ∀ s : d.Setting p → Preset d, (∀ σ, (s σ).bank p = σ) →
    let q σ := (S.run e f (some v) ((s σ).issue p)).data.bill
    (∀ σ, (q σ).RealBits) →
    ∀ σ₀, ResponseSwitch.Deck
      (fun i j => ((q σ₀).table i j).re) (fun i j => ((q σ₀).target i j).re)
      (fun σ i => ((q σ).lit i).re) (fun σ i => ((q σ).knob i).re)
  /-- Changing ingress values/profiles is forgotten, even in a run with
  supplied proxy and even with a rise in proxy discrepancy earlier.
  Note that this claim excludes the cords (`Smudge`). -/
  erase {e f g v w x y} {s : Preset d} :
    Pass c E S.score e f (some v) → Pass c E S.score e g (some w) →
    s.Paid x → s.Paid y → EqOn v w (Ico (mid p) (stop p)) →
    Smudge (S.run e f (some v) x).data (S.run e g (some w) y).data (0.9 ^ d.K)
  /-- On actual runs suffix emissions themselves forget to exponential
  accuracy — crucial to erasure through separation proxies as well. -/
  forget {e f g x y} {s : Preset d} :
    Pass c E S.score e f none → Pass c E S.score e g none →
    s.Paid x → s.Paid y → ∀ t ∈ Icc (mid p) (stop p),
    SupLe ((S.run e f none x).J t - (S.run e g none y).J t) (0.9 ^ d.K)
  shadow {e f x} {b : d.Cargo p → ℂ} {a} :
    Pass c E S.score e f none → Ready x → (∀ i, b (Dim.key i) = x i) →
    (∀ i, ‖b (Dim.wire i)‖ ≤ c.high) →
    Feeds B (S.run e f none x).data b a →
    Shadow c S.score (c.cut E inlet) (c.cut E outlet) e
      (encode f b) (encode (S.profile e) a)
      (S.run e f none x).J (c.u 2000) (c.u 70000)

end Forge

abbrev MemoryGeometry.Deck.outlet {d : Dim} (D : MemoryGeometry.Deck d) :
    (p : Phase) → PacketExpression.Bundle (d.Exit p)
  | .late => D.husk
  | .early => D.hand

open Analysis.AsymptoticField

namespace MemoryGeometry.Studio

variable {d : Dim} (T : Studio d)

abbrev forgeOut : (p : Phase) → d.Exit p → R3
  | .late => T.husk
  | .early => T.hand

abbrev forgeBudget (p : Phase) : ResponseSwitch.Budget :=
  T.x.consoleBudget (T.active p)

abbrev Forged {p} (S : Forge.Solver d p) : Prop :=
  Forge.Solves (T.caps p) (T.active p) (T.forgeBudget p)
    (T.ain p) (T.forgeOut p) (T.seat p) S

end MemoryGeometry.Studio

namespace Forge

/-- At the actual Loom studios, solvers available (for both phases). -/
class Granted [Scale] [Params] [Width] [Rental] [Roster] [Fleet] : Prop where
  forge : Ev i, ∀ p, ∃ S : Solver _ p, (Studio.current i).Forged S

end Forge
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
