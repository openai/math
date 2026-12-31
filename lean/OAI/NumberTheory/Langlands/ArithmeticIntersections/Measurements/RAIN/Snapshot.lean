module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Snapshots of a comparison

Index readings by a type B. Theme: a stamp changing only scores.
Leg: a small vertical leg changing only scores. Snapshot: a kit
with fixed oscillator forest and changing stock, a theme, and a
family of legs at fixed times.

Two simultaneous prices, at any readings:
* drawing: one quote including all legs, at specified caps.
* fund: the bill without the legs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

structure Theme (c : LocalScene p N) (B L : Type) where
  plate : Stamp c.s p N L
  score : B → plate.tag.Val → ℝ
  format : ∀ b, plate.tag.fmt.LocalSum (score b)

structure Leg (c : LocalScene p N) (B L : Type) where
  I : Type
  [finite : Finite I]
  score : B → I → ℝ
  val : L → I → c.s.ι → Poly p Var

attribute [instance] Leg.finite

variable {B J : Type} {c : LocalScene p N}

abbrev Theme.stamp (T : Theme c B L) (b : B) : Stamp c.s p N L :=
  { T.plate with tag :=
    { T.plate.tag with score := T.score b, ok := T.format b } }

abbrev Leg.tag (g : Leg c B L) (t : ℝ) (b : B) : Tag N :=
  .single (0,t) (g.score b)

abbrev drawing [Fintype J] (τ : J → ℝ) (Θ : Theme c B L) (g : J → Leg c B L) (b : B) :
    Stamp c.s p N L :=
  ⟨(Θ.stamp b).tag ⊗ₜₛ Tags.pi (fun j => (g j).tag (τ j) b),
   fun l u i => Θ.plate.val l u.1 i * ∏ j, (g j).val l (u.2 j) i, Θ.plate.rack⟩

structure Snapshot (c : LocalScene p N) (B : Type) (τ : J → ℝ) (L : Type) [Finite L] where
  osc : Osc p L
  stock : B → Set (Offer c.s p N L)
  cash : Probe c.D.data L
  cap : Caps
  theme : Theme c B L
  leg : J → Leg c B L

namespace Snapshot

variable [Finite L] {τ : J → ℝ} (x : Snapshot c B τ L)

abbrev kit (b : B) : Kit c.s p N L := ⟨x.osc, x.stock b⟩
abbrev stamp (b : B) := x.theme.stamp b

abbrev src := c.frame.src x.osc noPenalty x.cap x.theme.plate
abbrev dst := c.frame.dst x.osc noPenalty x.cap x.theme.plate

/-- Funding resource for forecast legs. -/
def fund (b : B) := total c x.cash (x.kit b) (x.stamp b)

abbrev Token := x.theme.plate.tag.Val × (∀ j, (x.leg j).I)

variable [Fintype J]

abbrev draw (b : B) := drawing τ x.theme x.leg b
abbrev tag (b : B) := (x.draw b).tag

/-- A fixed quote including all legs. -/
def target (b : B) := x.cash * c.frame.cap c.reader x.osc noPenalty x.cap (x.draw b)

structure WF : Prop where
  good (b : B) : (x.kit b).Good
  legal (b : B) : (x.stamp b).Legal x.osc
  drawing (b : B) : (x.draw b).Legal x.osc

structure On (a : B) (W : Finset (Book N)) : Prop where
  src : x.src.On W
  dst : x.dst.On W
  tag : (x.tag a).fmt.On W

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
