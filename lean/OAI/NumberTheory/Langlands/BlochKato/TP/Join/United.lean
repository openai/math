module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Piers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Actors
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
public import OAI.ArithmeticGeometry.Langlands.LAND.Region
public import OAI.ArithmeticGeometry.Langlands.Script.StageCat

/-!
# Joint actor payload

The compiler can ask for a simultaneous commuting action of copies of a
marker-board actor algebra and the actor algebra of Y, on a rectangular
grid extending Y's coordinates by all marker bands. Shift bounds hold on
every cell. (Commutation with just bounded Y actors.)
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open ArithmeticGeometry.Langlands

noncomputable section

open TP.Script Twist ArithmeticGeometry.Langlands.Script

abbrev Scene (P α μ : Type) := (α → P) × (α → Band μ)

variable {P α : Type} [AddCommGroup P] [Lattice P]
  (R : LAND.Region) (b : Piers P)

def Yvol (p : α → P) := ∏ᶠ i, b.size (p i)

def jointVol {μ : Type} (c : Scene P α μ) :=
  Yvol b c.1 * ∏ᶠ i, bandVol (c.2 i)

variable [DecidableEq α]

def flash {μ : Type} (i : α) (d : Base μ) : Scene P α μ :=
  (Pi.single i (b.pin d.1), Pi.single i d.2)

variable {C : Ac.{0}} [Abel C] (Y : Grid C (α → P))

def Translations : Prop :=
  ∀ (i : α) (d : P), b.mass d = 0 →
    ∃ x y : Y.Actor, x * y = 1 ∧ y * x = 1 ∧
      x.Shifts (Pi.single i d) ∧ y.Shifts (-Pi.single i d)

/-- Actors united with axis-wise markers. -/
structure Union (μ : Type) where
  A : Anch
  Bcat : StageCat
  B : Grid Bcat.cat (Context A μ)
  ink : Actors B
  D : StageCat
  region : R D.cat
  W : Grid D.cat (Scene P α μ)
  meet : W.Meet
  length (c) : len D.cat (W.obj c) = jointVol b c
  word : Y.Actor →+* W.Actor
  word_sends {x p q} (h : Grid.Actor.Sends x p q) (I) :
    (word x).Sends (p,I) (q,I)
  mark : α → ink.R →+* W.Actor
  mark_shifts (i) {x d} : Shift (ink.act x) d → (mark i x).Shifts (flash b i d)
  commute (i x j y) : Commute (mark i x) (mark j y)
  commute_word (i x) {a s} : Grid.Actor.Shifts a s → Commute (mark i x) (word a)

def United : Prop :=
  Translations b Y → ∀ (μ : Type) [Finite μ] [Nonempty μ], Nonempty (Union R b Y μ)

theorem Union.word_shifts {R b Y} {μ : Type}
    (u : Union (C := C) (P := P) (α := α) R b Y μ) {x s}
    (h : Grid.Actor.Shifts x s) :
    (u.word x).Shifts (s,0) := by
  rintro ⟨p,I⟩
  change (u.word x).Sends (p,I) (p+s,I+0)
  rw [add_zero]
  exact u.word_sends (h p) I

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
