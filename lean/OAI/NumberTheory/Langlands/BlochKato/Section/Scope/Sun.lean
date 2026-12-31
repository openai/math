module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Room
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Local specialization

Map generic states to a local room, aperture views, and the interaction
with local points.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]

/-- Specialization map. Defined also off valid data. -/
def sun (R : Scope L W) (x : Score2 L) : R.Room :=
  letI := Nonempty.intro (0 : R.Room)
  Classical.epsilon fun y =>
    ∀ p : Prism L (0 : R.Room), p.rect = R.color → p.send x = y

/-- Local charge. Sign: positive when resembling the modification.
Negative Busemann value scaled by speed. -/
def J (R : Scope L W) (x : Score2 L) (y : R.Room) : ℝ :=
  Classical.epsilon fun j =>
    ∀ p : Prism L (0 : R.Room), p.rect = R.color → p.J x y = j

/-- Normalized window specialization. -/
def view (R : Scope L W) (w : PosReal) (x : Score2 L) : Score2 (R.Win w) :=
  letI := Nonempty.intro (0 : Score2 (R.Win w))
  Classical.epsilon fun y => ∀ t, y.ge t = R.color w (x.ge t)

variable {R : Scope L W} [RoomAPI] (h : R.Valid)

omit [RoomAPI] in
private theorem prism_ext (p q : Prism L (0 : R.Room)) (e : p.rect = q.rect) : p = q := by
  cases p
  cases q
  cases e
  rfl

theorem Valid.send_prism (x : Score2 L) : h.prism.send x = R.sun x := by
  have e : ∃ y, ∀ p : Prism L (0 : R.Room), p.rect = R.color → p.send x = y :=
    ⟨_, fun p hp => congrArg (fun p : Prism L (0 : R.Room) => p.send x) (prism_ext p h.prism hp)⟩
  exact Classical.epsilon_spec e h.prism rfl

theorem Valid.J_prism (x : Score2 L) (y : R.Room) : h.prism.J x y = R.J x y := by
  have e : ∃ j, ∀ p : Prism L (0 : R.Room), p.rect = R.color → p.J x y = j :=
    ⟨_, fun p hp => congrArg (fun p : Prism L (0 : R.Room) => p.J x y) (prism_ext p h.prism hp)⟩
  exact Classical.epsilon_spec e h.prism rfl

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
