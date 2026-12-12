module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

/-!
# Word axes

A sector's view on the degree word is an actual layout. In particular, local
matrices are available as usual for appending such axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Finite X] [Finite I] (a : Graded K L X I)
    (n : ℕ) (d : Deg X I)

/-- Layout for the word only: one word leg per axis. -/
def wordLayout : Layout Plane (Word n d) :=
  let rows := Layout.pi fun x => Layout.atom (a.row x) (Word n (d.1 x))
  let taps := Layout.pi fun i => Layout.atom (a.tap i) (Word n (d.2 i))
  (rows.prod taps).comap <| (Word.prodEquiv n d).trans <|
    Equiv.prodCongr (Word.axesEquiv ..) (Word.axesEquiv ..)

theorem view_wordLayout :
    (a.wordLayout n d).view = (a.degreeView.pow n).comap Word.val := by
  ext s u v
  constructor
  · intro h i
    exact ⟨fun x e => congrArg (fun w => Word.val w i) (h.1 x e),
      fun j e => congrArg (fun w => Word.val w i) (h.2 j e)⟩
  · intro h
    exact ⟨fun x e => Word.ext fun i => (h i).1 x e,
      fun j e => Word.ext fun i => (h i).2 j e⟩

theorem sectorView_eq :
    a.sectorView n d = (a.label.center.pow n).prod (a.wordLayout n d).view := by
  rw [view_wordLayout]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
