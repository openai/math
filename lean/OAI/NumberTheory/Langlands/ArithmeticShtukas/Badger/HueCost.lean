module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Mosaic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ermine
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Tag

/-!
Ermine regalia polynomial at the arc shape is literally uniform (up to
transport along word equality) for varying p, when the chosen Center
uses the given lists mosaic `d.mosaic`. Consequence: uniform tag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


section

variable {n : ℕ} {E : Type}

abbrev Panels (w : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)) := (_ : Unit) × (Fin w.length ⊕ Fin 0)

/-- Ermine stripped of the scope. -/
def fur {w : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)} (a : Mosaic w) : Regalia (Panels w) :=
  open MvPolynomial in
  ⟨a.normal (fun i =>
    if (w.get i).down then -X (some ⟨(), .inl i⟩) else X (some ⟨(), .inl i⟩))
    (X none)⟩

def raiment {w : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)} (a : Mosaic w) : (ι : Type) × Regalia ι :=
  ⟨_, fur a⟩

lemma raiment_eq {w w' : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)} {a : Mosaic w} {a' : Mosaic w'}
    (e : w = w') (ea : HEq a a') : raiment a = raiment a' := by
  cases e; cases ea; rfl

end

variable (g)

abbrev bird := fur (g.d.mosaic g.hn)

abbrev tag := Subunion.tag (bird g) (g.clock.totalDim / 2)

variable {g} (c : (g.arcForm l).Center)

def Single : Prop :=
  (⟨_, c.ermine⟩ : (ι : Type) × Regalia ι) = ⟨_, bird g⟩

lemma single (hw : c.profile.word = g.d.word)
    (he : HEq c.a (g.d.mosaic g.hn)) :
    Single c :=
  raiment_eq hw he

lemma Single.rate {c : (g.arcForm l).Center} (s : Single c) :
    Subunion.tag c.ermine (g.clock.totalDim / 2) = tag g :=
  congrArg (fun x : (ι : Type) × Regalia ι => Subunion.tag x.2 (g.clock.totalDim / 2)) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
