module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rows

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PP

variable {ι : Type*} {A B Z : Rows ι}

/-- A word with free letters and exactly k occurrences of h or its inverse. -/
inductive Word (Free : A.Gate A → Prop) (h : A.Gate A) : A.Gate A → ℕ → Prop
  | free {f} (hf : Free f) : Word Free h f 0
  | letter : Word Free h h 1
  | symm {f k} : Word Free h f k → Word Free h f.symm k
  | trans {f g k l} : Word Free h f k → Word Free h g l → Word Free h (f.trans g) (k + l)

/-- Act on B and extra Z. -/
def onSuffix (A : Rows ι) (f : (B.prod Z).Gate (B.prod Z)) :
    ((A.prod B).prod Z).Gate ((A.prod B).prod Z) :=
  let a := Rows.Gate.assoc A B Z
  (a.trans (.prod (.refl _) f)).trans a.symm

/-- Simulate g expending k copies of h, with extra table Z. -/
def Simulation (Z : Rows ι)
    (Ok : (B.prod Z).Gate (B.prod Z) → Prop)
    (h g : (A.prod B).Gate (A.prod B)) (k : ℕ) : Prop :=
  Word (fun l => ∃ f, Ok f ∧ onSuffix A f = l)
    (h.prod (.refl Z)) (g.prod (.refl Z)) k

theorem Word.mono {F F' : A.Gate A → Prop} {h g : A.Gate A} {k : ℕ}
    (w : Word F h g k) (e : ∀ f, F f → F' f) : Word F' h g k := by
  induction w with
  | free hf => exact .free (e _ hf)
  | letter => exact .letter
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

theorem Simulation.mono {Ok Ok' : (B.prod Z).Gate (B.prod Z) → Prop}
    {h g : (A.prod B).Gate (A.prod B)} {k : ℕ}
    (w : Simulation Z Ok h g k) (e : ∀ f, Ok f → Ok' f) :
    Simulation Z Ok' h g k :=
  Word.mono w fun _ ⟨f,hf,h⟩ => ⟨f,e f hf,h⟩

end OAI.NumberTheory.BSD.RADCOM.PP
