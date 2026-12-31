module

public import OAI.NumberTheory.Langlands.GradeDefs
public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Caps on catalysts and their digit grades

We bound the maximum emitted temperature not only on the successive
`ℓ`-digit grades (Paper 9 SW D5, SR §20), but in fact on any iterated
grade killed by `ℓ`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN

variable {G : Geo finiteKit} {A B C : ALab finiteKit}

/-- Reachability by successive grading operations. -/
inductive HasGrade (A : ALab finiteKit) (x : State G A.lab) :
    (B : ALab finiteKit) → State G B.lab → Prop where
| here : HasGrade A x A x
| ker {B D C y} (h : HasGrade A x D y) (f : ALab.Flag B D C) :
    HasGrade A x B (f.ker y)
| quot {B D C y} (h : HasGrade A x D y) (f : ALab.Flag B D C) :
    HasGrade A x C (f.quot y)

theorem HasGrade.trans {x : State G A.lab} {y z}
    (h : HasGrade A x B y) (h' : HasGrade B y C z) :
    HasGrade A x C z := by
  induction h' with
  | here => exact h
  | ker _ f ih => exact ih.ker f
  | quot _ f ih => exact ih.quot f

/-- Every grade on a label killed by `ℓ` has caps `[0,T]`. -/
def ShellCaps (ℓ : ℕ) (T : ℝ) (A : ALab finiteKit) (x : State G A.lab) : Prop :=
  ∀ ⦃B y⦄, HasGrade A x B y → (∀ b : B, ℓ • b = 0) → Caps B y 0 T

variable {x : State G A.lab} {ℓ : ℕ} {T : ℝ}

theorem ShellCaps.grade (h : ShellCaps ℓ T A x) {y} (g : HasGrade A x B y) :
    ShellCaps ℓ T B y :=
  fun _ _ g' => h (g.trans g')

theorem ShellCaps.ker (h : ShellCaps ℓ T A x) (f : ALab.Flag B A C) :
    ShellCaps ℓ T B (f.ker x) :=
  h.grade (.ker .here f)

theorem ShellCaps.quot (h : ShellCaps ℓ T A x) (f : ALab.Flag B A C) :
    ShellCaps ℓ T C (f.quot x) :=
  h.grade (.quot .here f)

theorem ShellCaps.caps (h : ShellCaps ℓ T A x) (ha : ∀ a : A, ℓ • a = 0) :
    Caps A x 0 T :=
  h .here ha

/-- A nonnegative emitter. -/
structure EmitsPos (A : ALab finiteKit) (x : State G A.lab) : Prop where
  capped : Capped A x
  emits : Emits A x x
  nonneg : Emits A x 0

def EmitsPos.em (h : EmitsPos A x) : Em G A :=
  ⟨x, h.capped, h.emits⟩

@[simp] theorem EmitsPos.em_state (h : EmitsPos A x) : h.em.state = x := rfl

end OAI.NumberTheory.Langlands.BlochKato
