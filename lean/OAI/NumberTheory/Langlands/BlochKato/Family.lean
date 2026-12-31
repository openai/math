module

public import OAI.NumberTheory.Langlands.BlochKato.Test
public import OAI.NumberTheory.Langlands.Concave.Perturb

/-!
# Free degree and augmentations

Paper 9 SW-R2. One family of degrees at a time (e.g. one axis or a
positive combination). Use on a generic cone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit} {G : Geo K}

/-- One degree on each label. -/
structure Family (G : Geo K) where
  obj : ∀ A : Lab K, Concave (State G A)

namespace Family

instance : CoeFun (Family G) (fun _ => ∀ A : Lab K, Concave (State G A)) := ⟨obj⟩
attribute [coe] obj

/-- Minimal assumptions for replication and optimization of the free
degree. Passive envelope invariance implies passive degree invariance,
and thus superadditivity on products by concavity. No additivity or
slope control yet. -/
structure Law (f : Family G) : Prop where
  nonpos {A} {x : State G A} : x ∈ (f A).dom → f A x ≤ 0
  anchor (A t) : anchor G A t ∈ (f A).dom ∧ f A (anchor G A t) = 0
  map_push {A B} (e : Gate A B) {x : State G A} : x ∈ (f A).dom →
    push e x ∈ (f B).dom ∧ f B (push e x) = f A x
  map_dilate {A} {x : State G A} {r : ℝ} : x ∈ (f A).dom → 0 ≤ r →
    dilate r x ∈ (f A).dom ∧ f A (dilate r x) = r * f A x
  pad {A} (B) {x : State G A} : x ∈ (f A).dom →
    x ⊗ₑ 0 ∈ (f (A.prod B)).dom ∧ f A x ≤ f (A.prod B) (x ⊗ₑ 0)

/-- Passive envelope invariance. -/
def PadM (f : Family G) : Prop :=
  ∀ {A} (B) (x : State G A) {t : ℝ}, 0 < t → (f (A.prod B)).M t (x ⊗ₑ 0) = (f A).M t x

/-- Full additivity. -/
structure Adds (f : Family G) : Prop where
  dom {A B} (x : State G A) (y : State G B) :
    x ⊗ₑ y ∈ (f (A.prod B)).dom ↔ x ∈ (f A).dom ∧ y ∈ (f B).dom
  value {A B} {x : State G A} {y : State G B} :
    x ∈ (f A).dom → y ∈ (f B).dom → f (A.prod B) (x ⊗ₑ y) = f A x + f B y

/-- Additivity and slope control on regular pairs of factors.
Together with passive envelope invariance this leads to full additivity. -/
def RegularAdds (f : Family G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {A B} {x : State G A} {y : State G B} {s t},
    (f A).SlopeLe x s → (f B).SlopeLe y t →
      (f (A.prod B)).SlopeLe (x ⊗ₑ y) (C * (s + t)) ∧
        f (A.prod B) (x ⊗ₑ y) = f A x + f B y

/-- Admissibility: the augmentation preserves concavity.
Law(s) are separate assumptions. -/
def Admits (f : Family G) (T : Test G) : Prop :=
  ∀ ⦃A⦄ (z : T.Refs A), GeoConcaveOn (f A).dom (fun x => f A x + T.value z x)

/-- Augmented objective. Valid when interaction laws and
`f.Admits T` hold. -/
def aug (f : Family G) (T : Test G) {A} (z : T.Refs A) : Concave (State G A) :=
  (f A).perturb (T.value z)

@[simp] theorem aug_dom (f : Family G) (T : Test G) {A} (z : T.Refs A) :
    (f.aug T z).dom = (f A).dom := rfl

end Family
end OAI.NumberTheory.Langlands.BlochKato
