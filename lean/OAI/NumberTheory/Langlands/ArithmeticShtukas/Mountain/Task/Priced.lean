module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift

/-!
# Vertical task eligibility
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task

open LatticeModifications
variable {F : Type} [Field F] [NumberField F]

/-- Tasks at which we seek static aperture prices. No condition on
the axis label and no mask-narrowness condition here. -/
def Priced (S : FieldSetup F) (τ : Task (Worth.Mask S)) : Prop :=
  τ.a ∈ Set.Ioc 0 1 ∧ 0 < Worth.mass τ.mask τ.mask

/-- Tasks at which we seek a salary law. In applications `V` can be a
neighborhood around the identity. -/
def Sold (S : FieldSetup F) (V : Set (Offset S.n F)) (τ : Task (Worth.Mask S)) : Prop :=
  τ.Priced S ∧ (τ.mask : Set _) ⊆ V

variable {S : FieldSetup F} {τ : Task (Worth.Mask S)} {V W : Set (Offset S.n F)}

lemma Sold.mono (h : τ.Sold S V) (e : V ⊆ W) : τ.Sold S W :=
  ⟨h.1,h.2.trans e⟩

lemma Priced.label (h : τ.Priced S) (t : ℚ) : ({τ with label := t} : Task _).Priced S :=
  h

lemma Sold.label (h : τ.Sold S V) (t : ℚ) : ({τ with label := t} : Task _).Sold S V :=
  h

lemma Priced.part (h : τ.Priced S) {u : Worth.Mask S} (p : 0 < Worth.mass u u) :
    ({τ with mask := u} : Task _).Priced S :=
  ⟨h.1,p⟩

lemma Sold.part (h : τ.Sold S V) {u : Worth.Mask S} (p : 0 < Worth.mass u u) (e : u ≤ τ.mask) :
    ({τ with mask := u} : Task _).Sold S V :=
  ⟨h.1.part p,fun _ m => h.2 (e m)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task
