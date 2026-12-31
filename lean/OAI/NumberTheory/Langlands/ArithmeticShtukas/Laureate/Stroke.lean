module

public import OAI.NumberTheory.Langlands.Stock.Tandem
public import OAI.NumberTheory.Langlands.Tandem
public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

/-!
# A tandem on the year stores and a palette label shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

/-- Static left/right shifts. -/
structure Stroke (S : Store.{0}) where
  l : ℕ ↪ ℕ
  r : ℕ ↪ ℕ
  apart : Disjoint (Set.range l) (Set.range r)
  t : Stock.Tandem S

namespace Stroke

variable {S : Store.{0}} (s : Stroke S) {I : Type}

/-- In the palette store. -/
def annual (κ : Type) : Stock.Tandem ((Slots.store κ).tandem S) where
  l := (.serial s.l, s.t.l)
  r := (.serial s.r, s.t.r)
  apart := Store.td_disjoint.mpr ⟨by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact Set.disjoint_left.mp s.apart ⟨a.2, rfl⟩ ⟨b.2, congrArg Prod.snd hb⟩,
    s.t.apart⟩


def repeatAnnual (t : Stock.Tandem S) (U : UFrame I) :
    Stock.Tandem (U.store fun _ => S) where
  l := U.cls fun _ => t.l
  r := U.cls fun _ => t.r
  apart := (U.cls_disjoint (fun _ => S.act t.l ⊤) (fun _ => S.act t.r ⊤)).mpr
    (.of_forall fun _ => t.apart)

/-- Retaining the same movements every year. -/
def tandem (U : UFrame I) (κ : Type) :
    Stock.Tandem (U.store fun _ => (Slots.store κ).tandem S) :=
  repeatAnnual (s.annual κ) U

/-- Available left lane in the normalized store. -/
def Left (n : S.Move) : Prop := ∃ k, n = s.t.l * k

/-- The right-lane motion can be implemented in a bigger store via the compression
`m`, while avoiding the left lane. -/
def Reaches (m : S.Move) : Prop :=
  ∃ h, h * m = m * s.t.r ∧ Disjoint (S.act (m * s.t.l) ⊤) (S.act h ⊤)

end Stroke

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
