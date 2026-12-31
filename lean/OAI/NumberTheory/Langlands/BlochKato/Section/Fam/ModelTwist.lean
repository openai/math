module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SectionModel
public import OAI.NumberTheory.Langlands.BlochKato.Section.Twists

/-!
# Scalar twists of models

Positive means enlargement. Defined by closed join over principal
subdivisors. As elsewhere, totalized outside theory assumptions.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- Positive orientation, defined for arbitrary input; designed to act
on boundary-closed objects. -/
def turn (d : D) (x : F) :=
  F.bd (⨆ p : D.pr, ⨆ (_ : (p : D) ≤ d), F.cut (-p) x)

theorem turn_def (d x) : F.turn d x =
    F.bd (⨆ p : D.pr, ⨆ (_ : (p : D) ≤ d), F.cut (-p) x) := by rfl

/-- `turn` defines scalar twists on models. -/
@[expose] def HasTwists : Prop :=
  ∃ T : Twists F.Model D, ∀ d M, (T.twist d M).val = F.turn d M.val

open Classical in
instance twistInst : Twists F.Model D :=
  if h : F.HasTwists then h.choose else
    ⟨fun _ => OrderIso.refl _, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => (inf_idem _).symm⟩

theorem twist_correct (h : F.HasTwists) (d) (M : F.Model) :
    (twist d M).val = F.turn d M.val := by
  rw [twistInst, dite_eq_left h]
  exact h.choose_spec ..

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
