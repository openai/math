module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
A vast cokernel: finite quotients of unbounded length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat
open scoped ENNReal

variable {A B : Type*} [Category* A] [Abelian A] [LengthInf A]
    [Category* B] [HasZeroMorphisms B] (F : A ⥤ B)
    {X Y : B}

/-- Think F a constant embedding. -/
def Vast (f : X ⟶ Y) : Prop :=
  ∀ R : ℝ, ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
    ∃ p : Y ⟶ F.obj Q, Epi p ∧ f ≫ p = 0

lemma Vast.not_epi {F : A ⥤ B} [F.Faithful]
    {f : X ⟶ Y} (h : Vast F f) : ¬ Epi f := by
  intro _
  obtain ⟨Q, _, l, p, ep, z⟩ := h 0
  have v : IsZero Q := by
    refine (IsZero.iff_id_eq_zero Q).mpr (F.map_injective ?_)
    rw [← cancel_epi (f ≫ p), z, zero_comp, zero_comp]
  rw [elen_of_isZero v, ENNReal.toReal_zero] at l
  exact lt_irrefl _ l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
