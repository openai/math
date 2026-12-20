module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fields
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place

public section
namespace OAI.NumberTheory.BSD.RADCOM.NF

theorem imagElt_sq : imagElt^2 = -1 :=
  Classical.epsilon_spec (p := fun x : KB => x^2 = -1)
    (IsAlgClosed.exists_pow_nat_eq _ (by decide))

theorem fieldOK {F : NF} [IsGalois ℚ F] (h : imag ≤ F) : Tape.FieldOK F :=
  let x : imag := ⟨imagElt, le_galoisEnv _ (subset_adjoin _ rfl)⟩
  ⟨inferInstance, incl h x, Subtype.ext imagElt_sq⟩

end OAI.NumberTheory.BSD.RADCOM.NF
