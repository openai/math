module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs

/-!
# Score and the energy formula
-/

public section

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

open Set (Iic)

class EnergyAPI : Prop where
  energy {C : Sheet} [C.Ab] [C.Length] [C.Complete]
      {X : C.Ob} {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : Label X.End α} {D : Deg C.Cut ℝ} {s} :
    L.Scored D s → D.Law →
    (D.comap (Subtype.val : Iic X.full → _)).energy =
      ↑(∫⁻ x, ENNReal.ofReal (s x ^ 2 / 2) ∂L.law)
  energy_of_memLp {C : Sheet} [C.Ab] [C.Length] [C.Complete]
      {X : C.Ob} {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : Label X.End α} {D : Deg C.Cut ℝ} {s} :
    L.Scored D s → D.Law → MemLp s 2 L.law →
    (D.comap (Subtype.val : Iic X.full → _)).energy =
      ↑(∫ x, s x ^ 2 / 2 ∂L.law : ℝ)
  small {C : Sheet} [C.Ab] [C.Length] [C.Complete]
      {X : C.Ob} {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : Label X.End α} {D : Deg C.Cut ℝ} {s} :
    L.Scored D s → D.Law →
    ((D.comap (Subtype.val : Iic X.full → _)).Small ↔ MemLp s 2 L.law)

export EnergyAPI (energy energy_of_memLp small)

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
