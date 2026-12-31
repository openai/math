module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Data
public import OAI.NumberTheory.Langlands.AdeleMap
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal

/-!
# Characterization of the idèlic twist

Used over a Galois number field. Check on split coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.BandData

open Matrix

variable {ι κ J E : Type} [Fintype ι] [DecidableEq ι] [Field E] [NumberField E]
variable (D : BandData ι κ J E)

def coeff : GL ι (Adele E) :=
  GeneralLinearGroup.map (algebraMap E (Adele E)) D.lines.coeff

variable [Fintype κ] [Fintype J]

def chars (x : J → Idele E) (i : ι) : Idele E :=
  ∏ j, ∏ σ : Gal(E/ℚ), Idele.map σ.toRingHom (x j) ^
    D.bands.mult j ((D.lines.perm σ)⁻¹ i)

/-- Positivity of moving multiplicities and correctness of twist.
Local splitting conditions at donors separate. -/
structure Valid : Prop where
  good : D.bands.Good
  diag (x : J → Idele E) :
    D.coeff * GeneralLinearGroup.map (Adele.map (algebraMap ℚ E)) (D.twist x) =
      _root_.OAI.NumberTheory.Langlands.LatticeModifications.gdiag (D.chars x) * D.coeff

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.BandData
