module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs

/-!
# Costs on measurable phase sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} [Fintype I] [LinearOrder I] {p : Primes}

/-- Parameters for costs on a pair of sectors. -/
structure Focus (P : Box I p) (x y : I) (U V : Set (Phase p)) : Prop where
  active : P.active = Set.univ
  ne : x ≠ y
  left : MeasurableSet U
  right : MeasurableSet V
  src : (P.d x).val.Supported U
  tgt : (P.d y).val.Supported V

/-- Price factor for spectators. -/
def factor (c : ℝ) (P : Box I p) (x y : I) : ℝ≥0∞ :=
  ENNReal.ofReal (c * ∏ i ∈ (Finset.univ.erase x).erase y, mass (P.d i).val)

def Paid (d : Stop p) (U : Set (Phase p)) (F : Level) (e f : Rx) : Prop :=
  ∀ᵐ φ, φ ∈ U → P2.cost F (φ.place.1.res F) e f ≤ ENNReal.ofReal (d.val φ)

/-- Joint phase length for an edge and a pin, second phase taken outermost. -/
def one (U V : Set (Phase p)) (E : Cut Seam) (d : Stop p) : ℝ≥0∞ :=
  ∫⁻ ψ in V, ∫⁻ z in {z : TimeAxis | z • ψ ∈ U},
    ENNReal.ofReal (E.val z) * ENNReal.ofReal (d.val ψ)

/-- Joint phase length for two edges. -/
def two (U V : Set (Phase p)) (F : Level) (E Q : Cut Seam) : ℝ≥0∞ :=
  ∫⁻ ψ in V, ∫⁻ z in {z : TimeAxis | z • ψ ∈ U},
    ENNReal.ofReal (E.val z) * ENNReal.ofReal (potential F (ψ.place.1.res F) Q.val (F.resTime z))

/-- Disjoint active colours at a level. -/
structure Dyad (F : Level) (E Q : Cut Seam) : Prop where
  ck : E.val.Compact
  ck' : Q.val.Compact
  lvl : E.val.AtLevel F
  lvl' : Q.val.AtLevel F
  diff (x y : F.Time) : 0 < E.val.down F x → 0 < Q.val.down F y → x.g ≠ y.g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
