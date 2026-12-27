module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Graded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.RealizeLoom

/-!
# Realizations on the Betti cohomology of a diagram or variety
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

/-- Realization on total cohomology. -/
@[no_expose] noncomputable def realize : Rzn ((D.pt (arch b)).B ℚ) := by
  exact (D.allot b).val

theorem graded_realize : (D.realize b).Graded := by
  exact (D.allot b).property.graded

/-- Realization on degree `i` cohomology. -/
def realizeN (i : ℤ) : Rzn (((D.pt (arch b)).B ℚ).slice i) :=
  (D.graded_realize b).slice i

end Dia

namespace QP

variable (X : QP R) (b : R →+* Qbar)

/-- Realization on total cohomology. -/
abbrev realize : Rzn (Betti (X.pt (arch b)) ℚ) :=
  (Dia.of X).realize b

/-- Realization on degree `i` cohomology. -/
abbrev realizeN (i : ℤ) : Rzn ((Betti (X.pt (arch b)) ℚ).slice i) :=
  (Dia.of X).realizeN b i

end QP

namespace Rzn

/-- Geometric generator (explicit API). -/
def Obj.IsGenerator (A : Obj) : Prop :=
  ∃ (X : QP Qbar) (i : ℤ), A = (X.realizeN (.id _) i).pack

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
