module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.AbelSb

/-!
# Polynomial kernels on the displacement parameter
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
/-- Homogeneous polynomial family of arrows. -/
def Poly (W : Width d) {V : Type*} [AddCommGroup V] [Module K0 V]
    (p : Param d → V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Param d → K0) (v : I → V),
    (∀ i, f i ∈ gamma W) ∧ ∀ c, p c = ∑ i, f i c • v i

variable {C : Ac} [Scalar C] [Abel C]

/-- Cut out by finitely many homogeneous polynomial equations
(of possibly different nonnegative widths). -/
inductive Cut {X : C} : (Param d → Sb X) → Prop where
  | const (S : Sb X) : Cut (fun _ => S)
  | ker {Y : C} {W : Width d} {p : Param d → Mor X Y} :
      W.Nonneg → Poly W p → Cut (fun c => (p c).ker)
  | inf {S T} : Cut S → Cut T → Cut (fun c => S c ⊓ T c)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
