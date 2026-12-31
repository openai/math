module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Cord
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Rep.Central
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Reads

/-!
# The compensated leg for a pair of reads
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
open Matrix
open scoped Ac Scalar
variable {C : Ac.{0}} [Scalar C] [Tensor C] {D B : C}
variable [TensorScalar C] {O : C} (s : Reads d D B)

theorem Reads.central (r : s.z.R) : Rep.Central s.y.op (s.z.op r) where
  own a := by
    rw [Rep.left_apply, ← s.op_right]
    exact Rep.over s.z.op r _
  swap {Z} Q h := by
    have e : under D Q ≫ₐ Z ◁ₐ s.z.op r = Z ◁ₐ s.z.op r ≫ₐ under D Q :=
      (s.commutation Q h r).eq.symm
    let σ := Leg.swap Z D B
    change (σ.hom ≫ₐ D ◁ₐ Q ≫ₐ σ.inv) ≫ₐ _ =
      _ ≫ₐ σ.hom ≫ₐ D ◁ₐ Q ≫ₐ σ.inv at e
    have e' := congrArg (fun f => σ.inv ≫ₐ f ≫ₐ σ.hom) e
    rw [Leg.slide_eq, Mor.seq_assoc, Mor.seq_assoc]
    simpa [Mor.seq_assoc] using e'

variable [TorsionLaws]
variable {W : Width d} {K J : Type} [Fintype K]
variable {f : K → Param d → K0} {g : J → Param d → K0}

namespace Fan
variable (F : Fan W f g)

/-- A leg. -/
def leg (u : s.z.Rˣ) (a : K → Mor O D) (j : J) (t : Param d) : Leg B O D :=
  F.cord s.z.op (s.z.seat.push (minus d)) (fun k => a k ▷ₐ B) j t ≫ₐ s.z.op u

variable (u : s.z.Rˣ) (a : K → Mor O D) (j : J)

omit [TensorScalar C] in
theorem based_leg : Based F.cloud (F.leg s u a j) :=
  (F.based_cord ..).post _

theorem central_leg (t : Param d) : Rep.Central s.y.op (F.leg s u a j t) :=
  (Rep.Central.sum (fun _ => (Rep.Central.sum (fun _ =>
    (Rep.central_pure s.y.op _).seq (s.central _))).smul _)).seq (s.central _)

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
