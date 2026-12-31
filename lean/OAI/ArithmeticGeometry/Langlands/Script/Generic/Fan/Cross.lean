module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Leg
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Payload

/-!
# A bundled crossing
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
variable [TorsionLaws] {W : Width d} {K : Type} [Fintype K] {f : K → Param d → K0}

namespace Fan

variable {g : Seed W} (F : Fan W f g.f) (u : s.z.Rˣ) (a : K → Mor O D)

/-- Bundle the legs into a single cross. -/
def cross (t : Param d) : Leg B O (Vec g.J D) :=
  ∑ j, F.leg s u a j t ≫ₐ bipro.incl (fun _ => D) j ▷ₐ B

omit [TensorScalar C] in
theorem based_cross : Based F.cloud (F.cross s u a) :=
  Based.sums fun _ => (F.based_leg ..).post _

theorem central_cross (t) : Rep.Central s.y.op (F.cross s u a t) :=
  Rep.Central.sum fun _ => (F.central_leg ..).seq (Rep.central_pure s.y.op _)

omit [TensorScalar C] in
theorem cross_proj (j : g.J) (t) :
    F.cross s u a t ≫ₐ proj D j ▷ₐ B = F.leg s u a j t := by
  simp only [cross, Mor.sum_seq, Mor.seq_assoc, ← wr_seq, proj]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro i ne
    simp [bipro.incl_proj_ne _ ne]

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
