module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ReturnJ
public import OAI.NumberTheory.Langlands.ExpandSys
public import OAI.NumberTheory.Langlands.Port.PortPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.ExpandTensor
import OAI.NumberTheory.Langlands.MegaLaws

/-! # Array pricing and port transport -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Packet Mat

variable {R : Arith}

namespace Port

/-- Bundle-port lift to arrays. -/
noncomputable abbrev arrayB {A B : R.Bundle} (p : BPort A B) (d : Mat) :
    BPort (A.array d) (B.array d) :=
  liftPort A.arrays B.arrays p d

theorem cut_arrayB {A B : R.Bundle} (p : BPort A B) {d : Mat} (x : A.arrayPP.pred d) :
    (p.arrayB d).cut (A.arrayCut d x) = B.arrayCut d (p.arrayPP x) :=
  ((p.arrayB d).genTensor_cut _).symm

end Port

variable [LMS.CompletionTheory.{0}]

theorem ArithmeticIntersections.Arith.Place.expand_sys {A B : Row R.B} (v : R.Place)
    (d : Mat) [Nonempty (Idx d)] (p : Port A.obj B.obj) (z : v.system A) :
    v.expand d (p.sys v z) =
      (p.arrayB (A := A.bdl) (B := B.bdl) d).sys v (v.expand d z) := by
  induction z using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq ((v.continuous_expand d).comp (p.continuous_sys v))
      ((Port.continuous_sys ..).comp (v.continuous_expand d))
  | ih x =>
    rw [Port.sys_pt, v.expand_pt, v.expand_pt, Port.sys_pt]
    exact congrArg (Place.Lat.pt (A := B.array d))
      (Place.Lat.expand_lat (A := A.bdl) (C := B.bdl) p x d)

namespace ArithmeticIntersections.Arith.Specialization

variable [LengthComplete R.G] {v : R.Place} (s : Specialization v) [s.Good]
    (A : Row R.B) {d : Mat} [Nonempty (Idx d)]

@[expose] noncomputable def arrayJ (z : v.system A) (u : A.bdl.arrayPP.pred d) : ℝ :=
  s.returnJ (A.array d) (v.expand d z) (A.bdl.arrayCut d u)

theorem arrayJ_one (z : v.system A) (u : A.bdl.arrayPP.pred one) :
    s.arrayJ A z u = s.returnJ A z u := by
  rw [arrayJ, v.expand_one]
  rfl

variable [LMS.JTheory.{0}]

theorem continuous_arrayJ (u : A.bdl.arrayPP.pred d) :
    Continuous (fun z => s.arrayJ A z u) :=
  (s.continuous_returnJ _ _).comp (v.continuous_expand d)

theorem arrayJ_port (B : Row R.B) (p : BPort A.bdl B.bdl)
    (z : v.system A) (u : A.bdl.arrayPP.pred d) :
    s.arrayJ B (p.sys v z) (p.arrayPP u) = (B.dim / A.dim) * s.arrayJ A z u := by
  rw [arrayJ, v.expand_sys, ← p.cut_arrayB]
  refine (s.returnJ_port (A := A.array d) (B := B.array d) (p.arrayB d) _ _).trans ?_
  rw [Row.dim_array, Row.dim_array, mul_div_mul_left _ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
  rfl

end ArithmeticIntersections.Arith.Specialization
end OAI.NumberTheory.Langlands
