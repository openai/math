module

public import OAI.NumberTheory.BSD.C11.B.Initial.Table
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.BSD.C05.Sep.PermCost

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.Table

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

/-- The value on a simple flag of the covariance test in the h-block. -/
def htrace (T : Table) (q : QHerm Bool) {L : Type*} [RankLat L]
    (D : QDegree T.Ax L) (F : ShaFiniteness.F L) : ℝ :=
  T.scale q ^ 2 * ∑ i, spread (D.probe (QCol.e i)).d F

structure Seed (T : Table) {C : Stage} [C.Full] {X : C.Obj} {lanes : T.Row → C.Obj}
    (q : QHerm Bool) (D : QDegree T.Ax X.Cut) (split : X ≅ₒ C.pi lanes)
    (F : X.Flt) (n : ℕ) (K ε : ℝ) : Prop where
  simple : Simple F
  reg (t : ℝ) : D.reg (cut F t)
  cap : InCap (-(K * √n)) (K * √n) F
  pooled : (n : ℝ) / K ≤ (sectors lanes).pooled n T.π (split.mapF F)
  cost : permCost T.π (split.mapF F) ≤ K
  lower : -(ε * √n) ≤ T.htrace q D F

end OAI.NumberTheory.BSD.C11.Table
