module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Armed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank

/-!
# Data for packing a scalar bead into the unit

Independent auxiliary property `Replete`: a root bead contains
the unit as a retract with support extended to the pool.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Pack Log _root_.CategoryTheory CategoryTheory

variable (C : Context)

/-- Packing kit for a bead specification. -/
structure Kit (s : Bead.Spec) where
  win : Pool C → Window C.R.A
  armed : Armed C.R.W.plotA C.R.palette.live win
  patch (P) : Patch (win P) (fun n => (s.on C (P.root n)).S) (Raw.unit _)
  align : Aligned C.R.W.plotA C.R.palette.live win
    (fun P n => (s.on C (P.root n)).S) (fun _ => Raw.unit _) patch
  tight : Tight C.R.W.plotA (C.R.W.logRankA C.R.W_dim) (rows win)

/-- Repleteness: after enlarging the support, root bead contains the
unit (uniformly in the pool). -/
def Replete (s : Bead.Spec) : Prop :=
  ∃ (i : ∀ P : Pool C, Raw.unit _ ⟶ (s.on C P.head).S)
    (r : ∀ P : Pool C, (s.on C P.head).S ⟶ Raw.unit _),
    C.R.W.plotA.Shows (.basic 0) (fun P => C.R.palette.live P.supp) i ∧
    C.R.W.plotA.Shows (.basic 0) (fun P => C.R.palette.live P.supp) r ∧
    ∀ P, i P ≫ r P = 𝟙 _

structure FullKit (s : Bead.Spec) extends Kit C s where
  creates : Creates C.R.W.plotA C.R.palette.live win

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
