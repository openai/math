module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

/-!
# PMat with sensor tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

namespace Sonde
variable (s : Sonde R b B) (D : Dial b I T)

def tw : TMap T (STw s.p I) :=
  TMap.ofHom ((STw.ofTT s.p).comp (D.eval s.i))

omit [R.World] [IsOrderedAddMonoid T] in
@[simp] lemma tw_apply (d : T) :
    s.tw D d = STw.ofTT s.p (D.eval s.i d) := rfl

omit [R.World] in
lemma rays_tw : (s.tw D).Rays D.rays s.sense.rays :=
  (D.rays_eval s.i).trans (STw.ofTT_rays s.p)

end Sonde

variable [Finite I] [LinearOrder I] {D : Dial b I T}


/-- Sheaf category on an integral plot. -/
abbrev Room (R : Realization) [R.World] (B : α → AxBlock ℝ I) (_D : Dial b I T) :=
  Sh I T (Obj (House R b B))

/-- Sheaf category at a sensor. -/
abbrev Sonde.Room (s : Sonde R b B) :=
  Sh I (STw s.p I) (Obj s.sense.P)


/-- Integral PMat with comparisons to all sensor PMats. -/
@[ext]
structure Scan (D : Dial b I T) (X : Room R B D) (Y : ∀ s : Sonde R b B, s.Room) where
  pm : IsPMat D.rays X
  pmSense : ∀ s, IsPMat s.sense.rays (Y s)
  test (s : Sonde R b B) : Txn (Obj.change s.change) (s.tw D) X (Y s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
