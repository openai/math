module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Sense

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open SharedCat P2 P3

/-- Unary twist from an ordinary-wire pole (one physical axis). -/
def STw.path (p : Nat.Primes) : Pole →+o STw p Unit :=
  (STw.ofTT p).comp (LegTwist.unary ())

lemma STw.path_apply (p : Nat.Primes) (d) :
    path p d = ofTT p (LegTwist.unary () d) := rfl

namespace Sense

variable {R : Realization} {p : Nat.Primes} (S : Sense R p Unit)

/-- Actual physical axis. -/
abbrev dir : ℝ := (S.B.k ()).val

open _root_.CategoryTheory CategoryTheory Log
variable [R.World]

/-- Pass from integral unary supported projectives to sensor projectives. -/
abbrev breezeOver : RawOver (R.palette {S.dir}) ⥤ S.P :=
  RawOver.baseChange (R.reduce (p.val ^ S.n)) (fun _ h =>
    (R.refine p).reduce_mem S.B S.n _
      (R.palette.mono (Set.singleton_subset_iff.mpr (S.B.ord.mem ())) h))

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
