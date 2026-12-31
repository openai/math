module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalPull
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
import OAI.NumberTheory.Langlands.JensenReg
import OAI.NumberTheory.Langlands.Rack.RestrictSlot

/-!
# Negative sign under arithmetic pullback, ordinary or evaluated
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open ArithmeticIntersections Rack Jensen

variable {R : Arith} [LMS.CompletionTheory.{0}] [R.Complete]
    {v : R.Place} {A B : Row R.B} {i : Mor A.bdl.obj B.bdl.obj}
variable {Ω : Type*} {J : JensenTest Ω}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {U : Set (BLine K)}

lemma Rack.Signed.arith_pull {g : Gens v.system Ω} {y : Ω → v.system B}
    (hy : Signed J v.system g .neg y) (hi : i.SatMono) :
    Signed J v.system g .neg (fun z => v.pull hi (y z)) :=
  hy.restrictSlot (v.pull_slot hi)

lemma Jensen.SignedOn.arith_pull {g : Gens v.system K} {y : K → v.system B}
    (hy : SignedOn v.system U g .neg y) (hi : i.SatMono) :
    SignedOn v.system U g .neg (fun z => v.pull hi (y z)) :=
  ⟨hy.reg.map (LMS.RestrictSlot.lipschitz (v.pull_slot hi)),
   fun hb T => (hy.signed hb T).arith_pull hi⟩

variable [LMS.RevalueAPI.{0}] {e : v.Eval}

lemma Rack.Signed.eval_pull {g : Gens e.system Ω} {y : Ω → e.system B}
    (hy : Signed J e.system g .neg y) (hi : i.SatMono) :
    Signed J e.system g .neg (fun z => e.pull hi (y z)) :=
  hy.restrictSlot (e.pull_slot hi)

lemma Jensen.SignedOn.eval_pull {g : Gens e.system K} {y : K → e.system B}
    (hy : SignedOn e.system U g .neg y) (hi : i.SatMono) :
    SignedOn e.system U g .neg (fun z => e.pull hi (y z)) :=
  ⟨hy.reg.map (LMS.RestrictSlot.lipschitz (e.pull_slot hi)),
   fun hb T => (hy.signed hb T).eval_pull hi⟩

end OAI.NumberTheory.Langlands
