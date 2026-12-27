module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Induce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# L-function compatibility for Weil restriction

In the half-plane of convergence.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable (K : Type) [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
  (A : AV L)

theorem res_euler :
    (A.res K).euler = A.euler.induce K := by
    funext v
    let := padicComplex (auxPrime v)
    let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
    have he := frobPoly_equiv true (A.toGS.resCoindVpC (auxPrime v) i) v
    rw [frobPoly_coind] at he
    refine he.trans (Finset.prod_congr rfl fun w _ => congrArg _ ?_)
    have hp : v.p = w.val.p :=
      (congrArg FPlace.p w.property).symm.trans (w.val.p_below K)
    have haux : auxPrime v = auxPrime w.val :=
      congrArg (fun p => (exists_ne p).choose) hp
    exact congrArg (fun p =>
      letI := padicComplex p
      frobPoly true (A.ρVC p) w.val) haux

theorem res_L {s : ℂ} (hs : 3 / 2 < s.re) :
    (A.res K).L s = A.L s := by
    rw [AV.L, AV.L, res_euler]
    apply Euler.Good.L_induce _ A.eulerCompatible.good
    simp
    linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
