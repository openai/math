module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist.Raise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# The branch selected by a shade
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade

open P2

variable {F : Level} (s : Shade F) (v : FPlace F)

def branch : s.K →+* CPlus v.p :=
  (CPlus.embed v).comp s.τ.toRingHom

theorem norm_branch (x : s.K) :
    ‖s.branch v x‖ = v.abs (s.τ x) := CPlus.norm_embed v _

def beta (j : ℤ) : Twist (Ink v.p) F :=
  Twist.raise (Ink v.p) s.incl.toRingHom (Ink.beta j (s.branch v))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade
