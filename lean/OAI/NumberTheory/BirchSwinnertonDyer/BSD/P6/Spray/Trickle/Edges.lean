module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.ReadingLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Cross.Endow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open _root_.CategoryTheory CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Drop Sing
open Vista (qq)

variable {p : Nat.Primes} {Y : QP ℚ}

/-- View a sheet at p. -/
abbrev vein (z : Sheet p Y qq.emb) (g : Gp p) : Stack p qq.emb Y :=
  fun n => z n ((ratPlace p).loc g)

lemma flows {z : Sheet p Y qq.emb} (whole : Whole z) (g : Gp p) :
    Flows (vein z g) :=
  fun _ => whole.step ..

lemma level {z : Sheet p Y qq.emb} (whole : Whole z) (g : Gp p) :
    Level (vein z g) 1 :=
  fun _ => whole.deg ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
