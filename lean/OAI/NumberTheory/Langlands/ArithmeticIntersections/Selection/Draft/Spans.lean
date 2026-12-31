module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft

/-!
# Selection as a spanning condition

We eventually obtain a draft whose printed points cover, in particular,
these families. We do not need any surjectivity or spanning claim at
evaluations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft

open Arith ProbabilityTheory EN

variable {B : Base} {K : LabelKit} {o : Loom K}
    [HaveSys] [LengthComplete B.R.G] {S : Stage B o}

structure Spans (D : Draft S) : Prop where
  line (t A) : (D.gen t).line A = S.anchor t A
  wovenGen {A} (x : State D.sky.gen A) : S.Woven (fun t => D.gen t x)
  wovenLoc (v) {A} (x : State (D.sky.loc v) A) : S.Woven (fun t => D.loc t v x)
  gen {A} (x : ∀ t, B.R.generic (S.row t A)) (hw : S.Woven x)
      (hp : ∀ t, GeoParallel ((D.gen t).line A) (x t))
      (hg : ∀ t, displacement 0 (x t) = gaussianReal 0 (dist (x t) 0 ^ 2).toNNReal) :
    ∃ y, ∀ t, D.gen t y = x t
  loc (v : B.R.Place) {A} (x : ∀ t, v.system (S.row t A)) (hw : S.Woven x)
      (hp : ∀ t, GeoParallel ((D.loc t v).line A) (x t))
      (hg : ∀ t, ∀ᵐ ω ∂v.law, displacement 0 (v.sections.rep (x t) ω) =
        gaussianReal 0 (dist (v.sections.rep (x t) ω) 0 ^ 2).toNNReal) :
    ∃ y, ∀ t, D.loc t v y = x t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft
