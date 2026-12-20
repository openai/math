module
public import OAI.NumberTheory.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

open XTR

variable {G : Scale} {k : Sig G}

/-- Client's test for an approximation to an XTR output. A trial is given by
an array of cuts, with quality measured by
* whether certain signals (`emit`) are allowed cuts, and
* how small the penalty is.

For each recipient, XTR output must give a perfect trial. Then require
stacking to behave well even on imperfect trials. -/
structure Template (C : HX G k) where
  N : NSA.Obj.{0}
  [testable : Testable N]
  emit {V : C.Obj} : (N → V.Sub) → N → V.Sub
  penalty {V : C.Obj} : (N → V.Sub) → G.R
  legal_emit : Legal (@emit)
  legal_penalty : Legal (@penalty)
  stack {I : NSA.Obj.{0}} [G.Small I] {X : I → C.Obj} (h : Legal X)
    {u : ∀ i, N → (X i).Sub} (hu : Legal u)
    {Y : C.Obj} (α : (Πₕ i, X i) ≃ₕ Y) :
    let w : N → Y.Sub := fun t => α.hom.image (.pi (fun i => u i t))
    (∀ t, emit w t = α.hom.image (.pi (fun i => emit (u i) t))) ∧
      penalty w ≤ Scale.sum (fun i => penalty (u i))
  lift (P : Recipient C) : Output P →
    ∃ (V : C.Obj) (ok : V.Sub → Prop) (u : N → V.Sub),
      P V ok ∧ Legal u ∧ (∀ t, ok (emit u t)) ∧ penalty u ≤ 0

attribute [instance] Template.testable
attribute [legal] Template.legal_emit Template.legal_penalty

end OAI.NumberTheory.EllipticRank.Flux
