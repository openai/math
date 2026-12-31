module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery.RecoveryText

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open Arith Recovery

/-- Any realization; on its frame itself and the frame in any strong extension.
The validity assumptions here are in particular met in the recovery theorem:
there the frames are Ground in both cases. -/
def ArcPlan {I : Type} (c : Clock I) {R : I → Arith}
    (J : (i : I) → Ribbon (R i).B) : Prop :=
  ∀ {A : Arith} [Full A] {p : Passage c.U R A} {F : Frame c A.B}
    (_ : F.Realization J p),
    (∀ h : F.generic.Valid, Arc h) ∧
    ∀ {S : Arith} [Full S] (m : Map A S) (_ : m.Strong)
      (h : (F.push m.bundleT).generic.Valid), Arc h

/-- D:curve, D:star target. The settings include both variants
in the recovery theorem, in particular D's rescaling. -/
def ArcBoth : Prop :=
  ∀ {D : Arith} [Full D] (J : Ribbon D.B) (_ : J.Valid)
    {I : Type} (c : Clock I),
    ArcPlan c (R := fun _ => D) (fun _ => J) ∧
    ∀ v : I → Speed,
      ArcPlan c (R := fun i => D.scale (v i)) (fun i => pulled J (v i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
