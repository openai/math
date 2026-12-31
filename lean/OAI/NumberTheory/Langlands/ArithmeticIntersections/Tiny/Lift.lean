module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver
public import OAI.NumberTheory.Langlands.LMS.Subsystem

/-! # Slicing at the receiver: API -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}


structure Slice (H : Receiver R i) (sub : ∀ j : P.Ix i, j.src.Subsys) where
  center (j) : (sub j).system.Section
  at_ref (j A) : (sub j).incl (center j A) = j.ref A
  S (j : P.Ix i) : LMS (P.K j.n).cat
  f (j) : Resize (center j) 1 (S j)
  site : P.Sample i → LMS L.cat
  lim (e) : VLimit H.rows (fun r => S (seed e r)) (site e)
  inc (e) : (site e).Embedding (H.site e)
  strong (e) {a A} (ha : H.rows.Rep a A)
      (x : ∀ r, (sub (seed e r)).system (a r)) (z) :
    ((H.lim e).row ha).Strong (fun r => H.f _ ((sub _).incl (x r))) z ↔
      ∃ z', ((lim e).row ha).Strong (fun r => f _ (x r)) z' ∧ inc e z' = z

class Slicing : Prop where
  slices {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
    {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I} {R : Printer P L}
    (H : Receiver R i) (sub : ∀ j : P.Ix i, j.src.Subsys)
    (h : ∀ j A, (sub j).has (j.ref A)) : Nonempty (Slice H sub)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
