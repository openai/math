module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver.Mic
public import OAI.NumberTheory.Langlands.Jensen.Debt

/-!
# Reception flue to a literal node sample
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Filter Jensen
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Receiver

variable (H : Receiver R i) (e : P.Sample i)

def flue : Flue (D := fun n => (P.K n).cat) P.V.f Prod.snd (fun j => (seed e j).src) (H.site e) where
  Link a A := { _u : Unit // R.Rep a A }
  Rel k := H.Hears e k.2

lemma legal : (H.flue e).Legal where
  tends := Hears.gap_lim
  sh := Hears.sh
  inf := Hears.meet
  mul k l := ⟨⟨(),R.rep_mul k.2 l.2⟩, fun _ _ _ _ hx hy => Hears.mul hx hy⟩

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
