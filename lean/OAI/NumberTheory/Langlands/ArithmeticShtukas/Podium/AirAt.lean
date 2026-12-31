module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Breeze

/-!
# At allowed layouts

Specialize the resize lemmas for rooms.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission Galley

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Link a o} {s : ℕ → ℕ} {F : Face}

theorem Room.Good.atLayout (h : a.Good s F) {L : Layout S} (v : L.Valid) :
    (a.years L).Grown a.U a.btn s F a.recd :=
  h.resize (a.plan L) (.of_forall fun _ => v)

namespace Link

theorem Air.atLayout (h : e.Air s F) (t : e.Adjustable) {L} (v : Allowed r L) :
    (e.shift L).Air a.btn o.btn s F a.recd o.recd 1 :=
  h.resize (t.connects v) (.of_forall fun _ => v.valid) (.of_forall fun _ => v.valid)

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
