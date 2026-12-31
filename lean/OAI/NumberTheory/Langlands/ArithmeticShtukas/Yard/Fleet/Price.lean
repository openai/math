module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Cameo

/-!
# Price at endpoint

Mark an ambient cut, or price a payload cut via its coefficient
chart. Either unstaked or with a left spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)
variable (g : PIT.Grade) (X : q.N)

abbrev BoardD := Sb (q.dv w (q.coeff g))
abbrev BoardA := q.Bags w (q.coeff g)
abbrev FareD := Sb ((q.D.eye w).eval (q.gearD.v g))
abbrev FareA := ∀ i, Sb ((q.A.eye w).eval ((q.gearA i).v g))

abbrev cameoD := q.CD.cameo (q.D.eye w).eval g
abbrev cameoA (i) := (q.CA i).cameo (q.A.eye w).eval g

def markD (p : q.BoardD w g) : Sb (q.Plain w g) :=
  q.wash w _ p

def markA (p : q.BoardA w g) : Sb (q.Plain w g) :=
  q.ship w (q.coeff g) p

def priceD (p : q.FareD w g) : Sb (q.Plain w g) :=
  q.markD w g ((q.cameoD w g).pull p)

def priceA (p : q.FareA w g) : Sb (q.Plain w g) :=
  q.markA w g (fun i => (q.cameoA w g i).pull (p i))

def markDs (p : q.BoardD w g) : Sb (q.Room w X g) :=
  q.wash w _ ((q.D.socket w).lcyl X p)

def markAs (p : q.BoardA w g) : Sb (q.Room w X g) :=
  q.ship w (X ⊗ₒ q.coeff g) (fun i => (q.A.socket w).lcyl (q.each X i) (p i))

def priceDs (p : q.FareD w g) : Sb (q.Room w X g) :=
  q.wash w _ ((q.plateD w X g).q.pull ((q.D.socket w).lcyl X p))

def priceAs (p : q.FareA w g) : Sb (q.Room w X g) :=
  q.ship w (X ⊗ₒ q.coeff g) (fun i =>
    (q.plateA w X g i).q.pull ((q.A.socket w).lcyl (q.each X i) (p i)))

def stake (p : Sb (q.Plain w g)) : Sb (q.Room w X g) :=
  (q.E.socket w).lcyl X p

lemma gap_stake (p p') :
    gap (q.stake w g X p) (q.stake w g X p') = gap p p' * q.D.B.rank X := by
  rw [← q.rank]
  exact (q.E.socket w).gap_lcyl X p p'

lemma rk_stake (p) : rk (q.stake w g X p) = rk p * q.D.B.rank X := by
  rw [← q.rank]
  exact (q.E.socket w).rk_lcyl X p

lemma stake_sup (p p') :
    q.stake w g X (p ⊔ p') = q.stake w g X p ⊔ q.stake w g X p' :=
  (q.E.socket w).lcyl_sup X p p'

lemma stake_inf (p p') :
    q.stake w g X (p ⊓ p') = q.stake w g X p ⊓ q.stake w g X p' :=
  (q.E.socket w).lcyl_inf X p p'

lemma markDs_eq (p) : q.markDs w g X p = q.stake w g X (q.markD w g p) :=
  q.wash_lcyl w X p

lemma markAs_eq (p) : q.markAs w g X p = q.stake w g X (q.markA w g p) :=
  (q.ferry w).lcyl (q.coeff g) p X

lemma priceDs_eq (p) : q.priceDs w g X p = q.stake w g X (q.priceD w g p) :=
  (congrArg (q.wash w _)
    (q.CD.chart_cameo (q.D.socket w) X g p)).trans (q.markDs_eq w g X _)

lemma priceAs_eq (p) : q.priceAs w g X p = q.stake w g X (q.priceA w g p) :=
  (congrArg (q.ship w (X ⊗ₒ q.coeff g)) (funext fun i =>
    (q.CA i).chart_cameo (q.A.socket w) (q.each X i) g (p i))).trans (q.markAs_eq w g X _)

lemma size_markD (p) : rk (q.markD w g p) = rk p :=
  q.rk_wash w p

lemma size_markA (p : q.BoardA w g) :
    Filter.Tendsto (fun i => rk (p i)) q.U.f (nhds (rk (q.markA w g p))) :=
  (q.ferry w).size (q.coeff g) p

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
