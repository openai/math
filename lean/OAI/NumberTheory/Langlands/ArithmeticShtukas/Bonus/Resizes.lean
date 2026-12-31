module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.VariableStock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.RaiseHub
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Spread
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Width law for a bonus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}

def Bonus.Resizes (v : Variable L G.script Multiplier) (m : Seal.Mode)
    (B : Bonus (bareDepot L m) (v.stock G)) : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {p : Spark g} {A : Face} {i : G.Pad U},
    p.Short → G.Works p A i →
    ∀ {d e : I → Multiplier} {r}, WidthRatio d e r → ∀ ν,
    ((v.pair d e).raiseHub m p.face i).pull (B.read e ν p A i) =
      r • B.read d ν p A i

variable {m : Seal.Mode}
variable {I : Type} {U : UFrame I}

variable {p : Spark g} {A : Face}
variable {v : Variable L G.script Multiplier}

namespace Bonus

variable {B C : Bonus (bareDepot L m) (v.stock G)}

lemma spread_resize (hb : B.Resizes v m) (hc : C.Resizes v m)
    (f : ℂ →L[ℝ] ℝ) {d e : I → Multiplier} {r} (q : WidthRatio d e r)
    (ν : I → Multiplier) {i : G.Pad U}
    (hp : p.Short) (hi : G.Works p A i) :
    ((v.pair d e).raiseHub m p.face i).pull (B.spread C f e ν p A i) =
      r • B.spread C f d ν p A i := by
  funext X
  let H := (v.pair d e).raiseHub m p.face i
  change f (H.pull (B.read e ν p A i) X - H.pull (C.read e ν p A i) X) =
    r • f (B.read d ν p A i X - C.read d ν p A i X)
  rw [← f.map_smul, smul_sub, hb hp hi q ν, hc hp hi q ν]
  rfl

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
