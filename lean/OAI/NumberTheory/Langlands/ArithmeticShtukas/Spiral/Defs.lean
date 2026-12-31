module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttles
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic.Order
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Runner.Run
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy

/-!
# Arithmetic turn packets

Successful normalized turn states at each donor, with Satake
parameters based at its place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Cyclic FundamentalCurve
open scoped Flume Shuttles

variable [HaveLocale] [Flume] [Shuttles]
variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
variable {F : Type} [Field F] [NumberField F]

structure Spiral (g : Config F) (P : PlaceTower) (T : Tower B)
    (a : Basic F g.n g.b) extends a.Garland where
  run (d : Donor T.K) (hd : d.p ∉ g.S₀) :
    TurnStates g.d (toGarland.roots d) (markedTurns ((g.scope P d hd).setting Unit).wtRep)
  success (d : Donor T.K) (hd : d.p ∉ g.S₀) :
    Successful g.setup.hn _ ((g.scope P d hd).weightsUnit (a.weight (g.scope P d hd))) (run d hd)

namespace Spiral

variable {g : Config F} {P : PlaceTower} {T : Tower B} {a : Basic F g.n g.b} (e : Spiral g P T a)

/-- Parameter galaxy for the orbit compensation. -/
def galaxy : Galaxy g T.K where
  roots := e.roots
  orbit d hd := (e.run d hd).orbit

lemma ordered (d : Donor T.K) (hd : d.p ∉ g.S₀) (σ : g.Emb) :
    Finset.univ.val.map (fun i => (e.roots d σ i : ℂ)) =
      a.roots ((g.scope P d hd).above σ) :=
  e.toGarland.ordered P d hd σ

end Spiral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
