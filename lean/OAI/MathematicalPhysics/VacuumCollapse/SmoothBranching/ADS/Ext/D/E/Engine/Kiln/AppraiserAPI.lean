module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil

/-!
# Settlement appraisal

F D9. Speaking about one wage step with an incumbent, escrow and
reserves as in `Grant`.

* `Launch`: regularity and prices of the new launches, of the primary
  response and of the investment.
* `Prediction`: prediction in the ideal variables. The old part close
  to the incumbent, the fresh respecting part known through primaries.
  With investment in place, host violations agree to high precision with
  what the transactions bill; fresh violations nearly vanish. For optics
  the violations are as if only the reserve full terms contributed.

`Appraisal` collects the interface, under premises on the office to be
supplied later.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}
variable (o : Office b)

section
variable (j : ℕ) (u : Packet b.page) (s : Stars o.a) (esc : Escrow o.a)

structure Launch : Prop where
  contract : ((Age.wage j true).showing o.toJar).Contract (ignite o j esc)
  pair : (ignite o j esc).Pair (ignite o j esc)
  support {k} : ignite o j esc k ≠ 0 →
    k.r.node.Active j ∧ Age.Ap b (j + 0.1) (o.a.y k.c)
  price : Price (b.pay j (1 + 0.17 / Rung.order)) (ignite o j esc)
  spark_contract : ((Age.wage j true).showing o.toJar).Contract (spark o j s esc)
  spark_pair : (spark o j s esc).Pair (spark o j s esc)
  spark_fresh {k} : spark o j s esc k ≠ 0 → j ≤ k.r.node.date.val
  spark_price : Price (b.pay j (1 + 0.17 / Rung.order)) (spark o j s esc)
  hp : Chalet o (.wage j true) (.fresh j) (premiere o j u s esc)
  hp_off : off o (premiere o j u s esc) = 0
  hp_real : companion (premiere o j u s esc) = premiere o j u s esc
  hp_price : Price (b.pay j (1 + 0.14 / Rung.order)) (premiere o j u s esc)
  debt : Chalet o (.wage j true) (.fresh j) (invest o j esc)
  debt_next : keep (.weak (j+1)) (invest o j esc) = invest o j esc
  debt_off : off o (invest o j esc) = invest o j esc
  debt_real : companion (invest o j esc) = invest o j esc
  debt_choke {a z} : invest o j esc a z ≠ 0 → Age.Choke o.a j z.2
  debt_price : Price (b.pay j (Rung.order - 1 + 0.37)) (invest o j esc)

structure Prediction (x : Packet b.page) : Prop where
  host : Price (b.pay j (Rung.order + 0.92))
    (keep (.host j) (off o (pressure o x)) - gross o j u esc)
  fresh : Price (b.pay j (Rung.order + 0.244))
    (keep (.fresh j) (off o (pressure o x)))
  ticket {p} : Walk b p → ∀ w, Price (b.pay j (Rung.order + 0.33))
    (feeZ b (ticket o x - ticket o 0 - bids o j u s) w p)

end

/-- Empty transactions. -/
def emptyEscrow {a : Atlas b} : Escrow a := fun _ => (0, 0)

structure Appraisal : Prop where
  empty {j : ℕ} {u : Packet b.page} : 0 < j → j ≤ Rung.steps b.page → Incumbent o j u →
    Cleared o j u emptyEscrow ∧ ignite o j emptyEscrow = 0 ∧
    invest o j emptyEscrow = 0 ∧ gross o j u emptyEscrow = 0
  launch {j u s esc} : Grant o j u s esc → Launch o j u s esc
  predict {j u s esc v w} : Guess o j u s esc v w →
    Prediction o j u s esc (v + w + invest o j esc)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
