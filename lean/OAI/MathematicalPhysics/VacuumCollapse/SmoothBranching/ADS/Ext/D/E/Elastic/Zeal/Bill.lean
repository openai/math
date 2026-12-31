module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin

/-!
# Bills at a choke

The compact-transmission problem at a choke (ADS `dann`, F.D8–9).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} (o : Office b) (j : ℕ)

/-- A return demand: compact stress packet with the appropriate support,
spectral and reality properties. -/
structure Bill (f : Packet b.page) : Prop where
  cabin : Cabin o (.wage j true) f
  supp {a z} : f a z ≠ 0 → Age.Choke o.a j z.2
  tt : tt o f = f
  host : keep (.host j) f = f
  off : off o f = f
  real : companion f = f

/-- A price, weakened on the just-previous-date channels. -/
structure Earns (b : Book) (j : ℕ) (q : ℝ) (f : Packet b.page) : Prop where
  weak : Price (q - b.pay j 0.2) f
  strong : Price q (keep (.veteran j) f)

/-- A compact metric increment in the core. -/
structure Soft (c : Packet b.page) : Prop extends Bill o j c where
  met : c.Met (o.hearth (.wage j true))
  core : keep .core c = c

/-- Collect payments (from our sessions, say) and add the conjugate. -/
def collected {m : Menu} {σ R : Type} [Reps σ R] [Tabular σ] (f : σ → Packet m) : Packet m :=
  packetSum f + companion (packetSum f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
