module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Socket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Fake

/-!
# Reflection specification

The compiler takes a plate, a rail assignment and literal bits.
It returns an assignment and instructions that reproduce the plate
evaluation for every tape and rail input.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

/-- The worker can be configured to give the rail identity.
And we can compile plates with internal messages
to new configurations of the worker aggregation, parsimoniously
and without costing the planner more than its budget. -/
structure Reflects (p : Params) (w : p.Kernel) : Prop where
  identity : ∃ (y : p.Assign) (i : p.Instr), ∀ t x, p.agg w y i t x = railId x
  compiler (A V : Type) [Fintype A] [Fintype V] (lut : Plate.LUT p) :
    ∃ build : (Plate.Typed p A V p.StaticQ × p.Assign × p.Lits) → p.Assign × p.Instr,
      Runs (powS p.n 1 1 (-(4/10)) 0) build ∧
      ∀ m y lit t x, p.agg w (build (m,y,lit)).1 (build (m,y,lit)).2 t x =
        m.1.eval lut (p.pins (p.staticVal y lit t x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
