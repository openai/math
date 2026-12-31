module

public import OAI.Geometry.Langlands.EF.Shrink.Frame
public import OAI.Geometry.Langlands.EF.Shrink.Planner.API

/-!
# EF Shrink: schema as a bank
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Page Planner

variable {s : Scale} {d u p : ℕ}

/-- All coarse fields needed by planner transitions, including both
directions of movement on rack links. -/
abbrev RackCode (s : Scale) (d : ℕ) (P : Type) :=
  (Node s → Bool) × LinkCode s (Fin d) × LinkCode s (Fin d) × PinCode s P

def Rack.encode {f : Fibration s u} {P : Type} (r : Rack f p d P) : RackCode s d P :=
  (r.live, encodeLinks r.links, encodeLinks r.links.flip, encodePins r.pins)

namespace Schema

variable (S : Schema s d u)

-- Many bit fields in the coarse code.
set_option synthInstance.maxSize 512 in
/-- Add coarse exponent and use the fine labels directly. -/
abbrev bank (S : Schema s d u) (p : ℕ) : Bank s where
  Γ := s.Cost × S.Floor p
  B := s.Cost × RackCode s d S.P
  enc y := (y.1, y.2.encode)
  X := S.X

abbrev State (p : ℕ) := (S.bank p).State

def eval (z : Fin p → Packet s) (x : S.State p) : ℚ :=
  2 ^ s.exp x.1.1 * (S.tensor x.1.2 x.2 z : ℚ)

end Schema

end OAI.Geometry.Langlands.EF.Shrink
