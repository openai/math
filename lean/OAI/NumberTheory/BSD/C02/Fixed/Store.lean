module

public import OAI.NumberTheory.BSD.C02.Fixed.Card
public import OAI.NumberTheory.BSD.C02.Fence.Code
public import OAI.NumberTheory.BSD.C02.Wall
public import OAI.NumberTheory.BSD.C02.Rack

/-!
# The catalog of separating requests with contacts fixed

The choices in a `Store` are made before prices; there is just **one**
comparison tensor `P` per extra leg type that will require exact contact.
The assignment-side rows and origin points will be chosen later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

namespace Sep.Schedule

abbrev Leg (s : Schedule) := {c : Code // s.Allows c.request}

abbrev Leg.req {s : Schedule} (e : s.Leg) : Request := e.val.request

abbrev Leg.D {s : Schedule} (e : s.Leg) : C02.Slot := e.req.D

end Sep.Schedule

namespace C02

structure Store (s : Sep.Schedule) where
  height : s.Leg → ℝ
  A : s.Leg → Slot
  P : (e : s.Leg) → CT (A e) e.D

namespace Store
variable {s : Sep.Schedule}

abbrev pos (z : Store s) (e : s.Leg) := vert (z.height e)

@[implicit_reducible]
def cat (z : Store s) : Catalog Arena2 where
  kind := s.Leg
  alphabet e := e.D
  site := z.pos

abbrev single (z : Store s) (e : s.Leg) : Rack z.cat := .single e

end Store
end C02
end OAI.NumberTheory.BSD
