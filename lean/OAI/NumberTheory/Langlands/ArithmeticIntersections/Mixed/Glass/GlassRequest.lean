module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

/-!
# Reading a request
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

def Glass.request (g : Glass) {F} (r : Request F) : Request F :=
  { r with
    x := r.x + g.shift
    a := g.a * r.a
    b := g.a * r.b
    A := g.read r.A }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
