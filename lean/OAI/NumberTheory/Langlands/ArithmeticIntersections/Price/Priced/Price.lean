module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Energy

/-!
# A priced tape

The criterion and this result property are separate so users can, for example,
carry only the criterion through changes of arithmetic / limits, and still
read off prices via a single theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} (F : GField) (X : R.Bundle)
  (r w : ℝ) (P : Profile F.G → X.Cut)

/-- Exact prices and strip bound. -/
structure Priced : Prop where
  exact_price (f : Profile F.G) (hf : f.mass < w) :
    -X.d (P f) = (r : EReal) * price F w f
  affine (f : Profile F.G) (hs : f.Step) (hf : f.mass < w) :
    -X.d (P f) = ((r * (w * f.moment + intercept F f) : ℝ) : EReal)
  cheap : Cheap F X r w P

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
