module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Web
public import OAI.NumberTheory.BirchSwinnertonDyer.Represent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.WebImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

/-- The cohomology web of a woven diagram on a smooth arithmetic base,
for finite coefficients, is represented by a finite étale cover. -/
theorem web_rep
    {R : Type} [CommRing R] (D : Dia (QP R)) (w : D.Woven)
    (A : Type) [CommRing A] [Finite A]
    {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (a : k →+* R) (ha : a.Smooth) :
    (D.web w A).Representable := by
  exact Artin.rep D w A a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
