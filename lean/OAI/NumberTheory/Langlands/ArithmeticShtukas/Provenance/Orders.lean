module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Press
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Clarity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny

/-!
# Standing orders at each printed offer
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications
open scoped AG.Concrete Concrete

variable [Zenith]

structure Standing {t} (o : Offering t) : Prop where
  rank : t.W.hall.Keyed (t.W.glook o.r.S (loose t.g))
  actual (w) : t.W.hall.Keyed (t.W.visa o.r.d w)
  funding : Funding t.W o.r.S o.r.d o.r.good o.r.c
  sunny : t.W.street.Sunny
  clearShot : ClearShot (rankVenue o.r) t.W.street.D (venue o.r) o.r.c (exposure o.r)

structure Orders (t : HalfDay) : Prop where
  standing (o : Offering t) : Standing o
  program (o : Offering t) :
    ∃ b : Program o.r (estate o), o.r.triple (estate o) = b.original

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
