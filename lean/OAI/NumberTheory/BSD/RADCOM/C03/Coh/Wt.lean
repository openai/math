module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

/-!
# Additional typing automation

Extract bundle and typing hypotheses from standard predicates in coherent categories.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

attribute [wt_fwd]
  Host.bundle Host.le Reg.toHost Visible.toHost
  Integral.left Integral.right Integral.on Below.toIntegral Isom.toIntegral
  Rational.left Rational.right Rational.on Comm.toRational
  Saturated.le Saturated.bundle
  Line.bundle

-- `mk` is a constructor; register via a theorem if needed.
@[wt low] theorem Host.of_le {W : Coh} {A X} (b : W.Bundle A) (h : X ≤ (W.η.ob A).full) :
    W.Host A X :=
  ⟨b, h⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
