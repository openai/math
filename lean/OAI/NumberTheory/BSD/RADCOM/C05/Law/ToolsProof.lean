module
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Tools
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIContinuity
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthBasic

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law

public theorem tools : Tools where
  width_nonneg b x s := b.width_nonneg x s
  opt h k := h.continuous_opt_sq k

end OAI.NumberTheory.BSD.RADCOM.C05.Law
