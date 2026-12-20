module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Degree axioms on bundles
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

abbrev hi (W : Coh) (A : W.C.Ob) := (W.D A).hi
abbrev lo (W : Coh) (A : W.C.Ob) := (W.D A).lo

namespace Bundle
variable {W : Coh} {A : W.C.Ob}

theorem law (h : W.Bundle A) : (W.D A).Law where
  sup := Reg.sup
  inf := Reg.inf
  bot := h.reg_bot
  deg_bot := h.deg_bot
  supermod := W.supermod

variable [W.Metric]

theorem good (h : W.Bundle A) : (W.D A).Good where
  toLaw := h.law
  closed := Metric.closed h
  bdd := Metric.bdd h
  host := ⟨_, fun _ hx => (show W.Reg A _ from hx).le⟩

theorem fullOn (h : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full where
  toGood := h.good
  top := h.reg_full
  le hx := (show W.Reg A _ from hx).le

end Bundle
end OAI.NumberTheory.BSD.RADCOM.Coh
