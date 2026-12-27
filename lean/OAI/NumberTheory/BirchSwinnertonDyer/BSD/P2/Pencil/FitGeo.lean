module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

lemma fit_iff (P : Pencil) : P.Fit ↔ P.IsGeom := by
  exact Iff.rfl

lemma IsGeom.fit {P : Pencil} (h : P.IsGeom) : P.Fit :=
  (fit_iff _).mpr h

lemma Fit.toGeom {P : Pencil} (h : P.Fit) : P.IsGeom :=
  (fit_iff _).mp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
