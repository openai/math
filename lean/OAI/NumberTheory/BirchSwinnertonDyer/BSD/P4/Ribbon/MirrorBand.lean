module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation

/-!
# Band object via its mirror

In general the mirror adjusts leaf widths. At critical width
it is just the pane.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable {C : Context} {X : Ribbon}

lemma Valid.mirror_B (hx : X.Valid C) (v k l) :
    ((X.wide C).band v).B k l = ((X.mirror v).hub C v k l).raw := by
  rw [← (hx.mirror_eq v).obj]
  exact Valid.pane_B (hx.mirror v) rfl ..

lemma Valid.mirror_scalar (hx : X.Valid C) (hs : X.coeff = 1) (v k l) :
    ((X.wide C).band v).B k l = C.specs.obj ((X.mirror v).frameRect C v k l) := by
  rw [← (hx.mirror_eq v).obj]
  exact Valid.pane_scalar (hx.mirror v) rfl hs ..

lemma Critical.mirror (hc : X.Critical) (v) : X.mirror v = X.pane := by
  rw [Ribbon.mirror, hc.adjust]

lemma Valid.critical_frameRect (hx : X.Valid C) (hc : X.Critical) (v k l) :
    (X.mirror v).frameRect C v k l = X.frameRect C v k l := by
  rw [hc.mirror]
  have hp : X.pane.Valid C := hx.pane (hc.passive hx)
  have E : X.pane.baseRect C = X.baseRect C := by
    ext i : 1; rw [hp.baseRect,hx.baseRect]; rfl
  rw [Ribbon.frameRect,E]; rfl


lemma Valid.critical_scalar (hx : X.Valid C) (hc : X.Critical)
    (hs : X.coeff = 1) (v k l) :
    ((X.wide C).band v).B k l = C.specs.obj (X.frameRect C v k l) := by
  rw [hx.mirror_scalar hs,hx.critical_frameRect hc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
