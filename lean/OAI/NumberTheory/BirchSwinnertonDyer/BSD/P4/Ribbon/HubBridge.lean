module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameHue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubAccess

/-!
# Hub: scalar comparison formula

The frame rectangle is at a tuned cap. At the marker and
componentwise maximum of caps, there are invertible restrictions
from both the frame and the band. The hub uses the resulting
comparison for its gauge.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory Log
variable {C : Context} {X : Ribbon}

lemma Valid.iso_hub_bridge (hx : X.Valid C) (he : X.leaves = ∅) (v k l) :
    IsoOver (C.inBlock (X.axes C)) ((X.hubDress C v k l).res (X.bridge C v k l)) :=
  hx.iso_bridge (hx.hub he ..) le_rfl rfl

namespace Lit

variable (h : X.Lit C) (v : Place ℚ) (k l : ℝ)

lemma hubDress : X.hubDress C v k l = h.dress v k l := by
  exact (X.hubDress_impl C v k l).trans (HubChoice.lit h v k l)

include h

lemma raw :
    (X.hubDress C v k l).raw = (C.plain (X.frameRect C v k l)).raw :=
  h.valid.hub_scalar h.leaves h.scalar ..

lemma hub_bridge :
    (X.hubDress C v k l).res (X.bridge C v k l) =
      eqToHom (h.raw ..) ≫ (C.plain (X.frameRect C v k l)).res (X.bridge C v k l) := by
  suffices ∀ e : (X.hubDress C v k l).raw = (C.plain (X.frameRect C v k l)).raw,
      (X.hubDress C v k l).res (X.bridge C v k l) =
        eqToHom e ≫ (C.plain (X.frameRect C v k l)).res (X.bridge C v k l) from this _
  rw [h.hubDress]
  intro
  exact (h.fixed ..).trans (Category.id_comp _).symm

lemma hub_res {Z : Dress C} (hz : Z.Valid)
    (s : (X.bridge C v k l).cell.Refines Z.cell) :
    (X.hubDress C v k l).res Z =
      eqToHom (h.raw ..) ≫ (C.plain (X.frameRect C v k l)).res Z := by
  rw [← (h.valid.hub h.leaves ..).res_comp (h.valid.bridge ..) hz (h.valid.band_bridge ..) s,
    h.hub_bridge,Category.assoc,
    (h.plain ..).valid.res_comp (h.valid.bridge ..) hz (h.bridge ..) s]

end Lit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
