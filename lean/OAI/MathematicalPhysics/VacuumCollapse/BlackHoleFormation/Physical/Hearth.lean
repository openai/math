module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalHearth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.FaceOptic

/-!
# Using the old address
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Hearth

set_option autoImplicit false
noncomputable section

open Pulse.Old SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

abbrev foldAddr (a : Hearth) := a.b.addr a.f.G

namespace Valid
open SmoothBranching SmoothBranching.Extensions
variable {a : Hearth} (h : a.Valid)
include h

lemma transverse : a.b.Transverse a.f.G :=
  fun _ hp he => h.matchAP.late_transverse h.shape (by decide) h.eps hp.1 he hp.2

variable [AddressAPI] {j : ℕ} (hc : Clean j a.c)
include hc

lemma web_valid : (a.b.web a.f.G).Valid :=
  AddressAPI.valid (by decide) hc h.shape h.matchAP.future h.transverse

lemma addr_iso : SphereIso a.foldAddr :=
  WebAPI.sphere (h.web_valid hc)

open scoped Matrix.Norms.Elementwise in
lemma addr_cd {n} (hn : rad n = 1) : ContDiffAt ℝ 1 a.foldAddr n := by
  have w := h.web_valid hc
  exact (WebAPI.tends (ι := Unit) (l := ⊤) (W := fun _ => a.b.web a.f.G) w
    (fun _ hp => (w.solution hp).regular.cd.tendsCAt)
    (fun _ hp => (w.solution hp).cd.tendsCAt)
    hn (w.top_cd hn).tendsCAt).contDiffAt

lemma lines : a.b.Lines a.f.G a.c.sec :=
  AddressAPI.path (by decide) hc h.shape h.matchAP.future h.transverse

end Valid

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Hearth
