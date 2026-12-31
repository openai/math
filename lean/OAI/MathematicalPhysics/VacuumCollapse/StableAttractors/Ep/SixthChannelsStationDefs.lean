module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReader
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup

/-!
# The interior station law

The law used in the pre-filling stages, without scale feedback.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Set Filter Topology Cyl

@[expose] public section
variable [Epoch]

/-- One-block sensor patch on the working cylinder. -/
def readWindow :=
  interior readPatch ∩ {x | x 0 ∈ Ioo 0 Δ}

/-- Exact identities, seam setup/bounds and reader estimates
for the station's inner law on the patch. -/
structure StationFIR : Prop where
  ia : Reader K Δ readPatch (station.law .inner).ia
  ic : Reader K Δ readPatch (station.law .inner).ic
  cap : Ev ((station.law .inner).cap = 0)
  f : Ev ((station.law .inner).base.f = 0)
  lam : Ev ((station.law .inner).base.lam = 0)
  freeze_congr : Ev (∀ g h : TenF, (∀ x ∈ readPatch, g =ᶠ[𝓝 x] h) →
    (station.law .inner).freeze g = (station.law .inner).freeze h)
  off : Ev (∀ x ∉ readPatch, (∀ u, (station.law .inner).ia u x = 0) ∧
    (∀ u, (station.law .inner).ic u x = 0))
  base : (View.of K (tube 1)).Band 0 0 0 (station.law .inner).base.a
  seamed : ∃ d : ℝ, 0 < d ∧ Ev ((station.par .inner).Seamed ⊤ readWindow d 0 Δ)
  patch : IsClosed readPatch
  patch_periodic : Periodic (fun x => x ∈ readPatch) Δ
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
