module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSceneSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarOptics -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitActualAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI

-- internal

/-!
# Carrier geometry (Far.1, Beam.2)

Downstream of tuning, placement and design validity. Covers cell
geometry, carrier supports, gradient gaps, mergers.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

private theorem FarGeo.setUp : Usually FarGeo.SetUp := by
  filter_upwards [designed, routing, goodDucts, FarGeo.ink_ready, gateInterfaces, gatePatches,
    ductRegions, ductOutflow] with e _ _ _ k _ _ _ _
  let : FarGeo.Incidence := {}
  exact ⟨k⟩

-- end internal

theorem sceneOK : Usually SceneOK := /-impl-/ by
  filter_upwards [ladder, FarGeo.setUp]
  intros
  exact FarGeo.scene_ok

theorem carrierOK : Usually (∀ d : View K (X 4), d.CarrierOK carrier eps0) := /-impl-/ by
  filter_upwards [ladder, FarGeo.setUp] with e l s
  exact FarGeo.carrier_ok

/-- Cell aperture control and vertex identity (for kit clearance tests). -/
theorem near_slot : Usually (∀ (c : ℋ Cell) (p : ℋ Port) (x : ℋ (X 4)),
    Ev (c.Has p) → Cell.Near c p x →
    Duct.Inside (c.tube p) x ∧ K.Bd (-0.9994 * a) ((c.tube p).labels x) ∧
    ∀ (v : ℋ Vertex) (i : ℋ ℤ), Ev (board.HasVertex v) →
      K.Bd (-0.9994 * a) (x - event v i) → Ev (c.vertex = v)) := /-impl-/ by
  filter_upwards [FarGeo.setUp] with e s
  intro c p x hp hx
  have t := FarGeo.ticket hp hx
  exact ⟨t.inside, t.labels, fun _ i hv d =>
    (t.stage.of_spot (i := i) ⟨hv, d⟩).2.1.mono Eq.symm⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
