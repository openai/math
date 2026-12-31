module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Compare

-- internal

/-!
# Low-order comparison of trajectories

Estimates hold on the reference leg, or for a second field satisfying
`NearDeep` or `NearArc` (closeness test on reference corridor). And
in either case at any power-close label (`recenter`).

This is the public API for `Compare` (which also develops tools used
in `High`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch

set_option autoImplicit false
open scoped Accelerate

open Filter Topology Set Function
open Ray (Phase)

/-- Low bounds on comoving trajectory. -/
structure DeepLow (L : ℋ Launch) (s : ℋ ℝ) (w : ℋ (Phase 3)) : Prop where
  deep : Ev (L.Deep s w)
  nz : ordinary.Dom (1 : ℋ ℝ) ‖(L.Z s w).2‖
  z3 : ordinary.Sym 3 (uncurry L.Z) (s, w) (fun _ => 1) 1

/-- Low bounds on master trajectory and transport. -/
structure ArcLow (L : ℋ Launch) (s : ℋ ℝ) (w : ℋ (Phase 3)) : Prop where
  runs : Ev (L.Runs s w)
  rate : ordinary.Dom (1 : ℋ ℝ) (L.rate (L.state s w))
  state3 : ordinary.Sym 3 (uncurry L.state) (s, w) (fun _ => 1) 1
  B3 : ordinary.Sym 3 (uncurry L.B) (s, w) (fun _ => 1) 1
  invert : ∃ c : ℝ, Ev (∀ v, ‖v‖ ≤ c * ‖L.B s w v‖)

variable {K : Scale} {L M : ℋ Launch} {s r ε : ℋ ℝ} {w w' : ℋ (Phase 3)}

theorem DeepLow.z (h : DeepLow L s w) :
    ordinary.Sym 2 (uncurry L.Z) (s, w) (fun _ => 1) 1 := /-impl-/ h.z3.lower (by decide)

theorem ArcLow.state (h : ArcLow L s w) :
    ordinary.Sym 2 (uncurry L.state) (s, w) (fun _ => 1) 1 := /-impl-/ h.state3.lower (by decide)

theorem ArcLow.B (h : ArcLow L s w) :
    ordinary.Sym 2 (uncurry L.B) (s, w) (fun _ => 1) 1 := /-impl-/ h.B3.lower (by decide)

/-! ## Low control -/

theorem NearDeep.low (h : NearDeep K L s w M ε) : DeepLow M s w := /-impl-/
  ⟨h.realize (α := id) h.no_shift,
   h.nz (α := id) h.no_shift,
   (h.pair h.no_shift).2.actual⟩

theorem NearArc.low (h : NearArc K L s w M ε) : ArcLow M s w := /-impl-/
  ⟨h.realize (α := id) h.deep.no_shift,
   h.rate_unit (α := id) h.deep.no_shift,
   (h.pair h.deep.no_shift).actual, h.transport, h.invert⟩

theorem DeepRef.near (h : DeepRef K L s w) : NearDeep K L s w L 0 := /-impl-/ h.self_near Thin.zero

theorem ArcRef.near (h : ArcRef K L s w) : NearArc K L s w L 0 := /-impl-/ h.self_near Thin.zero

theorem DeepRef.low (h : DeepRef K L s w) : DeepLow L s w := /-impl-/ h.near.low

theorem ArcRef.low (h : ArcRef K L s w) : ArcLow L s w := /-impl-/ h.near.low

/-! ## Trajectory comparison (through one derivative) -/

theorem NearDeep.compare (h : NearDeep K L s w M ε) :
    K.g.Sym 1 (fun q => M.Z q.1 q.2 - L.Z q.1 q.2) (s, w) (fun _ => 1) ε := /-impl-/
  (h.pair h.no_shift).2.diff.lower (by decide)

theorem NearArc.compare (h : NearArc K L s w M ε) :
    K.g.Sym 1 (fun q => M.state q.1 q.2 - L.state q.1 q.2) (s, w) (fun _ => 1) ε := /-impl-/
  (h.pair h.deep.no_shift).diff

/-! ## Corridor manipulations

* `mono`: restrict the corridor endpoint.
* `recenter`: move the label in its halo.
* `halo`: the phase stays in its halo.
-/

theorem DeepRef.mono (h : DeepRef K L s w) (hr : Ev (r ∈ uIcc L.lo s)) :
    DeepRef K L r w := /-impl-/ h.cut hr

theorem ArcRef.mono (h : ArcRef K L s w) (hr : Ev (r ∈ Icc L.mid s)) :
    ArcRef K L r w := /-impl-/ h.cut hr

theorem NearDeep.mono (h : NearDeep K L s w M ε) (hr : Ev (r ∈ uIcc L.lo s)) :
    NearDeep K L r w M ε := /-impl-/ h.cut hr

theorem NearArc.mono (h : NearArc K L s w M ε) (hr : Ev (r ∈ Icc L.mid s)) :
    NearArc K L r w M ε := /-impl-/ h.cut hr

theorem DeepRef.recenter (h : DeepRef K L s w) (hw : Halo K w' w) :
    DeepRef K L s w' := /-impl-/ h.relabel hw

theorem ArcRef.recenter (h : ArcRef K L s w) (hw : Halo K w' w) :
    ArcRef K L s w' := /-impl-/ h.relabel hw

theorem NearDeep.recenter (h : NearDeep K L s w M ε) (hw : Halo K w' w) :
    NearDeep K L s w' M ε := /-impl-/ h.relabel hw

theorem NearArc.recenter (h : NearArc K L s w M ε) (hw : Halo K w' w) :
    NearArc K L s w' M ε := /-impl-/ h.relabel hw

theorem DeepRef.halo (h : DeepRef K L s w) (hw : Halo K w' w) :
    Halo K (L.Z s w') (L.Z s w) := /-impl-/ h.z_halo hw

theorem ArcRef.halo (h : ArcRef K L s w) (hw : Halo K w' w) :
    Halo K (L.state s w') (L.state s w) := /-impl-/ h.state_halo hw

theorem NearDeep.halo (h : NearDeep K L s w M ε) (hw : Halo K w' w) :
    Halo K (M.Z s w') (L.Z s w) := /-impl-/ by
  have h' := h.relabel hw
  exact (h'.z_halo h'.no_shift).c_trans (h.toDeepRef.halo hw)

theorem NearArc.halo (h : NearArc K L s w M ε) (hw : Halo K w' w) :
    Halo K (M.state s w') (L.state s w) := /-impl-/ by
  have h' := h.relabel hw
  exact (h'.state_halo h'.deep.no_shift).c_trans (h.toArcRef.halo hw)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch
