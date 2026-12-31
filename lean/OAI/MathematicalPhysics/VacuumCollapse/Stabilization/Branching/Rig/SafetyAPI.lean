module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVRenderCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RankAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Clearance for rank probes

Md2, Xg3. Port and safety assumptions give the clearance conditions
for rank.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig
open Set Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Geometry SmoothBranching.Hb SmoothBranching.Code SmoothBranching.Bichar

class ClearanceAPI [SiteCore] : Prop where
  joint {φ : Farm} {s : Shell} {r c : ℝ} (hs : Header φ r s)
      (hl : 0.182 ≤ c) (hr : c < r)
      (clean : s.rev.dirty = ∅)
      {j : Job} (hp : j.P = s.P) {q} (hm : IsMarked j s.i q)
      (hg : MarkedGeo j.c s.P Sector.R s.i s.sheet s.src s.sink q)
      (hb : ∀ n ∈ j.c.nodes, ∃ t, Port φ s (q.bridgePoint s.i n t))
      (ha : j.tier = .top → ∀ a ∈ j.c.emitters, Port φ s (q.event (outCord a)))
      (hv : j.tier = .top → ∃ S : Safety, S.Valid φ s) :
    Rank.OppBand (cutAll c) s.p s.g (Flight.rate φ.θ.S) j.P (s.rev.red 0) ∧
    Rank.Clearance (cutAll c) s.p s.g (Flight.rate φ.θ.S) j q
      (Rank.oppShield s.g j.P (s.rev.red 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
