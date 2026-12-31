module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMRankAPI

/-!
# Clearance for rank probes

Md2, Xg3. Port and safety assumptions give the clearance conditions
for rank.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Cal Cyl Geometry Hb Code Bichar

class ClearanceAPI [SiteCore] : Prop where
  pin {φ : Farm} {s : Shell} {r c : ℝ} (hs : Header φ r s)
      (hl : 0.182 ≤ c) (hr : c < r)
      {e} (he : Lives s.e 0 e s.P)
      (hz : ∀ t ∈ Icc 0 s.P, (ray s.e 0 e t).1 ∈ φ.locus) :
    Rank.PinClear (cut c) s.p s.g (Flight.rate φ.θ.S) s.P e
  joint {φ : Farm} {s : Shell} {r c : ℝ} (hs : Header φ r s)
      (hl : 0.182 ≤ c) (hr : c < r)
      {j : Job} {e} (he : j.pinned = true → Lives s.e 0 e s.P)
      (hz : j.pinned = true → ∀ t ∈ Icc 0 s.P, (ray s.e 0 e t).1 ∈ φ.locus)
      (hp : j.P = s.P) {q} (hm : IsMarked j s.i q)
      (hg : MarkedGeo j.c s.P Sector.R s.i s.sheet s.src s.sink q)
      (hb : ∀ n ∈ j.c.nodes, ∃ t, Port φ s (q.bridgePoint s.i n t))
      (ha : j.tier = .top → ∀ a ∈ j.c.emitters, Port φ s (q.event (outCord a)))
      (hv : j.tier = .top → ∃ S : Safety, S.Valid φ s) :
    Rank.Clearance (cut c) s.p s.g (Flight.rate φ.θ.S) j q e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
