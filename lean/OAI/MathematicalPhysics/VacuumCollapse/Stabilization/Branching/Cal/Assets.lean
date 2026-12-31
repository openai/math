module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Site assets

For a good site we can extract program calibration, graph geometry,
and certificate ports. We also define `Grand`, a port condition to be used
after taking a sufficiently long period.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open Set SmoothBranching.Geometry SmoothBranching.Bichar

namespace Shell

variable (s : Shell)

/-- Red events. -/
def redPoint (t : ℝ) : V 4 := tx t (s.red t).1

@[simp] lemma rep_redPoint (n : ℕ) : (s.rep n).redPoint = s.redPoint := rfl

end Shell

/-- Base port condition. -/
structure Hits (φ : Farm) (c : Code.Circuit) (s : Shell) (p : Hb.Program) : Prop where
  bridge : ∀ i ∈ c.nodes, ∃ t, Port φ s (p.bridgePoint s.i i t)
  link : ∀ l ∈ c.links, Port φ s (p.event (.link l))

lemma Hits.rep {φ : Farm} {c : Code.Circuit} {s : Shell} {p : Hb.Program}
    (h : Hits φ c s p) (n : ℕ) :
    Hits φ c (s.rep n) p where
  bridge := by simpa only [port_rep, Shell.rep_i] using h.bridge
  link := by simpa only [port_rep] using h.link

/-- A collection of (port, light) pairs. -/
abbrev Gallery := Set (V 4 × V 3)

/-- Grand coverage with room for variations. Segments are specified
from a final state `e` with position in the I disk. Momentum scale
doesn't matter. -/
structure Grand (env : Env) (laser : Bool) (s : Site) (G : Gallery) : Prop where
  op : IsOpen G
  compact : IsCompact (closure G)
  tube {z p} : (z, p) ∈ closure G → rad (sp z) < env.farm.rho
  beam {z p} : (z, p) ∈ closure G → Beam env.farm s.shell z p
  clear {z p} : (z, p) ∈ closure G → ClearX (cap laser) s.shell z p
  segment (i) (hi : i ∈ env.circuit.nodes) {t e} :
    Hb.EndsAt s.i .unstable (s.program.bridge i) t e →
    rad e.1 ≤ Sector.R →
    ∃ u ∈ Ioo (t - s.P) t, ∃ k : ℤ, ∃ p,
      (tx u (ray s.i t e u).1 + tx (k * s.P) 0, p) ∈ G
  link : ∀ l ∈ env.circuit.links, ∃ p, (s.program.event (.link l), p) ∈ G

namespace Gallery

/-- Repeat the patches for a longer period. -/
def more (G : Gallery) (P : ℝ) (n : ℕ) : Gallery :=
  ⋃ j : Fin n, (fun zp => (zp.1 + tx ((j.val : ℝ) * P) 0, zp.2)) '' G

end Gallery

/-- Calibrations required at a site (in addition to host geometry).
In use, high regularity conditions will appear separately. -/
structure SiteMarks (env : Env) (s : Site) : Prop where
  marked : Hb.IsMarked (env.job s.P) s.i s.program
  geo : Hb.MarkedGeo env.circuit s.P Sector.R s.i
    s.shell.sheet s.shell.src s.shell.sink s.program
  crossing : Hb.ClearCrossing env.circuit s.P s.i s.shell.sheet s.program
  hits : Hits env.farm env.circuit s.shell s.program

class SiteAssets [SiteCore] [SiteData] : Prop where
  marks {env : Env} {laser : Bool} {s : Site} : SiteGood env laser s → SiteMarks env s

namespace SiteGood

export SiteAssets (marks)

variable [SiteCore] [SiteData] [SiteAssets] {env : Env} {laser : Bool} {s : Site}
    (h : SiteGood env laser s)
include h

lemma marked : Hb.IsMarked (env.job s.P) s.i s.program := h.marks.marked

lemma geo : Hb.MarkedGeo env.circuit s.P Sector.R s.i
    s.shell.sheet s.shell.src s.shell.sink s.program := h.marks.geo

lemma crossing : Hb.ClearCrossing env.circuit s.P s.i s.shell.sheet s.program :=
  h.marks.crossing

lemma hits : Hits env.farm env.circuit s.shell s.program := h.marks.hits

lemma source : s.program.source = s.shell.red 0 := h.geo.source

lemma dag : Hb.DAG env.circuit s.P Sector.R s.i s.shell.sheet s.program.bridge :=
  h.geo.dag

lemma job : (env.job s.P).Good := h.marked.job

end SiteGood

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
